//! Translation of `spock_ir::Program` into typed SMT-LIB2 declarations, predicates, and
//! branch transitions (RFD0009).

use std::fmt::Write as _;

use rustc_hash::{FxHashMap, FxHashSet};
use spock_ir::{
    ActionId, BinOp, Builtin, ConstId, Domain, Expr, ExprKind, FnId, LocalId, PathStep, Pattern,
    Program, Span, Step, Temporal, Ty, Type, TypeDefKind, TypeId, UnOp,
};

/// An encoding error (unsupported construct or invalid model for SMT).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EncodeError {
    pub message: String,
    pub span: Option<Span>,
}

impl EncodeError {
    pub fn new(message: impl Into<String>, span: Option<Span>) -> Self {
        EncodeError { message: message.into(), span }
    }
}

/// One symbolic transition branch of an action (a leaf of `Step::Any` / `Step::If` / `Step::Match`).
#[derive(Debug, Clone)]
pub struct Branch {
    /// The innermost action reached through tail calls on `self` (matches `spock_engine`).
    pub action: ActionId,
    /// Action arguments: `(name, ty, smt_expr)` for decoding counterexamples.
    pub args: Vec<(String, Ty, String)>,
    /// Fresh Skolem constants `(smt_name, smt_sort)` introduced along this branch.
    pub skolems: Vec<(String, String)>,
    /// Additional axioms (e.g. from `choose`, `min`, `max`) required by this branch.
    pub axioms: Vec<String>,
    /// Conjunction of all path guards (`require`, domain membership, pattern matches).
    pub guard: String,
    /// SMT expression for the resulting state.
    pub next: String,
}

/// A named safety predicate on a state or step.
#[derive(Debug, Clone)]
pub struct NamedPred {
    pub name: String,
    /// SMT Bool formula over `s` (for state predicates) or `s` and `s_next` (for step predicates).
    pub smt: String,
    /// Auxiliary constants/axioms required by the predicate.
    pub skolems: Vec<(String, String)>,
    pub axioms: Vec<String>,
}

/// A compiled SMT-LIB2 representation of a `Program`, ready for `prove` or `check_symbolic`.
pub struct Encoded<'p> {
    pub program: &'p Program,
    /// Preamble declaring sorts, datatypes, helper functions, constants, and `TypeOK`.
    pub preamble: String,
    /// SMT sort of the `State` struct.
    pub state_sort: String,
    /// Constant integer values known statically (used for small finite `.len()`).
    pub const_ints: FxHashMap<ConstId, i64>,
    /// Assumptions as SMT Bool formulas: `(name, smt)`.
    pub assumptions: Vec<(String, String)>,
    /// `TypeOK` formula on a state variable `s` (`typeok_state s`).
    pub state_typeok: bool,
    /// Candidate total-map domain invariants for `State` fields of type `Map<K, V>`:
    /// `(field_index, field_name, smt_fn_name)` where `(smt_fn_name s)` asserts totality.
    pub total_map_candidates: Vec<(usize, String, String)>,
    /// Initial-state branches (taking no `self` parameter).
    pub init_branches: Vec<Branch>,
    /// Next-state branches parameterized over state variable `s_cur`.
    pub next_branches: Vec<Branch>,
    /// Model invariants (and `always(state)` safety parts of `properties`).
    pub invariants: Vec<NamedPred>,
    /// Initial-state safety parts of `properties`.
    pub initial_props: Vec<NamedPred>,
    /// Step properties (and `always(step)` safety parts of `properties`).
    pub step_properties: Vec<NamedPred>,
    /// Inductive invariant conjuncts (when `model.inductive` is set, or split from `invariants`).
    pub inductive: Vec<NamedPred>,
}

/// Encodes `program` into typed SMT-LIB2.
pub fn encode(program: &Program) -> Result<Encoded<'_>, EncodeError> {
    let enc = Encoder::new(program);
    enc.run()
}

struct Encoder<'p> {
    p: &'p Program,
    preamble: String,
    const_ints: FxHashMap<ConstId, i64>,
    opt_tys: FxHashSet<Ty>,
    tuple_tys: FxHashSet<Ty>,
    needs_typeok: FxHashMap<Ty, bool>,
    fn_defined: FxHashSet<FnId>,
    fresh_id: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum DtNode {
    Def(TypeId),
    Tuple(Ty),
    Opt(Ty),
}

impl<'p> Encoder<'p> {
    fn new(p: &'p Program) -> Self {
        Encoder {
            p,
            preamble: String::new(),
            const_ints: FxHashMap::default(),
            opt_tys: FxHashSet::default(),
            tuple_tys: FxHashSet::default(),
            needs_typeok: FxHashMap::default(),
            fn_defined: FxHashSet::default(),
            fresh_id: 0,
        }
    }

    fn fresh(&mut self, prefix: &str) -> String {
        let id = self.fresh_id;
        self.fresh_id += 1;
        format!("__{prefix}_{id}")
    }

    fn run(mut self) -> Result<Encoded<'p>, EncodeError> {
        self.preamble.push_str("(set-logic ALL)\n");
        // Helper for Rust-semantics truncating division & remainder (toward zero).
        self.preamble.push_str(
            "(define-fun spock_div ((a Int) (b Int)) Int\n\
               (ite (>= a 0) (div a b)\n\
                 (ite (= (mod a b) 0) (div a b)\n\
                   (+ (div a b) (ite (> b 0) 1 (- 1))))))\n\
             (define-fun spock_rem ((a Int) (b Int)) Int\n\
               (- a (* b (spock_div a b))))\n",
        );

        // Collect all Option wrappers (for Map values) and Tuple types used anywhere.
        for (i, ty) in self.p.tys.iter().enumerate() {
            match ty {
                Type::Map(_, v) => {
                    self.opt_tys.insert(*v);
                }
                Type::Tuple(_) => {
                    self.tuple_tys.insert(Ty(i as u32));
                }
                _ => {}
            }
        }

        // Emit atom sorts / enums first, then topologically sorted datatypes.
        self.emit_atom_types()?;
        self.emit_datatypes()?;

        // Compute static constant integers and TypeOK flags before emitting constants so
        // constant comprehensions like `{ n for n: Node }` see `typeok_*`.
        self.eval_const_ints();
        self.compute_needs_typeok();

        // Declare all constant symbols, emit TypeOK predicates referencing range bounds,
        // then assert each constant's defining value.
        self.declare_consts();
        self.emit_typeok_fns()?;
        self.define_consts()?;

        // Emit non-recursive pure functions that don't require extra Skolem axioms.
        self.emit_functions()?;

        let state_ty = self.state_ty();
        let state_sort = self.sort(state_ty);
        let state_typeok = self.ty_needs_typeok(state_ty);

        // Emit candidate total-map domain predicates on `State` fields.
        let total_map_candidates = self.emit_total_map_candidates(&state_sort);

        // Encode assumptions.
        let mut assumptions = Vec::new();
        for &fid in &self.p.model.assumptions {
            let f = &self.p.fns[fid.index()];
            let mut ctx = ExprCtx::new(&mut self, &f.locals, FxHashMap::default());
            let smt = ctx.expr(&f.body)?;
            let skolems = ctx.skolems;
            let axioms = ctx.axioms;
            for (name, sort) in skolems {
                writeln!(self.preamble, "(declare-const {name} {sort})").unwrap();
            }
            for ax in axioms {
                writeln!(self.preamble, "(assert {ax})").unwrap();
            }
            assumptions.push((f.name.clone(), smt));
        }

        // Expand `init` and `next` into symbolic branch transitions.
        let init_branches = self.expand_action(self.p.model.init, &[], "init")?;
        let next_branches = self.expand_action(self.p.model.next, &["s_cur".to_owned()], "step")?;

        // Encode invariants, step properties, and safety parts of temporal properties.
        let mut invariants = Vec::new();
        for &fid in &self.p.model.invariants {
            let f = &self.p.fns[fid.index()];
            invariants.push(self.encode_state_pred(&f.name, fid, "s_cur")?);
        }
        let mut step_properties = Vec::new();
        for &fid in &self.p.model.step_properties {
            let f = &self.p.fns[fid.index()];
            step_properties.push(self.encode_step_pred(&f.name, fid, "s_cur", "s_next")?);
        }
        let mut initial_props = Vec::new();
        self.extract_temporal_safety(&mut initial_props, &mut invariants, &mut step_properties)?;

        // Inductive conjuncts: prefer `model.inductive` when specified, otherwise fall back to
        // `model.invariants` (splitting top-level `&&` of each predicate for fine-grained CTIs).
        let mut inductive = Vec::new();
        let ind_fns = if self.p.model.inductive.is_empty() {
            &self.p.model.invariants
        } else {
            &self.p.model.inductive
        };
        for &fid in ind_fns {
            self.split_inductive_fn(fid, &mut inductive)?;
        }

        Ok(Encoded {
            program: self.p,
            preamble: self.preamble,
            state_sort,
            const_ints: self.const_ints,
            assumptions,
            state_typeok,
            total_map_candidates,
            init_branches,
            next_branches,
            invariants,
            initial_props,
            step_properties,
            inductive,
        })
    }

    fn state_ty(&self) -> Ty {
        self.p
            .tys
            .iter()
            .position(|t| *t == Type::Def(self.p.state))
            .map(|i| Ty(i as u32))
            .expect("state type in Program::tys")
    }

    pub(crate) fn sort(&self, ty: Ty) -> String {
        match &self.p.tys[ty.index()] {
            Type::Bool => "Bool".to_owned(),
            Type::Int | Type::Range { .. } => "Int".to_owned(),
            Type::Def(id) => format!("T_{}", id.0),
            Type::Set(elem) => format!("(Array {} Bool)", self.sort(*elem)),
            Type::Map(k, v) => format!("(Array {} Opt_{})", self.sort(*k), v.0),
            Type::Seq(elem) => format!("(Seq {})", self.sort(*elem)),
            Type::Tuple(_) => format!("Tup_{}", ty.0),
        }
    }

    fn emit_atom_types(&mut self) -> Result<(), EncodeError> {
        for (i, def) in self.p.types.iter().enumerate() {
            match &def.kind {
                TypeDefKind::Atoms(names) => {
                    if names.is_empty() {
                        return Err(EncodeError::new(
                            format!("atom type `{}` has no atoms", def.name),
                            Some(def.span),
                        ));
                    }
                    write!(self.preamble, "(declare-datatypes ((T_{i} 0)) ((").unwrap();
                    for a in 0..names.len() {
                        write!(self.preamble, "(T_{i}_a{a})").unwrap();
                    }
                    writeln!(self.preamble, ")))\n").unwrap();
                }
                TypeDefKind::Abstract => {
                    writeln!(self.preamble, "(declare-sort T_{i} 0)\n").unwrap();
                }
                TypeDefKind::Struct(_) | TypeDefKind::Variant(_) => {}
            }
        }
        Ok(())
    }

    fn emit_datatypes(&mut self) -> Result<(), EncodeError> {
        let mut nodes = Vec::new();
        for (i, def) in self.p.types.iter().enumerate() {
            if matches!(def.kind, TypeDefKind::Struct(_) | TypeDefKind::Variant(_)) {
                nodes.push(DtNode::Def(TypeId(i as u32)));
            }
        }
        let mut tuple_list: Vec<Ty> = self.tuple_tys.iter().copied().collect();
        tuple_list.sort();
        for ty in tuple_list {
            nodes.push(DtNode::Tuple(ty));
        }
        let mut opt_list: Vec<Ty> = self.opt_tys.iter().copied().collect();
        opt_list.sort();
        for ty in opt_list {
            nodes.push(DtNode::Opt(ty));
        }
        if nodes.is_empty() {
            return Ok(());
        }

        // Tarjan SCC in reverse topological order (dependencies emitted first).
        let deps = |node: DtNode| -> Vec<DtNode> {
            let mut out = Vec::new();
            let mut add_ty = |ty: Ty| self.collect_dt_deps(ty, &mut out);
            match node {
                DtNode::Def(id) => match &self.p.types[id.index()].kind {
                    TypeDefKind::Struct(fields) => {
                        for f in fields {
                            add_ty(f.ty);
                        }
                    }
                    TypeDefKind::Variant(ctors) => {
                        for c in ctors {
                            for f in &c.fields {
                                add_ty(f.ty);
                            }
                        }
                    }
                    TypeDefKind::Atoms(_) | TypeDefKind::Abstract => {}
                },
                DtNode::Tuple(ty) => {
                    if let Type::Tuple(elems) = &self.p.tys[ty.index()] {
                        for &e in elems {
                            add_ty(e);
                        }
                    }
                }
                DtNode::Opt(v) => add_ty(v),
            }
            out
        };

        let mut index = 0u32;
        let mut indices: FxHashMap<DtNode, u32> = FxHashMap::default();
        let mut lowlink: FxHashMap<DtNode, u32> = FxHashMap::default();
        let mut on_stack: FxHashSet<DtNode> = FxHashSet::default();
        let mut stack = Vec::new();
        let mut sccs: Vec<Vec<DtNode>> = Vec::new();

        #[allow(clippy::too_many_arguments)]
        fn strongconnect(
            v: DtNode,
            deps: &dyn Fn(DtNode) -> Vec<DtNode>,
            index: &mut u32,
            indices: &mut FxHashMap<DtNode, u32>,
            lowlink: &mut FxHashMap<DtNode, u32>,
            on_stack: &mut FxHashSet<DtNode>,
            stack: &mut Vec<DtNode>,
            sccs: &mut Vec<Vec<DtNode>>,
        ) {
            indices.insert(v, *index);
            lowlink.insert(v, *index);
            *index += 1;
            stack.push(v);
            on_stack.insert(v);
            for w in deps(v) {
                if !indices.contains_key(&w) {
                    strongconnect(w, deps, index, indices, lowlink, on_stack, stack, sccs);
                    let lw = lowlink[&w];
                    let lv = lowlink.get_mut(&v).unwrap();
                    if lw < *lv {
                        *lv = lw;
                    }
                } else if on_stack.contains(&w) {
                    let iw = indices[&w];
                    let lv = lowlink.get_mut(&v).unwrap();
                    if iw < *lv {
                        *lv = iw;
                    }
                }
            }
            if lowlink[&v] == indices[&v] {
                let mut scc = Vec::new();
                while let Some(w) = stack.pop() {
                    on_stack.remove(&w);
                    scc.push(w);
                    if w == v {
                        break;
                    }
                }
                sccs.push(scc);
            }
        }

        for &n in &nodes {
            if !indices.contains_key(&n) {
                strongconnect(
                    n,
                    &deps,
                    &mut index,
                    &mut indices,
                    &mut lowlink,
                    &mut on_stack,
                    &mut stack,
                    &mut sccs,
                );
            }
        }

        for scc in sccs {
            write!(self.preamble, "(declare-datatypes (").unwrap();
            for &n in &scc {
                match n {
                    DtNode::Def(id) => write!(self.preamble, "(T_{} 0)", id.0).unwrap(),
                    DtNode::Tuple(ty) => write!(self.preamble, "(Tup_{} 0)", ty.0).unwrap(),
                    DtNode::Opt(v) => write!(self.preamble, "(Opt_{} 0)", v.0).unwrap(),
                }
            }
            write!(self.preamble, ") (").unwrap();
            for &n in &scc {
                match n {
                    DtNode::Def(id) => match &self.p.types[id.index()].kind {
                        TypeDefKind::Struct(fields) => {
                            if fields.is_empty() {
                                write!(self.preamble, "((mk_T_{}))", id.0).unwrap();
                            } else {
                                write!(self.preamble, "((mk_T_{}", id.0).unwrap();
                                for (fi, f) in fields.iter().enumerate() {
                                    write!(
                                        self.preamble,
                                        " (T_{}_f{fi} {})",
                                        id.0,
                                        self.sort(f.ty)
                                    )
                                    .unwrap();
                                }
                                write!(self.preamble, "))").unwrap();
                            }
                        }
                        TypeDefKind::Variant(ctors) => {
                            write!(self.preamble, "(").unwrap();
                            for (ci, c) in ctors.iter().enumerate() {
                                if c.fields.is_empty() {
                                    write!(self.preamble, "(T_{}_c{ci})", id.0).unwrap();
                                } else {
                                    write!(self.preamble, "(T_{}_c{ci}", id.0).unwrap();
                                    for (fi, f) in c.fields.iter().enumerate() {
                                        write!(
                                            self.preamble,
                                            " (T_{}_c{ci}_f{fi} {})",
                                            id.0,
                                            self.sort(f.ty)
                                        )
                                        .unwrap();
                                    }
                                    write!(self.preamble, ")").unwrap();
                                }
                            }
                            write!(self.preamble, ")").unwrap();
                        }
                        TypeDefKind::Atoms(_) | TypeDefKind::Abstract => {}
                    },
                    DtNode::Tuple(ty) => {
                        let Type::Tuple(elems) = &self.p.tys[ty.index()] else { unreachable!() };
                        if elems.is_empty() {
                            write!(self.preamble, "((mk_Tup_{}))", ty.0).unwrap();
                        } else {
                            write!(self.preamble, "((mk_Tup_{}", ty.0).unwrap();
                            for (i, &e) in elems.iter().enumerate() {
                                write!(self.preamble, " (tup_{}_{i} {})", ty.0, self.sort(e))
                                    .unwrap();
                            }
                            write!(self.preamble, "))").unwrap();
                        }
                    }
                    DtNode::Opt(v) => {
                        let vs = self.sort(v);
                        write!(
                            self.preamble,
                            "((OptNone_{0}) (OptSome_{0} (opt_val_{0} {vs})))",
                            v.0
                        )
                        .unwrap();
                    }
                }
            }
            writeln!(self.preamble, "))").unwrap();
        }
        Ok(())
    }

    fn collect_dt_deps(&self, ty: Ty, out: &mut Vec<DtNode>) {
        match &self.p.tys[ty.index()] {
            Type::Bool | Type::Int | Type::Range { .. } => {}
            Type::Def(id) => {
                if matches!(
                    self.p.types[id.index()].kind,
                    TypeDefKind::Struct(_) | TypeDefKind::Variant(_)
                ) {
                    out.push(DtNode::Def(*id));
                }
            }
            Type::Set(e) | Type::Seq(e) => self.collect_dt_deps(*e, out),
            Type::Map(k, v) => {
                self.collect_dt_deps(*k, out);
                out.push(DtNode::Opt(*v));
            }
            Type::Tuple(_) => out.push(DtNode::Tuple(ty)),
        }
    }

    fn eval_const_ints(&mut self) {
        for (i, c) in self.p.consts.iter().enumerate() {
            if let Some(value) = &c.value
                && let Some(n) = self.eval_int_expr(value)
            {
                self.const_ints.insert(ConstId(i as u32), n);
            }
        }
    }

    fn eval_int_expr(&self, e: &Expr) -> Option<i64> {
        match &e.kind {
            ExprKind::Int(n) => Some(*n),
            ExprKind::Const(id) => self.const_ints.get(id).copied(),
            ExprKind::Unary(UnOp::Neg, inner) => self.eval_int_expr(inner)?.checked_neg(),
            ExprKind::Binary(op, a, b) => {
                let (a, b) = (self.eval_int_expr(a)?, self.eval_int_expr(b)?);
                match op {
                    BinOp::Add => a.checked_add(b),
                    BinOp::Sub => a.checked_sub(b),
                    BinOp::Mul => a.checked_mul(b),
                    BinOp::Div if b != 0 => a.checked_div(b),
                    BinOp::Rem if b != 0 => a.checked_rem(b),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn declare_consts(&mut self) {
        for i in 0..self.p.consts.len() {
            let sort = self.sort(self.p.consts[i].ty);
            writeln!(self.preamble, "(declare-const c_{i} {sort})").unwrap();
        }
    }

    fn define_consts(&mut self) -> Result<(), EncodeError> {
        for i in 0..self.p.consts.len() {
            let c = &self.p.consts[i];
            if let Some(value) = &c.value {
                let mut ctx = ExprCtx::new(self, &c.locals, FxHashMap::default());
                let val = ctx.expr(value)?;
                let skolems = ctx.skolems;
                let axioms = ctx.axioms;
                for (name, s) in skolems {
                    writeln!(self.preamble, "(declare-const {name} {s})").unwrap();
                }
                for ax in axioms {
                    writeln!(self.preamble, "(assert {ax})").unwrap();
                }
                writeln!(self.preamble, "(assert (= c_{i} {val}))").unwrap();
            } else if self.ty_needs_typeok(c.ty) {
                writeln!(self.preamble, "(assert (typeok_{} c_{i}))", c.ty.0).unwrap();
            }
        }
        Ok(())
    }

    fn compute_needs_typeok(&mut self) {
        // Fixpoint over all Ty so recursive types terminate cleanly.
        let n = self.p.tys.len();
        let mut flags = vec![false; n];
        loop {
            let mut changed = false;
            for i in 0..n {
                if flags[i] {
                    continue;
                }
                let need = match &self.p.tys[i] {
                    Type::Bool | Type::Int => false,
                    Type::Range { .. } => true,
                    Type::Set(e) | Type::Seq(e) => flags[e.index()],
                    Type::Map(k, v) => flags[k.index()] || flags[v.index()],
                    Type::Tuple(es) => es.iter().any(|e| flags[e.index()]),
                    Type::Def(id) => match &self.p.types[id.index()].kind {
                        TypeDefKind::Atoms(_) | TypeDefKind::Abstract => false,
                        TypeDefKind::Struct(fields) => fields.iter().any(|f| flags[f.ty.index()]),
                        TypeDefKind::Variant(ctors) => {
                            ctors.iter().any(|c| c.fields.iter().any(|f| flags[f.ty.index()]))
                        }
                    },
                };
                if need {
                    flags[i] = true;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        for (i, need) in flags.into_iter().enumerate() {
            self.needs_typeok.insert(Ty(i as u32), need);
        }
    }

    pub(crate) fn ty_needs_typeok(&self, ty: Ty) -> bool {
        self.needs_typeok.get(&ty).copied().unwrap_or(false)
    }

    fn emit_typeok_fns(&mut self) -> Result<(), EncodeError> {
        // Emit non-recursive TypeOK predicates in order; recursive TypeOK uses `define-fun-rec`.
        let n = self.p.tys.len();
        let mut emitted = vec![false; n];
        let mut visiting = vec![false; n];
        for i in 0..n {
            if self.ty_needs_typeok(Ty(i as u32)) {
                self.emit_typeok_ty(Ty(i as u32), &mut emitted, &mut visiting)?;
            }
        }
        Ok(())
    }

    fn emit_typeok_ty(
        &mut self,
        ty: Ty,
        emitted: &mut [bool],
        visiting: &mut [bool],
    ) -> Result<(), EncodeError> {
        if emitted[ty.index()] || !self.ty_needs_typeok(ty) {
            return Ok(());
        }
        if visiting[ty.index()] {
            return Err(EncodeError::new(
                "recursive types with range bounds are not supported in SMT yet",
                None,
            ));
        }
        visiting[ty.index()] = true;
        // Emit dependencies first.
        match &self.p.tys[ty.index()] {
            Type::Set(e) | Type::Seq(e) => self.emit_typeok_ty(*e, emitted, visiting)?,
            Type::Map(k, v) => {
                self.emit_typeok_ty(*k, emitted, visiting)?;
                self.emit_typeok_ty(*v, emitted, visiting)?;
            }
            Type::Tuple(es) => {
                for &e in es {
                    self.emit_typeok_ty(e, emitted, visiting)?;
                }
            }
            Type::Def(id) => match &self.p.types[id.index()].kind {
                TypeDefKind::Struct(fields) => {
                    for f in fields {
                        self.emit_typeok_ty(f.ty, emitted, visiting)?;
                    }
                }
                TypeDefKind::Variant(ctors) => {
                    for c in ctors {
                        for f in &c.fields {
                            self.emit_typeok_ty(f.ty, emitted, visiting)?;
                        }
                    }
                }
                TypeDefKind::Atoms(_) | TypeDefKind::Abstract => {}
            },
            Type::Bool | Type::Int | Type::Range { .. } => {}
        }
        let sort = self.sort(ty);
        let body = self.typeok_expr(ty, "x");
        writeln!(self.preamble, "(define-fun typeok_{} ((x {sort})) Bool {body})", ty.0).unwrap();
        visiting[ty.index()] = false;
        emitted[ty.index()] = true;
        Ok(())
    }

    fn typeok_expr(&self, ty: Ty, var: &str) -> String {
        match &self.p.tys[ty.index()] {
            Type::Bool | Type::Int => "true".to_owned(),
            Type::Range { lo, hi } => format!("(and (<= c_{} {var}) (<= {var} c_{}))", lo.0, hi.0),
            Type::Set(e) => {
                if !self.ty_needs_typeok(*e) {
                    "true".to_owned()
                } else {
                    let es = self.sort(*e);
                    format!("(forall ((__e {es})) (=> (select {var} __e) (typeok_{} __e)))", e.0)
                }
            }
            Type::Seq(e) => {
                if !self.ty_needs_typeok(*e) {
                    "true".to_owned()
                } else {
                    format!(
                        "(forall ((__i Int)) (=> (and (<= 0 __i) (< __i (seq.len {var}))) \
                         (typeok_{} (seq.nth {var} __i))))",
                        e.0
                    )
                }
            }
            Type::Map(k, v) => {
                let mut parts = Vec::new();
                if self.ty_needs_typeok(*k) {
                    parts.push(format!("(typeok_{} __k)", k.0));
                }
                if self.ty_needs_typeok(*v) {
                    parts.push(format!("(typeok_{} (opt_val_{} (select {var} __k)))", v.0, v.0));
                }
                if parts.is_empty() {
                    "true".to_owned()
                } else {
                    let ks = self.sort(*k);
                    let rhs = smt_and(&parts);
                    format!(
                        "(forall ((__k {ks})) (=> ((_ is OptSome_{}) (select {var} __k)) {rhs}))",
                        v.0
                    )
                }
            }
            Type::Tuple(es) => {
                let mut parts = Vec::new();
                for (i, &e) in es.iter().enumerate() {
                    if self.ty_needs_typeok(e) {
                        parts.push(format!("(typeok_{} (tup_{}_{i} {var}))", e.0, ty.0));
                    }
                }
                smt_and(&parts)
            }
            Type::Def(id) => match &self.p.types[id.index()].kind {
                TypeDefKind::Atoms(_) | TypeDefKind::Abstract => "true".to_owned(),
                TypeDefKind::Struct(fields) => {
                    let mut parts = Vec::new();
                    for (fi, f) in fields.iter().enumerate() {
                        if self.ty_needs_typeok(f.ty) {
                            parts.push(format!("(typeok_{} (T_{}_f{fi} {var}))", f.ty.0, id.0));
                        }
                    }
                    smt_and(&parts)
                }
                TypeDefKind::Variant(ctors) => {
                    let mut parts = Vec::new();
                    for (ci, c) in ctors.iter().enumerate() {
                        let mut fparts = Vec::new();
                        for (fi, f) in c.fields.iter().enumerate() {
                            if self.ty_needs_typeok(f.ty) {
                                fparts.push(format!(
                                    "(typeok_{} (T_{}_c{ci}_f{fi} {var}))",
                                    f.ty.0, id.0
                                ));
                            }
                        }
                        if !fparts.is_empty() {
                            let rhs = smt_and(&fparts);
                            parts.push(format!("(=> ((_ is T_{}_c{ci}) {var}) {rhs})", id.0));
                        }
                    }
                    smt_and(&parts)
                }
            },
        }
    }

    fn emit_total_map_candidates(&mut self, state_sort: &str) -> Vec<(usize, String, String)> {
        let mut out = Vec::new();
        let TypeDefKind::Struct(fields) = &self.p.types[self.p.state.index()].kind else {
            return out;
        };
        for (fi, field) in fields.iter().enumerate() {
            if let Type::Map(k, v) = &self.p.tys[field.ty.index()] {
                let ks = self.sort(*k);
                let in_k = if self.ty_needs_typeok(*k) {
                    format!("(typeok_{} __k)", k.0)
                } else {
                    "true".to_owned()
                };
                let fn_name = format!("dom_f{fi}");
                let accessor = format!("(T_{}_f{fi} s)", self.p.state.0);
                writeln!(
                    self.preamble,
                    "(define-fun {fn_name} ((s {state_sort})) Bool \
                     (forall ((__k {ks})) (= ((_ is OptSome_{}) (select {accessor} __k)) {in_k})))",
                    v.0
                )
                .unwrap();
                out.push((fi, field.name.clone(), fn_name));
            }
        }
        out
    }

    fn emit_functions(&mut self) -> Result<(), EncodeError> {
        // Emit non-recursive functions that don't require extra Skolem axioms as `define-fun`,
        // in topological call order.
        let n = self.p.fns.len();
        let mut visited = vec![false; n];
        for i in 0..n {
            self.try_emit_fn(FnId(i as u32), &mut visited)?;
        }
        Ok(())
    }

    fn try_emit_fn(&mut self, fid: FnId, visited: &mut [bool]) -> Result<(), EncodeError> {
        if visited[fid.index()] {
            return Ok(());
        }
        visited[fid.index()] = true;
        let f = &self.p.fns[fid.index()];
        if f.recursive || expr_needs_skolem(&f.body) {
            return Ok(());
        }
        // Emit callees first.
        let mut callees = Vec::new();
        collect_callees(&f.body, &mut callees);
        for callee in callees {
            self.try_emit_fn(callee, visited)?;
        }
        let mut env = FxHashMap::default();
        let mut params = String::new();
        for i in 0..f.params {
            let pname = format!("p_{i}");
            let psort = self.sort(f.locals[i as usize].ty);
            write!(params, "({pname} {psort}) ").unwrap();
            env.insert(LocalId(i), pname);
        }
        let ret_sort = self.sort(f.ret);
        let mut ctx = ExprCtx::new(self, &f.locals, env);
        let body = match ctx.expr(&f.body) {
            Ok(b) if ctx.skolems.is_empty() && ctx.axioms.is_empty() => b,
            _ => return Ok(()),
        };
        writeln!(self.preamble, "(define-fun fn_{} ({params}) {ret_sort} {body})", fid.0).unwrap();
        self.fn_defined.insert(fid);
        Ok(())
    }

    fn encode_state_pred(
        &mut self,
        name: &str,
        fid: FnId,
        state_var: &str,
    ) -> Result<NamedPred, EncodeError> {
        if self.fn_defined.contains(&fid) {
            return Ok(NamedPred {
                name: name.to_owned(),
                smt: format!("(fn_{} {state_var})", fid.0),
                skolems: Vec::new(),
                axioms: Vec::new(),
            });
        }
        let f = &self.p.fns[fid.index()];
        let mut env = FxHashMap::default();
        env.insert(LocalId(0), state_var.to_owned());
        let mut ctx = ExprCtx::new(self, &f.locals, env);
        let smt = ctx.expr(&f.body)?;
        Ok(NamedPred { name: name.to_owned(), smt, skolems: ctx.skolems, axioms: ctx.axioms })
    }

    fn encode_step_pred(
        &mut self,
        name: &str,
        fid: FnId,
        cur_var: &str,
        next_var: &str,
    ) -> Result<NamedPred, EncodeError> {
        if self.fn_defined.contains(&fid) {
            return Ok(NamedPred {
                name: name.to_owned(),
                smt: format!("(fn_{} {cur_var} {next_var})", fid.0),
                skolems: Vec::new(),
                axioms: Vec::new(),
            });
        }
        let f = &self.p.fns[fid.index()];
        let mut env = FxHashMap::default();
        env.insert(LocalId(0), cur_var.to_owned());
        env.insert(LocalId(1), next_var.to_owned());
        let mut ctx = ExprCtx::new(self, &f.locals, env);
        let smt = ctx.expr(&f.body)?;
        Ok(NamedPred { name: name.to_owned(), smt, skolems: ctx.skolems, axioms: ctx.axioms })
    }

    fn split_inductive_fn(
        &mut self,
        fid: FnId,
        out: &mut Vec<NamedPred>,
    ) -> Result<(), EncodeError> {
        let f = &self.p.fns[fid.index()];
        let mut parts = Vec::new();
        collect_conjuncts(&f.body, &mut parts);
        if parts.len() <= 1 {
            out.push(self.encode_state_pred(&f.name, fid, "s_cur")?);
            return Ok(());
        }
        for (idx, part) in parts.into_iter().enumerate() {
            let mut env = FxHashMap::default();
            env.insert(LocalId(0), "s_cur".to_owned());
            let mut ctx = ExprCtx::new(self, &f.locals, env);
            let smt = ctx.expr(part)?;
            out.push(NamedPred {
                name: format!("{}#{}", f.name, idx + 1),
                smt,
                skolems: ctx.skolems,
                axioms: ctx.axioms,
            });
        }
        Ok(())
    }

    fn extract_temporal_safety(
        &mut self,
        initial: &mut Vec<NamedPred>,
        invariants: &mut Vec<NamedPred>,
        step_properties: &mut Vec<NamedPred>,
    ) -> Result<(), EncodeError> {
        for prop in &self.p.model.properties {
            let mut stack = vec![(&prop.formula, Vec::<(LocalId, &Domain)>::new())];
            while let Some((t, binders)) = stack.pop() {
                match t {
                    Temporal::And(xs) => {
                        for x in xs.iter().rev() {
                            stack.push((x, binders.clone()));
                        }
                    }
                    Temporal::All(local, dom, inner) => {
                        let mut b = binders;
                        b.push((*local, dom));
                        stack.push((inner, b));
                    }
                    Temporal::State(fid, args) => {
                        let pred = self.encode_temporal_part(
                            &prop.name,
                            &prop.locals,
                            &binders,
                            *fid,
                            args,
                            "s_cur",
                            None,
                        )?;
                        initial.push(pred);
                    }
                    Temporal::Always(inner) => match inner.as_ref() {
                        Temporal::State(fid, args) => {
                            let pred = self.encode_temporal_part(
                                &prop.name,
                                &prop.locals,
                                &binders,
                                *fid,
                                args,
                                "s_cur",
                                None,
                            )?;
                            invariants.push(pred);
                        }
                        Temporal::Step(fid, args) => {
                            let pred = self.encode_temporal_part(
                                &prop.name,
                                &prop.locals,
                                &binders,
                                *fid,
                                args,
                                "s_cur",
                                Some("s_next"),
                            )?;
                            step_properties.push(pred);
                        }
                        _ => {}
                    },
                    _ => {}
                }
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn encode_temporal_part(
        &mut self,
        name: &str,
        locals: &'p [spock_ir::Local],
        binders: &[(LocalId, &Domain)],
        fid: FnId,
        args: &[Expr],
        cur_var: &str,
        next_var: Option<&str>,
    ) -> Result<NamedPred, EncodeError> {
        let mut ctx = ExprCtx::new(self, locals, FxHashMap::default());
        let mut binder_sorts = Vec::new();
        let mut dom_conds = Vec::new();
        for &(lid, dom) in binders {
            let bname = ctx.enc.fresh("qb");
            let bty = locals[lid.index()].ty;
            let bsort = ctx.enc.sort(bty);
            let cond = ctx.in_domain(&bname, bty, dom)?;
            if cond != "true" {
                dom_conds.push(cond);
            }
            ctx.env.insert(lid, bname.clone());
            binder_sorts.push((bname, bsort));
        }
        let mut call_args = vec![cur_var.to_owned()];
        if let Some(nv) = next_var {
            call_args.push(nv.to_owned());
        }
        for a in args {
            call_args.push(ctx.expr(a)?);
        }
        let call = ctx.call_fn(fid, call_args)?;
        let smt = if binder_sorts.is_empty() {
            call
        } else {
            let decls = binder_sorts
                .iter()
                .map(|(n, s)| format!("({n} {s})"))
                .collect::<Vec<_>>()
                .join(" ");
            let body = if dom_conds.is_empty() {
                call
            } else {
                format!("(=> {} {call})", smt_and(&dom_conds))
            };
            format!("(forall ({decls}) {body})")
        };
        Ok(NamedPred { name: name.to_owned(), smt, skolems: ctx.skolems, axioms: ctx.axioms })
    }

    fn expand_action(
        &mut self,
        action: ActionId,
        arg_exprs: &[String],
        prefix: &str,
    ) -> Result<Vec<Branch>, EncodeError> {
        let act = &self.p.actions[action.index()];
        let mut env = FxHashMap::default();
        let mut args_meta = Vec::new();
        for (i, expr) in arg_exprs.iter().enumerate() {
            env.insert(LocalId(i as u32), expr.clone());
            // Skip `self` (param 0) when recording step arguments if action takes `self`.
            if i > 0 {
                let loc = &act.locals[i];
                args_meta.push((loc.name.clone(), loc.ty, expr.clone()));
            }
        }
        let mut out = Vec::new();
        let mut state = StepState {
            action,
            args: args_meta,
            skolems: Vec::new(),
            axioms: Vec::new(),
            guards: Vec::new(),
        };
        self.expand_step(action, &act.body, &env, &mut state, prefix, &mut out)?;
        Ok(out)
    }

    fn expand_step(
        &mut self,
        cur_action: ActionId,
        step: &Step,
        env: &FxHashMap<LocalId, String>,
        st: &mut StepState,
        prefix: &str,
        out: &mut Vec<Branch>,
    ) -> Result<(), EncodeError> {
        let locals = &self.p.actions[cur_action.index()].locals;
        match step {
            Step::Stop => Ok(()),
            Step::Yield(expr) => {
                let mut ctx = ExprCtx::new(self, locals, env.clone());
                let next = ctx.expr(expr)?;
                let mut skolems = st.skolems.clone();
                skolems.extend(ctx.skolems);
                let mut axioms = st.axioms.clone();
                axioms.extend(ctx.axioms);
                out.push(Branch {
                    action: st.action,
                    args: st.args.clone(),
                    skolems,
                    axioms,
                    guard: smt_and(&st.guards),
                    next,
                });
                Ok(())
            }
            Step::Let { local, value, then } => {
                let mut ctx = ExprCtx::new(self, locals, env.clone());
                let val = ctx.expr(value)?;
                let skolems = ctx.skolems;
                let axioms = ctx.axioms;
                let vname = self.fresh(&format!("{prefix}_let"));
                let vsort = self.sort(value.ty);
                let mut next_st = st.clone();
                next_st.skolems.extend(skolems);
                next_st.axioms.extend(axioms);
                next_st.skolems.push((vname.clone(), vsort));
                next_st.guards.push(format!("(= {vname} {val})"));
                let mut next_env = env.clone();
                next_env.insert(*local, vname);
                self.expand_step(cur_action, then, &next_env, &mut next_st, prefix, out)
            }
            Step::OneOf { local, domain, then } => {
                let lty = locals[local.index()].ty;
                let vname = self.fresh(&format!("{prefix}_ch"));
                let vsort = self.sort(lty);
                let mut ctx = ExprCtx::new(self, locals, env.clone());
                let cond = ctx.in_domain(&vname, lty, domain)?;
                let mut next_st = st.clone();
                next_st.skolems.extend(ctx.skolems);
                next_st.axioms.extend(ctx.axioms);
                next_st.skolems.push((vname.clone(), vsort));
                if cond != "true" {
                    next_st.guards.push(cond);
                }
                let mut next_env = env.clone();
                next_env.insert(*local, vname);
                self.expand_step(cur_action, then, &next_env, &mut next_st, prefix, out)
            }
            Step::Any(branches) => {
                for b in branches {
                    let mut sub = st.clone();
                    self.expand_step(cur_action, b, env, &mut sub, prefix, out)?;
                }
                Ok(())
            }
            Step::If { cond, then, otherwise } => {
                let mut ctx = ExprCtx::new(self, locals, env.clone());
                let c = ctx.expr(cond)?;
                let mut base = st.clone();
                base.skolems.extend(ctx.skolems);
                base.axioms.extend(ctx.axioms);
                if !matches!(then.as_ref(), Step::Stop) {
                    let mut t_st = base.clone();
                    t_st.guards.push(c.clone());
                    self.expand_step(cur_action, then, env, &mut t_st, prefix, out)?;
                }
                if !matches!(otherwise.as_ref(), Step::Stop) {
                    let mut e_st = base;
                    e_st.guards.push(format!("(not {c})"));
                    self.expand_step(cur_action, otherwise, env, &mut e_st, prefix, out)?;
                }
                Ok(())
            }
            Step::Match { scrutinee, arms } => {
                let mut ctx = ExprCtx::new(self, locals, env.clone());
                let scr = ctx.expr(scrutinee)?;
                let skolems = ctx.skolems;
                let axioms = ctx.axioms;
                let sname = self.fresh(&format!("{prefix}_scr"));
                let ssort = self.sort(scrutinee.ty);
                let mut base = st.clone();
                base.skolems.extend(skolems);
                base.axioms.extend(axioms);
                base.skolems.push((sname.clone(), ssort));
                base.guards.push(format!("(= {sname} {scr})"));

                let mut prior_missed = Vec::new();
                for (pat, body) in arms {
                    let mut arm_env = env.clone();
                    let cond = self.pattern_match(pat, &sname, scrutinee.ty, &mut arm_env);
                    if !matches!(body, Step::Stop) {
                        let mut arm_st = base.clone();
                        for prev in &prior_missed {
                            arm_st.guards.push(format!("(not {prev})"));
                        }
                        if cond != "true" {
                            arm_st.guards.push(cond.clone());
                        }
                        self.expand_step(cur_action, body, &arm_env, &mut arm_st, prefix, out)?;
                    }
                    if cond == "true" {
                        break;
                    }
                    prior_missed.push(cond);
                }
                Ok(())
            }
            Step::Bind { local, action, args, then } => {
                let mut ctx = ExprCtx::new(self, locals, env.clone());
                let mut evaluated = Vec::with_capacity(args.len());
                for a in args {
                    evaluated.push(ctx.expr(a)?);
                }
                let mut base = st.clone();
                base.skolems.extend(ctx.skolems);
                base.axioms.extend(ctx.axioms);

                let callee = &self.p.actions[action.index()];
                let mut callee_env = FxHashMap::default();
                let mut callee_args = Vec::new();
                for (i, val) in evaluated.iter().enumerate() {
                    callee_env.insert(LocalId(i as u32), val.clone());
                    if i > 0 {
                        let loc = &callee.locals[i];
                        callee_args.push((loc.name.clone(), loc.ty, val.clone()));
                    }
                }
                let is_tail_yield = matches!(
                    then.as_ref(),
                    Step::Yield(Expr { kind: ExprKind::Local(l), .. }) if *l == *local
                );
                if is_tail_yield {
                    base.action = *action;
                    base.args = callee_args;
                    return self.expand_step(
                        *action,
                        &callee.body,
                        &callee_env,
                        &mut base,
                        prefix,
                        out,
                    );
                }
                // Non-tail bind: expand callee branches, then continue with `then`.
                let mut mid_branches = Vec::new();
                let mut sub_st = StepState {
                    action: *action,
                    args: callee_args,
                    skolems: Vec::new(),
                    axioms: Vec::new(),
                    guards: Vec::new(),
                };
                self.expand_step(
                    *action,
                    &callee.body,
                    &callee_env,
                    &mut sub_st,
                    prefix,
                    &mut mid_branches,
                )?;
                for mb in mid_branches {
                    let mut cont_st = base.clone();
                    cont_st.skolems.extend(mb.skolems);
                    cont_st.axioms.extend(mb.axioms);
                    if mb.guard != "true" {
                        cont_st.guards.push(mb.guard);
                    }
                    let mut cont_env = env.clone();
                    cont_env.insert(*local, mb.next);
                    self.expand_step(cur_action, then, &cont_env, &mut cont_st, prefix, out)?;
                }
                Ok(())
            }
        }
    }

    fn pattern_match(
        &self,
        pat: &Pattern,
        scr: &str,
        ty: Ty,
        bindings: &mut FxHashMap<LocalId, String>,
    ) -> String {
        match pat {
            Pattern::Wild => "true".to_owned(),
            Pattern::Bind(id) => {
                bindings.insert(*id, scr.to_owned());
                "true".to_owned()
            }
            Pattern::Bool(b) => format!("(= {scr} {b})"),
            Pattern::Int(n) => format!("(= {scr} {})", smt_int(*n)),
            Pattern::Atom(tid, a) => format!("(= {scr} T_{}_a{a})", tid.0),
            Pattern::Ctor(tid, ci, pats) => {
                let mut conds = vec![format!("((_ is T_{}_c{ci}) {scr})", tid.0)];
                let TypeDefKind::Variant(ctors) = &self.p.types[tid.index()].kind else {
                    unreachable!()
                };
                let fields = &ctors[*ci as usize].fields;
                for (fi, (p, f)) in pats.iter().zip(fields.iter()).enumerate() {
                    let access = format!("(T_{}_c{ci}_f{fi} {scr})", tid.0);
                    let c = self.pattern_match(p, &access, f.ty, bindings);
                    if c != "true" {
                        conds.push(c);
                    }
                }
                smt_and(&conds)
            }
            Pattern::Tuple(pats) => {
                let Type::Tuple(elems) = &self.p.tys[ty.index()] else { unreachable!() };
                let mut conds = Vec::new();
                for (i, (p, &et)) in pats.iter().zip(elems.iter()).enumerate() {
                    let access = format!("(tup_{}_{i} {scr})", ty.0);
                    let c = self.pattern_match(p, &access, et, bindings);
                    if c != "true" {
                        conds.push(c);
                    }
                }
                smt_and(&conds)
            }
            Pattern::Or(pats) => {
                // Collect conditions for each alternative; bindings use ITE if any.
                let mut alts = Vec::new();
                let mut alt_bindings: Vec<(String, FxHashMap<LocalId, String>)> = Vec::new();
                for p in pats {
                    let mut b = FxHashMap::default();
                    let c = self.pattern_match(p, scr, ty, &mut b);
                    alts.push(c.clone());
                    alt_bindings.push((c, b));
                }
                if let Some((_, first)) = alt_bindings.first() {
                    for &lid in first.keys() {
                        let mut acc = alt_bindings.last().unwrap().1[&lid].clone();
                        for (c, b) in alt_bindings[..alt_bindings.len() - 1].iter().rev() {
                            acc = format!("(ite {c} {} {acc})", b[&lid]);
                        }
                        bindings.insert(lid, acc);
                    }
                }
                smt_or(&alts)
            }
        }
    }

    /// Finite enumeration of small concrete types (up to `limit` elements), for `.len()` on
    /// finite sets/maps.
    pub(crate) fn finite_elements(&self, ty: Ty, limit: usize) -> Option<Vec<String>> {
        match &self.p.tys[ty.index()] {
            Type::Bool => Some(vec!["false".to_owned(), "true".to_owned()]),
            Type::Int | Type::Seq(_) => None,
            Type::Range { lo, hi } => {
                let (&lo, &hi) = (self.const_ints.get(lo)?, self.const_ints.get(hi)?);
                if lo > hi {
                    return Some(Vec::new());
                }
                let count = hi.checked_sub(lo)?.checked_add(1)?;
                if count as usize > limit {
                    return None;
                }
                Some((lo..=hi).map(smt_int).collect())
            }
            Type::Def(id) => match &self.p.types[id.index()].kind {
                TypeDefKind::Atoms(names) => {
                    if names.len() > limit {
                        return None;
                    }
                    Some((0..names.len()).map(|a| format!("T_{}_a{a}", id.0)).collect())
                }
                TypeDefKind::Abstract => None,
                TypeDefKind::Struct(fields) => {
                    let mut acc = vec![Vec::new()];
                    for f in fields {
                        let elems = self.finite_elements(f.ty, limit)?;
                        if acc.len().saturating_mul(elems.len()) > limit {
                            return None;
                        }
                        let mut next = Vec::with_capacity(acc.len() * elems.len());
                        for prefix in &acc {
                            for e in &elems {
                                let mut row = prefix.clone();
                                row.push(e.clone());
                                next.push(row);
                            }
                        }
                        acc = next;
                    }
                    Some(
                        acc.into_iter()
                            .map(|row| {
                                if row.is_empty() {
                                    format!("mk_T_{}", id.0)
                                } else {
                                    format!("(mk_T_{} {})", id.0, row.join(" "))
                                }
                            })
                            .collect(),
                    )
                }
                TypeDefKind::Variant(ctors) => {
                    let mut out = Vec::new();
                    for (ci, c) in ctors.iter().enumerate() {
                        let mut acc = vec![Vec::new()];
                        for f in &c.fields {
                            let elems = self.finite_elements(f.ty, limit)?;
                            if acc.len().saturating_mul(elems.len()) > limit {
                                return None;
                            }
                            let mut next = Vec::with_capacity(acc.len() * elems.len());
                            for prefix in &acc {
                                for e in &elems {
                                    let mut row = prefix.clone();
                                    row.push(e.clone());
                                    next.push(row);
                                }
                            }
                            acc = next;
                        }
                        for row in acc {
                            if out.len() >= limit {
                                return None;
                            }
                            if row.is_empty() {
                                out.push(format!("T_{}_c{ci}", id.0));
                            } else {
                                out.push(format!("(T_{}_c{ci} {})", id.0, row.join(" ")));
                            }
                        }
                    }
                    Some(out)
                }
            },
            Type::Tuple(es) => {
                let mut acc = vec![Vec::new()];
                for &et in es {
                    let elems = self.finite_elements(et, limit)?;
                    if acc.len().saturating_mul(elems.len()) > limit {
                        return None;
                    }
                    let mut next = Vec::with_capacity(acc.len() * elems.len());
                    for prefix in &acc {
                        for e in &elems {
                            let mut row = prefix.clone();
                            row.push(e.clone());
                            next.push(row);
                        }
                    }
                    acc = next;
                }
                Some(
                    acc.into_iter()
                        .map(|row| {
                            if row.is_empty() {
                                format!("mk_Tup_{}", ty.0)
                            } else {
                                format!("(mk_Tup_{} {})", ty.0, row.join(" "))
                            }
                        })
                        .collect(),
                )
            }
            Type::Set(_) | Type::Map(_, _) => None,
        }
    }
}

#[derive(Clone)]
struct StepState {
    action: ActionId,
    args: Vec<(String, Ty, String)>,
    skolems: Vec<(String, String)>,
    axioms: Vec<String>,
    guards: Vec<String>,
}

struct ExprCtx<'a, 'p> {
    enc: &'a mut Encoder<'p>,
    locals: &'p [spock_ir::Local],
    env: FxHashMap<LocalId, String>,
    skolems: Vec<(String, String)>,
    axioms: Vec<String>,
}

impl<'a, 'p> ExprCtx<'a, 'p> {
    fn new(
        enc: &'a mut Encoder<'p>,
        locals: &'p [spock_ir::Local],
        env: FxHashMap<LocalId, String>,
    ) -> Self {
        ExprCtx { enc, locals, env, skolems: Vec::new(), axioms: Vec::new() }
    }

    fn expr(&mut self, e: &Expr) -> Result<String, EncodeError> {
        match &e.kind {
            ExprKind::Bool(b) => Ok(b.to_string()),
            ExprKind::Int(n) => Ok(smt_int(*n)),
            ExprKind::Atom(tid, a) => Ok(format!("T_{}_a{a}", tid.0)),
            ExprKind::Const(id) => Ok(format!("c_{}", id.0)),
            ExprKind::Local(id) => Ok(self.env.get(id).cloned().expect("local bound before use")),
            ExprKind::Field(base, fi) => {
                let Type::Def(tid) = self.enc.p.tys[base.ty.index()] else { unreachable!() };
                let b = self.expr(base)?;
                Ok(format!("(T_{}_f{fi} {b})", tid.0))
            }
            ExprKind::Component(base, ci) => {
                let b = self.expr(base)?;
                Ok(format!("(tup_{}_{ci} {b})", base.ty.0))
            }
            ExprKind::Index(base, key) => {
                let b = self.expr(base)?;
                let k = self.expr(key)?;
                match &self.enc.p.tys[base.ty.index()] {
                    Type::Map(_, v) => Ok(format!("(opt_val_{} (select {b} {k}))", v.0)),
                    Type::Seq(_) => Ok(format!("(seq.nth {b} {k})")),
                    _ => unreachable!("index on non-map/seq"),
                }
            }
            ExprKind::Unary(op, inner) => {
                let x = self.expr(inner)?;
                match op {
                    UnOp::Not => Ok(format!("(not {x})")),
                    UnOp::Neg => Ok(format!("(- {x})")),
                }
            }
            ExprKind::Binary(op, a, b) => {
                let sa = self.expr(a)?;
                let sb = self.expr(b)?;
                Ok(match op {
                    BinOp::And => format!("(and {sa} {sb})"),
                    BinOp::Or => format!("(or {sa} {sb})"),
                    BinOp::Implies => format!("(=> {sa} {sb})"),
                    BinOp::Eq | BinOp::Ne => {
                        let eq = if let Type::Set(et) = self.enc.p.tys[a.ty.index()]
                            && let Some(elems) = self.enc.finite_elements(et, 16)
                        {
                            let conds: Vec<String> = elems
                                .into_iter()
                                .map(|el| format!("(= (select {sa} {el}) (select {sb} {el}))"))
                                .collect();
                            smt_and(&conds)
                        } else {
                            format!("(= {sa} {sb})")
                        };
                        if *op == BinOp::Ne { format!("(not {eq})") } else { eq }
                    }
                    BinOp::Lt => format!("(< {sa} {sb})"),
                    BinOp::Le => format!("(<= {sa} {sb})"),
                    BinOp::Gt => format!("(> {sa} {sb})"),
                    BinOp::Ge => format!("(>= {sa} {sb})"),
                    BinOp::Add => format!("(+ {sa} {sb})"),
                    BinOp::Sub => format!("(- {sa} {sb})"),
                    BinOp::Mul => format!("(* {sa} {sb})"),
                    BinOp::Div => format!("(spock_div {sa} {sb})"),
                    BinOp::Rem => format!("(spock_rem {sa} {sb})"),
                    BinOp::Union => format!("((_ map or) {sa} {sb})"),
                    BinOp::Intersect => format!("((_ map and) {sa} {sb})"),
                    BinOp::Diff => format!("((_ map and) {sa} ((_ map not) {sb}))"),
                    BinOp::In => format!("(select {sb} {sa})"),
                    BinOp::Subset => {
                        let Type::Set(et) = self.enc.p.tys[a.ty.index()] else { unreachable!() };
                        if let Some(elems) = self.enc.finite_elements(et, 16) {
                            let conds: Vec<String> = elems
                                .into_iter()
                                .map(|el| format!("(=> (select {sa} {el}) (select {sb} {el}))"))
                                .collect();
                            smt_and(&conds)
                        } else {
                            let es = self.enc.sort(et);
                            let v = self.enc.fresh("x");
                            format!(
                                "(forall (({v} {es})) (=> (select {sa} {v}) (select {sb} {v})))"
                            )
                        }
                    }
                    BinOp::Concat => format!("(seq.++ {sa} {sb})"),
                })
            }
            ExprKind::Builtin(b, args) => self.builtin(*b, args, e.ty, e.span),
            ExprKind::Call(fid, args) => {
                let mut evaled = Vec::with_capacity(args.len());
                for a in args {
                    evaled.push(self.expr(a)?);
                }
                self.call_fn(*fid, evaled)
            }
            ExprKind::If { cond, then, otherwise } => {
                let c = self.expr(cond)?;
                let t = self.expr(then)?;
                let o = self.expr(otherwise)?;
                Ok(format!("(ite {c} {t} {o})"))
            }
            ExprKind::Match { scrutinee, arms } => {
                let scr = self.expr(scrutinee)?;
                let sname = self.enc.fresh("m");
                let mut acc = None;
                for (pat, body) in arms.iter().rev() {
                    let mut arm_env = self.env.clone();
                    let cond = self.enc.pattern_match(pat, &sname, scrutinee.ty, &mut arm_env);
                    let saved = std::mem::replace(&mut self.env, arm_env);
                    let b = self.expr(body)?;
                    self.env = saved;
                    acc = Some(match acc {
                        None => b,
                        Some(_) if cond == "true" => b,
                        Some(rest) => format!("(ite {cond} {b} {rest})"),
                    });
                }
                Ok(format!("(let (({sname} {scr})) {})", acc.unwrap()))
            }
            ExprKind::Let { local, value, body } => {
                let v = self.expr(value)?;
                let vname = self.enc.fresh("l");
                let prev = self.env.insert(*local, vname.clone());
                let b = self.expr(body)?;
                match prev {
                    Some(old) => {
                        self.env.insert(*local, old);
                    }
                    None => {
                        self.env.remove(local);
                    }
                }
                Ok(format!("(let (({vname} {v})) {b})"))
            }
            ExprKind::Struct(tid, fields) => {
                if fields.is_empty() {
                    return Ok(format!("mk_T_{}", tid.0));
                }
                let mut parts = Vec::with_capacity(fields.len());
                for f in fields {
                    parts.push(self.expr(f)?);
                }
                Ok(format!("(mk_T_{} {})", tid.0, parts.join(" ")))
            }
            ExprKind::Ctor(tid, ci, fields) => {
                if fields.is_empty() {
                    return Ok(format!("T_{}_c{ci}", tid.0));
                }
                let mut parts = Vec::with_capacity(fields.len());
                for f in fields {
                    parts.push(self.expr(f)?);
                }
                Ok(format!("(T_{}_c{ci} {})", tid.0, parts.join(" ")))
            }
            ExprKind::Tuple(elems) => {
                if elems.is_empty() {
                    return Ok(format!("mk_Tup_{}", e.ty.0));
                }
                let mut parts = Vec::with_capacity(elems.len());
                for el in elems {
                    parts.push(self.expr(el)?);
                }
                Ok(format!("(mk_Tup_{} {})", e.ty.0, parts.join(" ")))
            }
            ExprKind::Set(elems) => {
                let sort = self.enc.sort(e.ty);
                let mut acc = format!("((as const {sort}) false)");
                for el in elems {
                    let v = self.expr(el)?;
                    acc = format!("(store {acc} {v} true)");
                }
                Ok(acc)
            }
            ExprKind::Seq(elems) => {
                if elems.is_empty() {
                    let sort = self.enc.sort(e.ty);
                    return Ok(format!("(as seq.empty {sort})"));
                }
                let mut units = Vec::with_capacity(elems.len());
                for el in elems {
                    let v = self.expr(el)?;
                    units.push(format!("(seq.unit {v})"));
                }
                if units.len() == 1 {
                    Ok(units.pop().unwrap())
                } else {
                    Ok(format!("(seq.++ {})", units.join(" ")))
                }
            }
            ExprKind::Map(pairs) => {
                let Type::Map(_, vty) = self.enc.p.tys[e.ty.index()] else { unreachable!() };
                let sort = self.enc.sort(e.ty);
                let mut acc = format!("((as const {sort}) OptNone_{})", vty.0);
                for (k, v) in pairs {
                    let sk = self.expr(k)?;
                    let sv = self.expr(v)?;
                    acc = format!("(store {acc} {sk} (OptSome_{} {sv}))", vty.0);
                }
                Ok(acc)
            }
            ExprKind::Update { base, updates } => {
                let mut cur = self.expr(base)?;
                for (path, val_expr) in updates {
                    let val = self.expr(val_expr)?;
                    cur = self.apply_update(cur, base.ty, path, val)?;
                }
                Ok(cur)
            }
            ExprKind::Quant { exists, binders, body } => {
                let mut decls = Vec::with_capacity(binders.len());
                let mut conds = Vec::new();
                let mut saved = Vec::with_capacity(binders.len());
                for (lid, dom) in binders {
                    let bname = self.enc.fresh("q");
                    let bty = self.locals[lid.index()].ty;
                    let bsort = self.enc.sort(bty);
                    let c = self.in_domain(&bname, bty, dom)?;
                    if c != "true" {
                        conds.push(c);
                    }
                    decls.push(format!("({bname} {bsort})"));
                    saved.push((*lid, self.env.insert(*lid, bname)));
                }
                let b = self.expr(body)?;
                for (lid, prev) in saved.into_iter().rev() {
                    match prev {
                        Some(old) => {
                            self.env.insert(lid, old);
                        }
                        None => {
                            self.env.remove(&lid);
                        }
                    }
                }
                let q = if *exists { "exists" } else { "forall" };
                let inner = if conds.is_empty() {
                    b
                } else if *exists {
                    format!("(and {} {b})", smt_and(&conds))
                } else {
                    format!("(=> {} {b})", smt_and(&conds))
                };
                Ok(format!("({q} ({}) {inner})", decls.join(" ")))
            }
            ExprKind::Choose { local, domain, body } => {
                let lty = self.locals[local.index()].ty;
                let cname = self.enc.fresh("choose");
                let csort = self.enc.sort(lty);
                let in_dom = self.in_domain(&cname, lty, domain)?;
                let prev = self.env.insert(*local, cname.clone());
                let pred = self.expr(body)?;
                match prev {
                    Some(old) => {
                        self.env.insert(*local, old);
                    }
                    None => {
                        self.env.remove(local);
                    }
                }
                let witness = self.enc.fresh("w");
                let in_w = self.in_domain(&witness, lty, domain)?;
                let prev = self.env.insert(*local, witness.clone());
                let pred_w = self.expr(body)?;
                match prev {
                    Some(old) => {
                        self.env.insert(*local, old);
                    }
                    None => {
                        self.env.remove(local);
                    }
                }
                let exists_cond =
                    if in_w == "true" { pred_w } else { format!("(and {in_w} {pred_w})") };
                let holds = if in_dom == "true" { pred } else { format!("(and {in_dom} {pred})") };
                self.skolems.push((cname.clone(), csort.clone()));
                // Guard by witness existence so `choose` on an unevaluated short-circuit branch
                // (`||`, `&&`, `==>`, `if`) never makes the branch unsatisfiable.
                let mut conclusion = vec![holds];
                if matches!(self.enc.p.tys[lty.index()], Type::Int | Type::Range { .. }) {
                    let other = self.enc.fresh("o");
                    let in_o = self.in_domain(&other, lty, domain)?;
                    let prev = self.env.insert(*local, other.clone());
                    let pred_o = self.expr(body)?;
                    match prev {
                        Some(old) => {
                            self.env.insert(*local, old);
                        }
                        None => {
                            self.env.remove(local);
                        }
                    }
                    let cond =
                        if in_o == "true" { pred_o } else { format!("(and {in_o} {pred_o})") };
                    conclusion.push(format!(
                        "(forall (({other} {csort})) (=> {cond} (<= {cname} {other})))"
                    ));
                }
                self.axioms.push(format!(
                    "(=> (exists (({witness} {csort})) {exists_cond}) {})",
                    smt_and(&conclusion)
                ));
                Ok(cname)
            }
            ExprKind::SetOf { binders, filter, value } => {
                let Type::Set(et) = self.enc.p.tys[e.ty.index()] else { unreachable!() };
                // Fast quantifier-free store chain when a single binder has a small finite domain
                // and no filter (e.g. `{ d for d: Disk }`).
                if let [(lid, Domain::Type(dty))] = binders.as_slice()
                    && filter.is_none()
                    && let Some(elems) = self.enc.finite_elements(*dty, 32)
                {
                    let sort = self.enc.sort(e.ty);
                    let mut acc = format!("((as const {sort}) false)");
                    for el_smt in elems {
                        let prev = self.env.insert(*lid, el_smt);
                        let val = self.expr(value)?;
                        match prev {
                            Some(old) => {
                                self.env.insert(*lid, old);
                            }
                            None => {
                                self.env.remove(lid);
                            }
                        }
                        acc = format!("(store {acc} {val} true)");
                    }
                    return Ok(acc);
                }
                let esort = self.enc.sort(et);
                let el = self.enc.fresh("el");
                let mut decls = Vec::with_capacity(binders.len());
                let mut conds = Vec::new();
                let mut saved = Vec::with_capacity(binders.len());
                for (lid, dom) in binders {
                    let bname = self.enc.fresh("sb");
                    let bty = self.locals[lid.index()].ty;
                    let bsort = self.enc.sort(bty);
                    let c = self.in_domain(&bname, bty, dom)?;
                    if c != "true" {
                        conds.push(c);
                    }
                    decls.push(format!("({bname} {bsort})"));
                    saved.push((*lid, self.env.insert(*lid, bname)));
                }
                if let Some(f) = filter {
                    conds.push(self.expr(f)?);
                }
                let val = self.expr(value)?;
                conds.push(format!("(= {el} {val})"));
                for (lid, prev) in saved.into_iter().rev() {
                    match prev {
                        Some(old) => {
                            self.env.insert(lid, old);
                        }
                        None => {
                            self.env.remove(&lid);
                        }
                    }
                }
                Ok(format!(
                    "(lambda (({el} {esort})) (exists ({}) {}))",
                    decls.join(" "),
                    smt_and(&conds)
                ))
            }
            ExprKind::MapOf { local, domain, value } => {
                let Type::Map(kt, vt) = self.enc.p.tys[e.ty.index()] else { unreachable!() };
                // Fast quantifier-free store chain when the key domain is a small finite type
                // (e.g. `{ t -> ... for t: Tower }`), avoiding nested array lambdas.
                if let Domain::Type(dty) = domain.as_ref()
                    && let Some(keys) = self.enc.finite_elements(*dty, 32)
                {
                    let sort = self.enc.sort(e.ty);
                    let mut acc = format!("((as const {sort}) OptNone_{})", vt.0);
                    for k_smt in keys {
                        let prev = self.env.insert(*local, k_smt.clone());
                        let val = self.expr(value)?;
                        match prev {
                            Some(old) => {
                                self.env.insert(*local, old);
                            }
                            None => {
                                self.env.remove(local);
                            }
                        }
                        acc = format!("(store {acc} {k_smt} (OptSome_{} {val}))", vt.0);
                    }
                    return Ok(acc);
                }
                let ksort = self.enc.sort(kt);
                let kvar = self.enc.fresh("mk");
                let in_dom = self.in_domain(&kvar, kt, domain)?;
                let prev = self.env.insert(*local, kvar.clone());
                let val = self.expr(value)?;
                match prev {
                    Some(old) => {
                        self.env.insert(*local, old);
                    }
                    None => {
                        self.env.remove(local);
                    }
                }
                if in_dom == "true" {
                    Ok(format!("(lambda (({kvar} {ksort})) (OptSome_{} {val}))", vt.0))
                } else {
                    Ok(format!(
                        "(lambda (({kvar} {ksort})) (ite {in_dom} (OptSome_{0} {val}) OptNone_{0}))",
                        vt.0
                    ))
                }
            }
            ExprKind::Enabled(aid, args) => {
                let mut evaled = Vec::with_capacity(args.len());
                for a in args {
                    evaled.push(self.expr(a)?);
                }
                let branches = self.enc.expand_action(*aid, &evaled, "en")?;
                if branches.is_empty() {
                    return Ok("false".to_owned());
                }
                let mut disj = Vec::with_capacity(branches.len());
                for b in branches {
                    let mut parts = Vec::new();
                    if b.guard != "true" {
                        parts.push(b.guard);
                    }
                    parts.extend(b.axioms);
                    let body = smt_and(&parts);
                    if b.skolems.is_empty() {
                        disj.push(body);
                    } else {
                        let decls = b
                            .skolems
                            .iter()
                            .map(|(n, s)| format!("({n} {s})"))
                            .collect::<Vec<_>>()
                            .join(" ");
                        disj.push(format!("(exists ({decls}) {body})"));
                    }
                }
                Ok(smt_or(&disj))
            }
        }
    }

    fn builtin(
        &mut self,
        b: Builtin,
        args: &[Expr],
        ret_ty: Ty,
        span: Span,
    ) -> Result<String, EncodeError> {
        match b {
            Builtin::Len => {
                let target = &args[0];
                let s = self.expr(target)?;
                match &self.enc.p.tys[target.ty.index()] {
                    Type::Seq(_) => Ok(format!("(seq.len {s})")),
                    Type::Set(et) => {
                        let Some(elems) = self.enc.finite_elements(*et, 64) else {
                            return Err(EncodeError::new(
                                "Set::len on an unbounded or large domain is not supported in SMT",
                                Some(span),
                            ));
                        };
                        if elems.is_empty() {
                            return Ok("0".to_owned());
                        }
                        let terms: Vec<String> = elems
                            .into_iter()
                            .map(|e| format!("(ite (select {s} {e}) 1 0)"))
                            .collect();
                        Ok(format!("(+ 0 {})", terms.join(" ")))
                    }
                    Type::Map(kt, vt) => {
                        let Some(keys) = self.enc.finite_elements(*kt, 64) else {
                            return Err(EncodeError::new(
                                "Map::len on an unbounded or large domain is not supported in SMT",
                                Some(span),
                            ));
                        };
                        if keys.is_empty() {
                            return Ok("0".to_owned());
                        }
                        let terms: Vec<String> = keys
                            .into_iter()
                            .map(|k| {
                                format!("(ite ((_ is OptSome_{}) (select {s} {k})) 1 0)", vt.0)
                            })
                            .collect();
                        Ok(format!("(+ 0 {})", terms.join(" ")))
                    }
                    _ => unreachable!("len on non-collection"),
                }
            }
            Builtin::Keys => {
                let m = self.expr(&args[0])?;
                let Type::Map(kt, vt) = self.enc.p.tys[args[0].ty.index()] else { unreachable!() };
                let ks = self.enc.sort(kt);
                let v = self.enc.fresh("k");
                Ok(format!("(lambda (({v} {ks})) ((_ is OptSome_{}) (select {m} {v})))", vt.0))
            }
            Builtin::HasKey => {
                let m = self.expr(&args[0])?;
                let k = self.expr(&args[1])?;
                let Type::Map(_, vt) = self.enc.p.tys[args[0].ty.index()] else { unreachable!() };
                Ok(format!("((_ is OptSome_{}) (select {m} {k}))", vt.0))
            }
            Builtin::Remove => {
                let m = self.expr(&args[0])?;
                let k = self.expr(&args[1])?;
                let Type::Map(_, vt) = self.enc.p.tys[args[0].ty.index()] else { unreachable!() };
                Ok(format!("(store {m} {k} OptNone_{})", vt.0))
            }
            Builtin::RangeSet => {
                let lo = self.expr(&args[0])?;
                let hi = self.expr(&args[1])?;
                let v = self.enc.fresh("r");
                Ok(format!("(lambda (({v} Int)) (and (<= {lo} {v}) (<= {v} {hi})))"))
            }
            Builtin::UnionAll => {
                let ss = self.expr(&args[0])?;
                let Type::Set(et) = self.enc.p.tys[ret_ty.index()] else { unreachable!() };
                let es = self.enc.sort(et);
                let set_sort = self.enc.sort(ret_ty);
                let x = self.enc.fresh("x");
                let s = self.enc.fresh("s");
                Ok(format!(
                    "(lambda (({x} {es})) (exists (({s} {set_sort})) (and (select {ss} {s}) (select {s} {x}))))"
                ))
            }
            Builtin::Subsets => {
                let sup = self.expr(&args[0])?;
                let Type::Set(et) = self.enc.p.tys[args[0].ty.index()] else { unreachable!() };
                let es = self.enc.sort(et);
                let set_sort = self.enc.sort(args[0].ty);
                let sub = self.enc.fresh("sub");
                let x = self.enc.fresh("x");
                Ok(format!(
                    "(lambda (({sub} {set_sort})) (forall (({x} {es})) (=> (select {sub} {x}) (select {sup} {x}))))"
                ))
            }
            Builtin::Maps => {
                let dom = self.expr(&args[0])?;
                let cod = self.expr(&args[1])?;
                let Type::Set(map_ty) = self.enc.p.tys[ret_ty.index()] else { unreachable!() };
                let Type::Map(kt, vt) = self.enc.p.tys[map_ty.index()] else { unreachable!() };
                let map_sort = self.enc.sort(map_ty);
                let ks = self.enc.sort(kt);
                let m = self.enc.fresh("m");
                let k = self.enc.fresh("k");
                Ok(format!(
                    "(lambda (({m} {map_sort})) (forall (({k} {ks})) \
                     (and (= ((_ is OptSome_{0}) (select {m} {k})) (select {dom} {k})) \
                          (=> ((_ is OptSome_{0}) (select {m} {k})) (select {cod} (opt_val_{0} (select {m} {k})))))))",
                    vt.0
                ))
            }
            Builtin::Push => {
                let seq = self.expr(&args[0])?;
                let el = self.expr(&args[1])?;
                Ok(format!("(seq.++ {seq} (seq.unit {el}))"))
            }
            Builtin::Head => {
                let seq = self.expr(&args[0])?;
                Ok(format!("(seq.nth {seq} 0)"))
            }
            Builtin::Tail => {
                let seq = self.expr(&args[0])?;
                Ok(format!("(seq.extract {seq} 1 (- (seq.len {seq}) 1))"))
            }
            Builtin::Slice => {
                let seq = self.expr(&args[0])?;
                let from = self.expr(&args[1])?;
                let to = self.expr(&args[2])?;
                Ok(format!("(seq.extract {seq} {from} (- {to} {from}))"))
            }
            Builtin::Elements => {
                let seq = self.expr(&args[0])?;
                let Type::Seq(et) = self.enc.p.tys[args[0].ty.index()] else { unreachable!() };
                let es = self.enc.sort(et);
                let x = self.enc.fresh("x");
                let i = self.enc.fresh("i");
                Ok(format!(
                    "(lambda (({x} {es})) (exists (({i} Int)) (and (<= 0 {i}) (< {i} (seq.len {seq})) (= (seq.nth {seq} {i}) {x}))))"
                ))
            }
            Builtin::Min | Builtin::Max => {
                let set = self.expr(&args[0])?;
                let Type::Set(et) = self.enc.p.tys[args[0].ty.index()] else { unreachable!() };
                // Fast quantifier-free chain when the element type is a small finite integer range.
                if let Some(elems) = self.enc.finite_elements(et, 64)
                    && !elems.is_empty()
                {
                    let ordered: Vec<String> =
                        if b == Builtin::Min { elems } else { elems.into_iter().rev().collect() };
                    let mut acc = ordered.last().unwrap().clone();
                    for el in ordered[..ordered.len() - 1].iter().rev() {
                        acc = format!("(ite (select {set} {el}) {el} {acc})");
                    }
                    return Ok(acc);
                }
                let m = self.enc.fresh(if b == Builtin::Min { "min" } else { "max" });
                let w = self.enc.fresh("w");
                let x = self.enc.fresh("x");
                let cmp = if b == Builtin::Min { "<=" } else { ">=" };
                self.skolems.push((m.clone(), "Int".to_owned()));
                // Guard by non-emptiness so `.min()` / `.max()` on an unevaluated short-circuit
                // branch (`s.is_empty() || d < s.min()`) never forces `s` to be non-empty.
                self.axioms.push(format!(
                    "(=> (exists (({w} Int)) (select {set} {w})) \
                     (and (select {set} {m}) \
                          (forall (({x} Int)) (=> (select {set} {x}) ({cmp} {m} {x})))))"
                ));
                Ok(m)
            }
        }
    }

    fn apply_update(
        &mut self,
        cur: String,
        cur_ty: Ty,
        path: &[PathStep],
        val: String,
    ) -> Result<String, EncodeError> {
        let Some((first, rest)) = path.split_first() else {
            return Ok(val);
        };
        match first {
            PathStep::Field(fi) => {
                let Type::Def(tid) = self.enc.p.tys[cur_ty.index()] else { unreachable!() };
                let TypeDefKind::Struct(fields) = &self.enc.p.types[tid.index()].kind else {
                    unreachable!()
                };
                let bname = self.enc.fresh("u");
                let mut rebuilt = Vec::with_capacity(fields.len());
                for (i, f) in fields.iter().enumerate() {
                    let old = format!("(T_{}_f{i} {bname})", tid.0);
                    if i as u32 == *fi {
                        rebuilt.push(self.apply_update(old, f.ty, rest, val.clone())?);
                    } else {
                        rebuilt.push(old);
                    }
                }
                Ok(format!("(let (({bname} {cur})) (mk_T_{} {}))", tid.0, rebuilt.join(" ")))
            }
            PathStep::Component(ci) => {
                let Type::Tuple(elems) = &self.enc.p.tys[cur_ty.index()] else { unreachable!() };
                let bname = self.enc.fresh("u");
                let mut rebuilt = Vec::with_capacity(elems.len());
                for (i, &et) in elems.iter().enumerate() {
                    let old = format!("(tup_{}_{i} {bname})", cur_ty.0);
                    if i as u32 == *ci {
                        rebuilt.push(self.apply_update(old, et, rest, val.clone())?);
                    } else {
                        rebuilt.push(old);
                    }
                }
                Ok(format!("(let (({bname} {cur})) (mk_Tup_{} {}))", cur_ty.0, rebuilt.join(" ")))
            }
            PathStep::Index(key_expr) => {
                let k = self.expr(key_expr)?;
                match &self.enc.p.tys[cur_ty.index()] {
                    Type::Map(_, vt) => {
                        let bname = self.enc.fresh("u");
                        let kname = self.enc.fresh("uk");
                        let old = format!("(opt_val_{} (select {bname} {kname}))", vt.0);
                        let new_v = self.apply_update(old, *vt, rest, val)?;
                        Ok(format!(
                            "(let (({bname} {cur}) ({kname} {k})) \
                             (store {bname} {kname} (OptSome_{} {new_v})))",
                            vt.0
                        ))
                    }
                    Type::Seq(et) => {
                        let bname = self.enc.fresh("u");
                        let iname = self.enc.fresh("ui");
                        let old = format!("(seq.nth {bname} {iname})");
                        let new_v = self.apply_update(old, *et, rest, val)?;
                        Ok(format!(
                            "(let (({bname} {cur}) ({iname} {k})) \
                             (seq.update {bname} {iname} (seq.unit {new_v})))"
                        ))
                    }
                    _ => unreachable!("index update on non-map/seq"),
                }
            }
        }
    }

    fn call_fn(&mut self, fid: FnId, args: Vec<String>) -> Result<String, EncodeError> {
        if self.enc.fn_defined.contains(&fid) {
            return if args.is_empty() {
                Ok(format!("fn_{}", fid.0))
            } else {
                Ok(format!("(fn_{} {})", fid.0, args.join(" ")))
            };
        }
        let f = &self.enc.p.fns[fid.index()];
        if f.recursive {
            return Err(EncodeError::new(
                format!(
                    "recursive function `{}` is not supported by automatic SMT yet; \
                     use `spock check` or export to Lean",
                    f.name
                ),
                Some(f.span),
            ));
        }
        let mut inner_env = FxHashMap::default();
        let mut bindings = Vec::with_capacity(args.len());
        for (i, arg) in args.into_iter().enumerate() {
            let v = self.enc.fresh("arg");
            bindings.push(format!("({v} {arg})"));
            inner_env.insert(LocalId(i as u32), v);
        }
        let mut inner = ExprCtx::new(self.enc, &f.locals, inner_env);
        let body = inner.expr(&f.body)?;
        self.skolems.extend(inner.skolems);
        self.axioms.extend(inner.axioms);
        if bindings.is_empty() {
            Ok(body)
        } else {
            Ok(format!("(let ({}) {body})", bindings.join(" ")))
        }
    }

    fn in_domain(&mut self, var: &str, ty: Ty, dom: &Domain) -> Result<String, EncodeError> {
        match dom {
            Domain::Type(t) => {
                let check_ty = if self.enc.ty_needs_typeok(*t) { *t } else { ty };
                if self.enc.ty_needs_typeok(check_ty) {
                    Ok(format!("(typeok_{} {var})", check_ty.0))
                } else {
                    Ok("true".to_owned())
                }
            }
            Domain::Set(set_expr) => {
                // Fast path: `RangeSet(lo, hi)` becomes `(and (<= lo var) (<= var hi))` directly,
                // avoiding a lambda array allocation.
                if let ExprKind::Builtin(Builtin::RangeSet, args) = &set_expr.kind {
                    let lo = self.expr(&args[0])?;
                    let hi = self.expr(&args[1])?;
                    return Ok(format!("(and (<= {lo} {var}) (<= {var} {hi}))"));
                }
                // Fast path: `Maps(dom, cod)` becomes direct membership over `var`.
                if let ExprKind::Builtin(Builtin::Maps, args) = &set_expr.kind {
                    let dom_s = self.expr(&args[0])?;
                    let cod_s = self.expr(&args[1])?;
                    let Type::Map(kt, vt) = self.enc.p.tys[ty.index()] else { unreachable!() };
                    let ks = self.enc.sort(kt);
                    let k = self.enc.fresh("k");
                    return Ok(format!(
                        "(forall (({k} {ks})) \
                         (and (= ((_ is OptSome_{0}) (select {var} {k})) (select {dom_s} {k})) \
                              (=> ((_ is OptSome_{0}) (select {var} {k})) \
                                  (select {cod_s} (opt_val_{0} (select {var} {k}))))))",
                        vt.0
                    ));
                }
                // Fast path: `Subsets(sup)` becomes subset condition directly.
                if let ExprKind::Builtin(Builtin::Subsets, args) = &set_expr.kind {
                    let sup_s = self.expr(&args[0])?;
                    let Type::Set(et) = self.enc.p.tys[ty.index()] else { unreachable!() };
                    if let Some(elems) = self.enc.finite_elements(et, 16) {
                        let conds: Vec<String> = elems
                            .into_iter()
                            .map(|el| format!("(=> (select {var} {el}) (select {sup_s} {el}))"))
                            .collect();
                        return Ok(smt_and(&conds));
                    }
                    let es = self.enc.sort(et);
                    let x = self.enc.fresh("x");
                    return Ok(format!(
                        "(forall (({x} {es})) (=> (select {var} {x}) (select {sup_s} {x})))"
                    ));
                }
                let set = self.expr(set_expr)?;
                Ok(format!("(select {set} {var})"))
            }
        }
    }
}

pub fn smt_int(n: i64) -> String {
    if n < 0 { format!("(- {})", (n as i128).unsigned_abs()) } else { n.to_string() }
}

pub fn smt_and(parts: &[String]) -> String {
    let real: Vec<&String> = parts.iter().filter(|p| p.as_str() != "true").collect();
    match real.len() {
        0 => "true".to_owned(),
        1 => real[0].clone(),
        _ => {
            let mut out = String::from("(and");
            for p in real {
                out.push(' ');
                out.push_str(p);
            }
            out.push(')');
            out
        }
    }
}

pub fn smt_or(parts: &[String]) -> String {
    let real: Vec<&String> = parts.iter().filter(|p| p.as_str() != "false").collect();
    match real.len() {
        0 => "false".to_owned(),
        1 => real[0].clone(),
        _ => {
            let mut out = String::from("(or");
            for p in real {
                out.push(' ');
                out.push_str(p);
            }
            out.push(')');
            out
        }
    }
}

fn collect_conjuncts<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
    if let ExprKind::Binary(BinOp::And, a, b) = &e.kind {
        collect_conjuncts(a, out);
        collect_conjuncts(b, out);
    } else {
        out.push(e);
    }
}

fn expr_needs_skolem(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Choose { .. }
        | ExprKind::Builtin(Builtin::Min | Builtin::Max, _)
        | ExprKind::Enabled(..) => true,
        ExprKind::Bool(_)
        | ExprKind::Int(_)
        | ExprKind::Atom(..)
        | ExprKind::Const(_)
        | ExprKind::Local(_) => false,
        ExprKind::Field(x, _) | ExprKind::Component(x, _) | ExprKind::Unary(_, x) => {
            expr_needs_skolem(x)
        }
        ExprKind::Index(a, b) | ExprKind::Binary(_, a, b) => {
            expr_needs_skolem(a) || expr_needs_skolem(b)
        }
        ExprKind::Builtin(_, xs)
        | ExprKind::Call(_, xs)
        | ExprKind::Struct(_, xs)
        | ExprKind::Ctor(_, _, xs)
        | ExprKind::Tuple(xs)
        | ExprKind::Set(xs)
        | ExprKind::Seq(xs) => xs.iter().any(expr_needs_skolem),
        ExprKind::Map(ps) => ps.iter().any(|(k, v)| expr_needs_skolem(k) || expr_needs_skolem(v)),
        ExprKind::If { cond, then, otherwise } => {
            expr_needs_skolem(cond) || expr_needs_skolem(then) || expr_needs_skolem(otherwise)
        }
        ExprKind::Match { scrutinee, arms } => {
            expr_needs_skolem(scrutinee) || arms.iter().any(|(_, b)| expr_needs_skolem(b))
        }
        ExprKind::Let { value, body, .. } => expr_needs_skolem(value) || expr_needs_skolem(body),
        ExprKind::Update { base, updates } => {
            expr_needs_skolem(base)
                || updates.iter().any(|(p, v)| {
                    expr_needs_skolem(v)
                        || p.iter().any(|s| match s {
                            PathStep::Index(i) => expr_needs_skolem(i),
                            _ => false,
                        })
                })
        }
        ExprKind::Quant { binders, body, .. } => {
            expr_needs_skolem(body)
                || binders.iter().any(|(_, d)| matches!(d, Domain::Set(s) if expr_needs_skolem(s)))
        }
        ExprKind::SetOf { binders, filter, value } => {
            expr_needs_skolem(value)
                || filter.as_deref().is_some_and(expr_needs_skolem)
                || binders.iter().any(|(_, d)| matches!(d, Domain::Set(s) if expr_needs_skolem(s)))
        }
        ExprKind::MapOf { domain, value, .. } => {
            expr_needs_skolem(value)
                || matches!(domain.as_ref(), Domain::Set(s) if expr_needs_skolem(s))
        }
    }
}

fn collect_callees(e: &Expr, out: &mut Vec<FnId>) {
    match &e.kind {
        ExprKind::Call(fid, xs) => {
            out.push(*fid);
            for x in xs {
                collect_callees(x, out);
            }
        }
        ExprKind::Bool(_)
        | ExprKind::Int(_)
        | ExprKind::Atom(..)
        | ExprKind::Const(_)
        | ExprKind::Local(_) => {}
        ExprKind::Field(x, _) | ExprKind::Component(x, _) | ExprKind::Unary(_, x) => {
            collect_callees(x, out);
        }
        ExprKind::Index(a, b) | ExprKind::Binary(_, a, b) => {
            collect_callees(a, out);
            collect_callees(b, out);
        }
        ExprKind::Builtin(_, xs)
        | ExprKind::Struct(_, xs)
        | ExprKind::Ctor(_, _, xs)
        | ExprKind::Tuple(xs)
        | ExprKind::Set(xs)
        | ExprKind::Seq(xs)
        | ExprKind::Enabled(_, xs) => {
            for x in xs {
                collect_callees(x, out);
            }
        }
        ExprKind::Map(ps) => {
            for (k, v) in ps {
                collect_callees(k, out);
                collect_callees(v, out);
            }
        }
        ExprKind::If { cond, then, otherwise } => {
            collect_callees(cond, out);
            collect_callees(then, out);
            collect_callees(otherwise, out);
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_callees(scrutinee, out);
            for (_, b) in arms {
                collect_callees(b, out);
            }
        }
        ExprKind::Let { value, body, .. } => {
            collect_callees(value, out);
            collect_callees(body, out);
        }
        ExprKind::Update { base, updates } => {
            collect_callees(base, out);
            for (p, v) in updates {
                for step in p {
                    if let PathStep::Index(i) = step {
                        collect_callees(i, out);
                    }
                }
                collect_callees(v, out);
            }
        }
        ExprKind::Quant { binders, body, .. } => {
            for (_, d) in binders {
                if let Domain::Set(s) = d {
                    collect_callees(s, out);
                }
            }
            collect_callees(body, out);
        }
        ExprKind::Choose { domain, body, .. } => {
            if let Domain::Set(s) = domain.as_ref() {
                collect_callees(s, out);
            }
            collect_callees(body, out);
        }
        ExprKind::SetOf { binders, filter, value } => {
            for (_, d) in binders {
                if let Domain::Set(s) = d {
                    collect_callees(s, out);
                }
            }
            if let Some(f) = filter {
                collect_callees(f, out);
            }
            collect_callees(value, out);
        }
        ExprKind::MapOf { domain, value, .. } => {
            if let Domain::Set(s) = domain.as_ref() {
                collect_callees(s, out);
            }
            collect_callees(value, out);
        }
    }
}
