//! Decodes SMT-LIB2 model values returned by `(get-value ...)` into `spock_ir::Value`.

use rustc_hash::FxHashMap;
use spock_ir::{ActionId, Program, Ty, Type, TypeDefKind, TypeId, Value};

use crate::{encode::Encoded, sexp::Sexp, solver::Session};

/// A decoded state with its fields in declaration order (and optional step action + args).
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct DecodedState {
    pub action: Option<ActionId>,
    pub args: Vec<Value>,
    pub fields: Vec<Value>,
}

/// Decodes a `State` SMT expression from a `Sat` solver `session`.
pub fn decode_state(
    enc: &Encoded<'_>,
    session: &mut Session,
    state_expr: &str,
    action: Option<ActionId>,
    args: &[(String, Ty, String)],
) -> Result<DecodedState, String> {
    let TypeDefKind::Struct(fields) = &enc.program.types[enc.program.state.index()].kind else {
        return Err("state type is not a struct".to_owned());
    };
    let mut queries = Vec::with_capacity(fields.len() + args.len());
    for fi in 0..fields.len() {
        queries.push(format!("(T_{}_f{fi} {state_expr})", enc.program.state.0));
    }
    for (_, _, expr) in args {
        queries.push(expr.clone());
    }
    let sexps = session.get_values(&queries)?;
    let mut dec = Decoder { enc, session, abstract_atoms: FxHashMap::default() };
    let mut decoded_fields = Vec::with_capacity(fields.len());
    for ((field, sexp), q) in fields.iter().zip(sexps.iter()).zip(queries.iter()) {
        let sexp = expand_lets(sexp, &FxHashMap::default());
        decoded_fields.push(dec.value(&sexp, field.ty, Some(q))?);
    }
    let mut decoded_args = Vec::with_capacity(args.len());
    for (((_, ty, _), sexp), q) in
        args.iter().zip(sexps[fields.len()..].iter()).zip(queries[fields.len()..].iter())
    {
        let sexp = expand_lets(sexp, &FxHashMap::default());
        decoded_args.push(dec.value(&sexp, *ty, Some(q))?);
    }
    Ok(DecodedState { action, args: decoded_args, fields: decoded_fields })
}

/// Decodes an integer SMT expression from a `Sat` solver `session`.
pub fn decode_int(session: &mut Session, expr: &str) -> Result<i64, String> {
    let vals = session.get_values(&[expr.to_owned()])?;
    parse_int(&vals[0])
}

struct Decoder<'a, 'p> {
    enc: &'a Encoded<'p>,
    session: &'a mut Session,
    abstract_atoms: FxHashMap<(TypeId, String), u32>,
}

impl<'a, 'p> Decoder<'a, 'p> {
    fn program(&self) -> &'p Program {
        self.enc.program
    }

    fn value(&mut self, sexp: &Sexp, ty: Ty, smt_path: Option<&str>) -> Result<Value, String> {
        match &self.program().tys[ty.index()] {
            Type::Bool => match sexp.as_atom() {
                Some("true") => Ok(Value::Bool(true)),
                Some("false") => Ok(Value::Bool(false)),
                _ => Err(format!("expected Bool from solver, got {sexp:?}")),
            },
            Type::Int | Type::Range { .. } => Ok(Value::Int(parse_int(sexp)?)),
            Type::Def(id) => self.decode_def(sexp, *id, smt_path),
            Type::Tuple(elems) => {
                let elems = elems.clone();
                if elems.is_empty() {
                    return Ok(Value::Tuple(Vec::new()));
                }
                let list = sexp
                    .as_list()
                    .ok_or_else(|| format!("expected Tuple constructor, got {sexp:?}"))?;
                let ct = self.enc.canonical_tys[ty.index()].0;
                let mut out = Vec::with_capacity(elems.len());
                for (i, (sub, &et)) in list.iter().skip(1).zip(elems.iter()).enumerate() {
                    let sub_path = smt_path.map(|p| format!("(tup_{ct}_{i} {p})"));
                    out.push(self.value(sub, et, sub_path.as_deref())?);
                }
                Ok(Value::Tuple(out))
            }
            Type::Seq(elem) => {
                let elem = *elem;
                let mut items = Vec::new();
                self.decode_seq(sexp, elem, &mut items)?;
                Ok(Value::Seq(items))
            }
            Type::Set(elem) => {
                let elem = *elem;
                self.decode_set(sexp, elem, smt_path)
            }
            Type::Map(k, v) => {
                let (k, v) = (*k, *v);
                self.decode_map(sexp, k, v, smt_path)
            }
        }
    }

    fn decode_def(
        &mut self,
        sexp: &Sexp,
        id: TypeId,
        smt_path: Option<&str>,
    ) -> Result<Value, String> {
        match &self.program().types[id.index()].kind {
            TypeDefKind::Atoms(names) => {
                let atom = sexp
                    .as_atom()
                    .ok_or_else(|| format!("expected atom for T_{}, got {sexp:?}", id.0))?;
                let prefix = format!("T_{}_a", id.0);
                if let Some(rest) = atom.strip_prefix(&prefix)
                    && let Ok(idx) = rest.parse::<u32>()
                    && (idx as usize) < names.len()
                {
                    return Ok(Value::Atom(id, idx));
                }
                let next = self.abstract_atoms.keys().filter(|(t, _)| *t == id).count() as u32;
                let idx = *self.abstract_atoms.entry((id, atom.to_owned())).or_insert(next);
                Ok(Value::Atom(id, idx))
            }
            TypeDefKind::Abstract => {
                let atom = sexp.as_atom().ok_or_else(|| {
                    format!("expected abstract atom for T_{}, got {sexp:?}", id.0)
                })?;
                let next = self.abstract_atoms.keys().filter(|(t, _)| *t == id).count() as u32;
                let idx = *self.abstract_atoms.entry((id, atom.to_owned())).or_insert(next);
                Ok(Value::Atom(id, idx))
            }
            TypeDefKind::Struct(fields) => {
                let field_tys: Vec<Ty> = fields.iter().map(|f| f.ty).collect();
                if field_tys.is_empty() {
                    return Ok(Value::Struct(id, Vec::new()));
                }
                let list = sexp
                    .as_list()
                    .ok_or_else(|| format!("expected struct constructor, got {sexp:?}"))?;
                let mut out = Vec::with_capacity(field_tys.len());
                for (fi, (sub, fty)) in list.iter().skip(1).zip(field_tys).enumerate() {
                    let sub_path = smt_path.map(|p| format!("(T_{}_f{fi} {p})", id.0));
                    out.push(self.value(sub, fty, sub_path.as_deref())?);
                }
                Ok(Value::Struct(id, out))
            }
            TypeDefKind::Variant(ctors) => {
                let (head, args): (&str, &[Sexp]) = match sexp {
                    Sexp::Atom(s) => (s.as_str(), &[]),
                    Sexp::List(items) => {
                        let h = items
                            .first()
                            .and_then(Sexp::as_atom)
                            .ok_or_else(|| format!("expected variant ctor, got {sexp:?}"))?;
                        (h, &items[1..])
                    }
                };
                let prefix = format!("T_{}_c", id.0);
                let ci: u32 = head
                    .strip_prefix(&prefix)
                    .and_then(|s| s.parse().ok())
                    .ok_or_else(|| format!("unexpected variant ctor `{head}` for T_{}", id.0))?;
                let field_tys: Vec<Ty> = ctors[ci as usize].fields.iter().map(|f| f.ty).collect();
                let mut out = Vec::with_capacity(field_tys.len());
                for (fi, (sub, fty)) in args.iter().zip(field_tys).enumerate() {
                    let sub_path = smt_path.map(|p| format!("(T_{}_c{ci}_{fi} {p})", id.0));
                    out.push(self.value(sub, fty, sub_path.as_deref())?);
                }
                Ok(Value::Ctor(id, ci, out))
            }
        }
    }

    fn decode_seq(&mut self, sexp: &Sexp, elem: Ty, out: &mut Vec<Value>) -> Result<(), String> {
        if let Some(items) = sexp.as_list() {
            match items.first().and_then(Sexp::as_atom) {
                Some("as") => {
                    // `(as seq.empty (Seq ...))`
                    return Ok(());
                }
                Some("seq.unit") if items.len() == 2 => {
                    out.push(self.value(&items[1], elem, None)?);
                    return Ok(());
                }
                Some("seq.++") => {
                    for sub in &items[1..] {
                        self.decode_seq(sub, elem, out)?;
                    }
                    return Ok(());
                }
                _ => {}
            }
        }
        if sexp.as_atom() == Some("seq.empty") {
            return Ok(());
        }
        Err(format!("unexpected Seq value from solver: {sexp:?}"))
    }

    fn decode_set(
        &mut self,
        sexp: &Sexp,
        elem: Ty,
        smt_path: Option<&str>,
    ) -> Result<Value, String> {
        let mut entries = Vec::new();
        let mut default_in = false;
        let parsed = self.collect_array_stores(sexp, &mut entries, &mut default_in, true)?;
        if parsed && !default_in {
            let mut present: Vec<(Value, bool)> = Vec::new();
            for (k_sexp, v_sexp) in entries {
                let kv = self.value(&k_sexp, elem, None)?;
                let is_in = v_sexp.as_atom() == Some("true");
                if let Some(slot) = present.iter_mut().find(|(x, _)| *x == kv) {
                    slot.1 = is_in;
                } else {
                    present.push((kv, is_in));
                }
            }
            let mut items: Vec<Value> =
                present.into_iter().filter(|(_, b)| *b).map(|(v, _)| v).collect();
            items.sort_by(cmp_value);
            return Ok(Value::Set(items));
        }
        // Probe candidate elements using `smt_path` (always in scope in the solver, unlike Z3's
        // internal `(_ as-array k!N)` symbols) when the array is a lambda, complement, or `as-array`.
        if let Some(dom) = self.probe_domain_values(elem, sexp) {
            let arr_owned;
            let arr = match smt_path {
                Some(p) => p,
                None => {
                    arr_owned = format_sexp(sexp);
                    &arr_owned
                }
            };
            let queries: Vec<String> =
                dom.iter().map(|(smt_e, _)| format!("(select {arr} {smt_e})")).collect();
            if let Ok(res) = self.session.get_values(&queries) {
                let mut items: Vec<Value> = dom
                    .into_iter()
                    .zip(res)
                    .filter(|(_, r)| r.as_atom() == Some("true"))
                    .map(|((_, v), _)| v)
                    .collect();
                items.sort_by(cmp_value);
                items.dedup();
                return Ok(Value::Set(items));
            }
        }
        Ok(Value::Set(Vec::new()))
    }

    fn decode_map(
        &mut self,
        sexp: &Sexp,
        kty: Ty,
        vty: Ty,
        smt_path: Option<&str>,
    ) -> Result<Value, String> {
        let mut entries = Vec::new();
        let mut default_some = false;
        let parsed = self.collect_array_stores(sexp, &mut entries, &mut default_some, false)?;
        let cv = self.enc.canonical_tys[vty.index()].0;
        // For finite key domains (or lambda/`as-array` maps over `Int`), probing via `smt_path`
        // gives the exact map and preserves live SMT paths into nested values (like `Map<Tower, Set<Disk>>`).
        if (!parsed || default_some || smt_path.is_some())
            && let Some(dom) = self.probe_domain_values(kty, sexp)
        {
            let arr_owned;
            let arr = match smt_path {
                Some(p) => p,
                None => {
                    arr_owned = format_sexp(sexp);
                    &arr_owned
                }
            };
            let queries: Vec<String> =
                dom.iter().map(|(smt_k, _)| format!("(select {arr} {smt_k})")).collect();
            if let Ok(res) = self.session.get_values(&queries) {
                let mut pairs = Vec::new();
                for ((smt_k, kv), opt_sexp) in dom.into_iter().zip(res) {
                    let opt_sexp = expand_lets(&opt_sexp, &FxHashMap::default());
                    let val_path = format!("(opt_val_{cv} (select {arr} {smt_k}))");
                    if let Some(val) = self.decode_opt(&opt_sexp, vty, Some(&val_path))? {
                        pairs.push((kv, val));
                    }
                }
                pairs.sort_by(|(a, _), (b, _)| cmp_value(a, b));
                return Ok(Value::Map(pairs));
            }
        }
        let mut pairs: Vec<(Value, Option<Value>)> = Vec::new();
        for (k_sexp, opt_sexp) in entries {
            let kv = self.value(&k_sexp, kty, None)?;
            let val_path =
                smt_path.map(|p| format!("(opt_val_{cv} (select {p} {}))", format_sexp(&k_sexp)));
            let vv = self.decode_opt(&opt_sexp, vty, val_path.as_deref())?;
            if let Some(slot) = pairs.iter_mut().find(|(k, _)| *k == kv) {
                slot.1 = vv;
            } else {
                pairs.push((kv, vv));
            }
        }
        let mut out: Vec<(Value, Value)> =
            pairs.into_iter().filter_map(|(k, v)| v.map(|v| (k, v))).collect();
        out.sort_by(|(a, _), (b, _)| cmp_value(a, b));
        Ok(Value::Map(out))
    }

    fn decode_opt(
        &mut self,
        sexp: &Sexp,
        vty: Ty,
        val_path: Option<&str>,
    ) -> Result<Option<Value>, String> {
        let cv = self.enc.canonical_tys[vty.index()].0;
        let none_name = format!("OptNone_{cv}");
        let some_name = format!("OptSome_{cv}");
        if sexp.as_atom() == Some(none_name.as_str()) {
            return Ok(None);
        }
        if let Some(items) = sexp.as_list()
            && items.len() == 2
            && items[0].as_atom() == Some(some_name.as_str())
        {
            return Ok(Some(self.value(&items[1], vty, val_path)?));
        }
        Err(format!("unexpected Option value for Opt_{cv}: {sexp:?}"))
    }

    /// Unwinds nested `(store (store ((as const ...) default) k1 v1) k2 v2)` in chronological
    /// order (earliest store first). Returns `false` if the array is a `lambda` or unknown form.
    fn collect_array_stores(
        &self,
        sexp: &Sexp,
        out: &mut Vec<(Sexp, Sexp)>,
        default_truthy: &mut bool,
        is_set: bool,
    ) -> Result<bool, String> {
        let Some(items) = sexp.as_list() else {
            return Ok(false);
        };
        if items.len() == 4 && items[0].as_atom() == Some("store") {
            let ok = self.collect_array_stores(&items[1], out, default_truthy, is_set)?;
            out.push((items[2].clone(), items[3].clone()));
            return Ok(ok);
        }
        if items.len() == 2
            && let Some(head) = items[0].as_list()
            && head.len() == 3
            && head[0].as_atom() == Some("as")
            && head[1].as_atom() == Some("const")
        {
            *default_truthy = if is_set {
                items[1].as_atom() == Some("true")
            } else {
                items[1].as_list().is_some()
            };
            return Ok(true);
        }
        Ok(false)
    }

    /// Like [`finite_domain_values`], plus a probe set for unbounded `Int` combining `-8..=32`
    /// with integer literals appearing in the program and in the solver's model S-expression
    /// (plus neighbors `n - 1, n, n + 1`), so large values like `150..=152` decode cleanly.
    fn probe_domain_values(&mut self, ty: Ty, hint_sexp: &Sexp) -> Option<Vec<(String, Value)>> {
        if let Some(dom) = self.finite_domain_values(ty) {
            return Some(dom);
        }
        if matches!(self.program().tys[ty.index()], Type::Int) {
            let mut pts = std::collections::BTreeSet::new();
            for n in -8..=32_i64 {
                pts.insert(n);
            }
            let mut add_near = |n: i64| {
                pts.insert(n.saturating_sub(1));
                pts.insert(n);
                pts.insert(n.saturating_add(1));
            };
            for &n in self.enc.const_ints.values() {
                add_near(n);
            }
            let mut prog_ints = Vec::new();
            collect_program_ints(self.program(), &mut prog_ints);
            for n in prog_ints {
                add_near(n);
            }
            let mut sexp_ints = Vec::new();
            collect_sexp_ints(hint_sexp, &mut sexp_ints);
            for n in sexp_ints {
                add_near(n);
            }
            let sorted_hints: Vec<i64> = pts.iter().copied().collect();
            for win in sorted_hints.windows(2) {
                if win[1] > win[0] && win[1].saturating_sub(win[0]) <= 8 {
                    for k in win[0]..=win[1] {
                        pts.insert(k);
                    }
                }
            }
            return Some(
                pts.into_iter().map(|n| (crate::encode::smt_int(n), Value::Int(n))).collect(),
            );
        }
        None
    }

    fn finite_domain_values(&mut self, ty: Ty) -> Option<Vec<(String, Value)>> {
        self.finite_domain_values_lim(ty, 64)
    }

    fn finite_domain_values_lim(&mut self, ty: Ty, limit: usize) -> Option<Vec<(String, Value)>> {
        match &self.program().tys[ty.index()] {
            Type::Bool => Some(vec![
                ("false".to_owned(), Value::Bool(false)),
                ("true".to_owned(), Value::Bool(true)),
            ]),
            Type::Range { lo, hi } => {
                let (&lo, &hi) = (self.enc.const_ints.get(lo)?, self.enc.const_ints.get(hi)?);
                if lo > hi || (hi - lo) as usize >= limit {
                    return None;
                }
                Some((lo..=hi).map(|n| (crate::encode::smt_int(n), Value::Int(n))).collect())
            }
            Type::Def(id) => self.finite_def_values(*id, limit),
            Type::Tuple(elems) => {
                let elems = elems.clone();
                let ct = self.enc.canonical_tys[ty.index()].0;
                let rows = self.cartesian_values(&elems, limit)?;
                Some(
                    rows.into_iter()
                        .map(|(s, v)| {
                            let smt = if s.is_empty() {
                                format!("mk_Tup_{ct}")
                            } else {
                                format!("(mk_Tup_{ct} {})", s.join(" "))
                            };
                            (smt, Value::Tuple(v))
                        })
                        .collect(),
                )
            }
            Type::Int | Type::Set(_) | Type::Map(_, _) | Type::Seq(_) => None,
        }
    }

    fn finite_def_values(&mut self, id: TypeId, limit: usize) -> Option<Vec<(String, Value)>> {
        match &self.program().types[id.index()].kind {
            TypeDefKind::Atoms(names) if names.len() <= limit => Some(
                (0..names.len())
                    .map(|a| (format!("T_{}_a{a}", id.0), Value::Atom(id, a as u32)))
                    .collect(),
            ),
            TypeDefKind::Atoms(_) | TypeDefKind::Abstract => None,
            TypeDefKind::Struct(fields) => {
                let ftys: Vec<Ty> = fields.iter().map(|f| f.ty).collect();
                let rows = self.cartesian_values(&ftys, limit)?;
                Some(
                    rows.into_iter()
                        .map(|(s, v)| {
                            let smt = if s.is_empty() {
                                format!("mk_T_{}", id.0)
                            } else {
                                format!("(mk_T_{} {})", id.0, s.join(" "))
                            };
                            (smt, Value::Struct(id, v))
                        })
                        .collect(),
                )
            }
            TypeDefKind::Variant(ctors) => {
                let ctor_tys: Vec<Vec<Ty>> =
                    ctors.iter().map(|c| c.fields.iter().map(|f| f.ty).collect()).collect();
                let mut out = Vec::new();
                for (ci, ftys) in ctor_tys.into_iter().enumerate() {
                    for (s, v) in self.cartesian_values(&ftys, limit)? {
                        if out.len() >= limit {
                            return None;
                        }
                        let smt = if s.is_empty() {
                            format!("T_{}_c{ci}", id.0)
                        } else {
                            format!("(T_{}_c{ci} {})", id.0, s.join(" "))
                        };
                        out.push((smt, Value::Ctor(id, ci as u32, v)));
                    }
                }
                Some(out)
            }
        }
    }

    fn cartesian_values(
        &mut self,
        tys: &[Ty],
        limit: usize,
    ) -> Option<Vec<(Vec<String>, Vec<Value>)>> {
        let mut acc: Vec<(Vec<String>, Vec<Value>)> = vec![(Vec::new(), Vec::new())];
        for &ty in tys {
            let elems = self.finite_domain_values_lim(ty, limit)?;
            if acc.len().saturating_mul(elems.len()) > limit {
                return None;
            }
            acc = extend_cartesian(&acc, &elems);
        }
        Some(acc)
    }
}

fn collect_sexp_ints(sexp: &Sexp, out: &mut Vec<i64>) {
    if let Ok(n) = parse_int(sexp) {
        out.push(n);
        return;
    }
    if let Some(items) = sexp.as_list() {
        for item in items {
            collect_sexp_ints(item, out);
        }
    }
}

fn collect_program_ints(p: &Program, out: &mut Vec<i64>) {
    for f in &p.fns {
        collect_expr_ints(&f.body, out);
    }
    for a in &p.actions {
        collect_step_ints(&a.body, out);
    }
}

fn collect_expr_ints(e: &spock_ir::Expr, out: &mut Vec<i64>) {
    use spock_ir::{Domain, ExprKind, PathStep};
    match &e.kind {
        ExprKind::Int(n) => out.push(*n),
        ExprKind::Bool(_) | ExprKind::Atom(..) | ExprKind::Const(_) | ExprKind::Local(_) => {}
        ExprKind::Field(x, _) | ExprKind::Component(x, _) | ExprKind::Unary(_, x) => {
            collect_expr_ints(x, out);
        }
        ExprKind::Index(a, b) | ExprKind::Binary(_, a, b) => {
            collect_expr_ints(a, out);
            collect_expr_ints(b, out);
        }
        ExprKind::Builtin(_, xs)
        | ExprKind::Call(_, xs)
        | ExprKind::Enabled(_, xs)
        | ExprKind::Struct(_, xs)
        | ExprKind::Ctor(_, _, xs)
        | ExprKind::Tuple(xs)
        | ExprKind::Set(xs)
        | ExprKind::Seq(xs) => {
            for x in xs {
                collect_expr_ints(x, out);
            }
        }
        ExprKind::Map(ps) => {
            for (k, v) in ps {
                collect_expr_ints(k, out);
                collect_expr_ints(v, out);
            }
        }
        ExprKind::If { cond, then, otherwise } => {
            collect_expr_ints(cond, out);
            collect_expr_ints(then, out);
            collect_expr_ints(otherwise, out);
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_expr_ints(scrutinee, out);
            for (_, b) in arms {
                collect_expr_ints(b, out);
            }
        }
        ExprKind::Let { value, body, .. } => {
            collect_expr_ints(value, out);
            collect_expr_ints(body, out);
        }
        ExprKind::Update { base, updates } => {
            collect_expr_ints(base, out);
            for (path, v) in updates {
                for step in path {
                    if let PathStep::Index(idx) = step {
                        collect_expr_ints(idx, out);
                    }
                }
                collect_expr_ints(v, out);
            }
        }
        ExprKind::Quant { binders, body, .. } => {
            for (_, d) in binders {
                if let Domain::Set(s) = d {
                    collect_expr_ints(s, out);
                }
            }
            collect_expr_ints(body, out);
        }
        ExprKind::Choose { domain, body, .. } | ExprKind::MapOf { domain, value: body, .. } => {
            if let Domain::Set(s) = domain.as_ref() {
                collect_expr_ints(s, out);
            }
            collect_expr_ints(body, out);
        }
        ExprKind::SetOf { binders, filter, value } => {
            for (_, d) in binders {
                if let Domain::Set(s) = d {
                    collect_expr_ints(s, out);
                }
            }
            if let Some(f) = filter {
                collect_expr_ints(f, out);
            }
            collect_expr_ints(value, out);
        }
    }
}

fn collect_step_ints(s: &spock_ir::Step, out: &mut Vec<i64>) {
    use spock_ir::{Domain, Step};
    match s {
        Step::Stop => {}
        Step::Yield(e) => collect_expr_ints(e, out),
        Step::Let { value, then, .. } => {
            collect_expr_ints(value, out);
            collect_step_ints(then, out);
        }
        Step::OneOf { domain, then, .. } => {
            if let Domain::Set(e) = domain {
                collect_expr_ints(e, out);
            }
            collect_step_ints(then, out);
        }
        Step::Any(xs) => {
            for x in xs {
                collect_step_ints(x, out);
            }
        }
        Step::If { cond, then, otherwise } => {
            collect_expr_ints(cond, out);
            collect_step_ints(then, out);
            collect_step_ints(otherwise, out);
        }
        Step::Match { scrutinee, arms } => {
            collect_expr_ints(scrutinee, out);
            for (_, b) in arms {
                collect_step_ints(b, out);
            }
        }
        Step::Bind { args, then, .. } => {
            for a in args {
                collect_expr_ints(a, out);
            }
            collect_step_ints(then, out);
        }
    }
}

fn extend_cartesian(
    prefixes: &[(Vec<String>, Vec<Value>)],
    elems: &[(String, Value)],
) -> Vec<(Vec<String>, Vec<Value>)> {
    let mut next = Vec::with_capacity(prefixes.len() * elems.len());
    for (ps, pv) in prefixes {
        for (es, ev) in elems {
            let mut ns = ps.clone();
            ns.push(es.clone());
            let mut nv = pv.clone();
            nv.push(ev.clone());
            next.push((ns, nv));
        }
    }
    next
}

fn cmp_value(a: &Value, b: &Value) -> std::cmp::Ordering {
    use std::cmp::Ordering;
    let rank = |v: &Value| -> u8 {
        match v {
            Value::Bool(_) => 0,
            Value::Int(_) => 1,
            Value::Atom(_, _) => 2,
            Value::Struct(_, _) => 3,
            Value::Ctor(_, _, _) => 4,
            Value::Tuple(_) => 5,
            Value::Set(_) => 6,
            Value::Seq(_) => 7,
            Value::Map(_) => 8,
        }
    };
    match (a, b) {
        (Value::Bool(x), Value::Bool(y)) => x.cmp(y),
        (Value::Int(x), Value::Int(y)) => x.cmp(y),
        (Value::Atom(t1, i1), Value::Atom(t2, i2)) => (t1, i1).cmp(&(t2, i2)),
        (Value::Struct(t1, f1), Value::Struct(t2, f2)) => {
            t1.cmp(t2).then_with(|| cmp_slice(f1, f2))
        }
        (Value::Ctor(t1, c1, f1), Value::Ctor(t2, c2, f2)) => {
            (t1, c1).cmp(&(t2, c2)).then_with(|| cmp_slice(f1, f2))
        }
        (Value::Tuple(x), Value::Tuple(y))
        | (Value::Set(x), Value::Set(y))
        | (Value::Seq(x), Value::Seq(y)) => cmp_slice(x, y),
        (Value::Map(x), Value::Map(y)) => {
            for ((k1, v1), (k2, v2)) in x.iter().zip(y.iter()) {
                let ord = cmp_value(k1, k2).then_with(|| cmp_value(v1, v2));
                if ord != Ordering::Equal {
                    return ord;
                }
            }
            x.len().cmp(&y.len())
        }
        _ => rank(a).cmp(&rank(b)),
    }
}

fn cmp_slice(a: &[Value], b: &[Value]) -> std::cmp::Ordering {
    for (x, y) in a.iter().zip(b.iter()) {
        let ord = cmp_value(x, y);
        if ord != std::cmp::Ordering::Equal {
            return ord;
        }
    }
    a.len().cmp(&b.len())
}

fn parse_int(sexp: &Sexp) -> Result<i64, String> {
    match sexp {
        Sexp::Atom(s) => s.parse::<i64>().map_err(|_| format!("expected Int, got `{s}`")),
        Sexp::List(items) if items.len() == 2 && items[0].as_atom() == Some("-") => {
            let pos = items[1]
                .as_atom()
                .and_then(|s| s.parse::<i128>().ok())
                .ok_or_else(|| format!("expected negative Int, got {sexp:?}"))?;
            i64::try_from(-pos).map_err(|_| format!("integer out of i64 range: -{pos}"))
        }
        _ => Err(format!("expected Int, got {sexp:?}")),
    }
}

fn expand_lets(sexp: &Sexp, env: &FxHashMap<String, Sexp>) -> Sexp {
    match sexp {
        Sexp::Atom(s) => env.get(s).cloned().unwrap_or_else(|| sexp.clone()),
        Sexp::List(items) => {
            if items.len() == 3
                && items[0].as_atom() == Some("let")
                && let Some(bindings) = items[1].as_list()
            {
                let mut next_env = env.clone();
                for b in bindings {
                    if let Some([Sexp::Atom(name), val]) = b.as_list() {
                        let expanded = expand_lets(val, env);
                        next_env.insert(name.clone(), expanded);
                    }
                }
                return expand_lets(&items[2], &next_env);
            }
            Sexp::List(items.iter().map(|x| expand_lets(x, env)).collect())
        }
    }
}

fn format_sexp(sexp: &Sexp) -> String {
    match sexp {
        Sexp::Atom(s) => {
            if s.contains('!') || s.contains(' ') {
                format!("|{s}|")
            } else {
                s.clone()
            }
        }
        Sexp::List(items) => {
            let inner: Vec<String> = items.iter().map(format_sexp).collect();
            format!("({})", inner.join(" "))
        }
    }
}
