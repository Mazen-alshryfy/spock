//! Modules to a [`Program`]: `EXTENDS` and `INSTANCE` resolved from the spec's directory, every
//! name resolved, every expression lowered to the IR.
//!
//! Loading has two phases. Declaring walks the modules and fills one name table per module
//! context: the spec and the modules it extends share one, and each instance has its own, where
//! the instantiated module's constants and variables stand for their substitutions. Lowering
//! then turns definitions into IR on demand, starting from what the model checks, so a
//! definition may use a name declared after it (as TLC's `<-` overrides need) and definitions
//! nothing checks are never lowered.

use std::{
    collections::{HashMap, HashSet},
    path::{Path, PathBuf},
    rc::Rc,
};

use spock_syntax::{
    Span,
    ast::{self, DefinitionKind, ExprKind, Step, Unit},
    parse_module, parse_spock,
};

use crate::{
    error::LoadError,
    ir::*,
    level,
    value::{Str, Value, intern},
};

type Result<T> = std::result::Result<T, LoadError>;

/// A parsed module and the file it came from.
#[derive(Debug)]
pub struct LoadedModule {
    pub module: ast::Module,
    pub file: PathBuf,
}

/// What a name in a module context stands for.
#[derive(Debug, Clone)]
pub enum Entity {
    Var(usize),
    /// A constant of the spec, bound by the config.
    Const {
        name: Str,
        arity: usize,
    },
    /// A constant or variable of an instantiated module: its substitution.
    Subst {
        instance: usize,
        name: Str,
        arity: usize,
    },
    Op {
        slot: OpId,
        arity: usize,
    },
    Builtin(Builtin),
    Instance(usize),
    /// A value fixed by the config.
    Value(Value),
}

/// A module context's names.
#[derive(Debug, Default)]
pub struct Table {
    pub names: HashMap<String, Entity>,
    /// Instance parameters in scope: the leading parameters of every operator declared here.
    pub params: Vec<(String, Param)>,
    /// The modules declared into this table, so a module extended twice is declared once.
    pub modules: HashSet<String>,
}

#[derive(Debug)]
struct InstanceCtx {
    /// Where the substitutions are lowered.
    outer: usize,
    table: usize,
    substitutions: HashMap<String, ast::Expr>,
    /// The instance's own parameters, `x` in `I(x) == INSTANCE M`.
    own_params: Vec<(String, Param)>,
    file: PathBuf,
}

/// A definition, and what lowering it needs.
#[derive(Debug)]
pub struct Slot {
    pub name: Str,
    pub table: usize,
    pub def: Rc<ast::Definition>,
    pub file: PathBuf,
}

/// How the config binds a constant or overrides a definition.
#[derive(Debug, Clone)]
pub enum Binding {
    Value(Value),
    /// `N <- Def`.
    Substitution(String),
}

/// Named assumptions and unnamed ones, to check before exploring.
#[derive(Debug)]
pub struct Assumption {
    pub name: Option<String>,
    pub table: usize,
    pub body: ast::Expr,
    pub file: PathBuf,
}

#[derive(Default)]
struct Locals {
    stack: Vec<(String, Local)>,
}

/// What a name in scope inside a definition stands for.
#[derive(Clone, Copy)]
enum Local {
    /// A parameter, bound variable or `LET` definition, and its arity.
    Name(LocalId, usize),
    /// `LET I == INSTANCE M`: the instance, made where the `LET` is.
    Instance(usize),
}

impl Locals {
    fn find(&self, name: &str) -> Option<Local> {
        self.stack.iter().rev().find(|(n, _)| n == name).map(|(_, local)| *local)
    }

    fn push(&mut self, name: &str, id: LocalId, arity: usize) {
        self.stack.push((name.to_string(), Local::Name(id, arity)));
    }

    fn push_instance(&mut self, name: &str, instance: usize) {
        self.stack.push((name.to_string(), Local::Instance(instance)));
    }

    fn mark(&self) -> usize {
        self.stack.len()
    }

    fn reset(&mut self, mark: usize) {
        self.stack.truncate(mark);
    }
}

pub struct Loader {
    dir: PathBuf,
    /// The spec's file, which may hold more modules after the spec's own.
    root_file: Option<PathBuf>,
    modules: HashMap<String, Rc<LoadedModule>>,
    pub tables: Vec<Table>,
    instances: Vec<InstanceCtx>,
    pub slots: Vec<Slot>,
    lowered: Vec<Option<OpDef>>,
    pending: Vec<OpId>,
    queued: HashSet<OpId>,
    pub vars: Vec<Str>,
    next_local: LocalId,
    bindings: HashMap<String, Binding>,
    pub assumptions: Vec<Assumption>,
    /// The `@` of each `EXCEPT` being lowered, innermost last.
    at: Vec<LocalId>,
    /// The tables each module was declared into, for the config's `[M]` bindings.
    module_tables: HashMap<String, Vec<usize>>,
    /// The spec and the modules it extends, in the order they were declared.
    root_modules: Vec<Rc<LoadedModule>>,
}

/// The root table: the spec and the modules it extends.
pub const ROOT: usize = 0;

impl Loader {
    pub fn new(dir: &Path, bindings: HashMap<String, Binding>) -> Self {
        Self {
            dir: dir.to_path_buf(),
            root_file: None,
            modules: HashMap::new(),
            tables: vec![Table::default()],
            instances: Vec::new(),
            slots: Vec::new(),
            lowered: Vec::new(),
            pending: Vec::new(),
            queued: HashSet::new(),
            vars: Vec::new(),
            next_local: 0,
            bindings,
            assumptions: Vec::new(),
            at: Vec::new(),
            module_tables: HashMap::new(),
            root_modules: Vec::new(),
        }
    }

    /// Whether the spec is a `.spock` file, whose modules are found as `.spock` files too.
    fn spock_root(&self) -> bool {
        self.root_file.as_ref().is_some_and(|file| is_spock(file))
    }

    /// The spec and the modules it extends, in the order they were declared.
    pub fn root_modules(&self) -> &[Rc<LoadedModule>] {
        &self.root_modules
    }

    fn fresh(&mut self) -> LocalId {
        self.next_local += 1;
        self.next_local
    }

    // ---- declaring ----

    /// Parses `file` and declares it as the spec.
    pub fn load_root(&mut self, file: &Path) -> Result<Rc<LoadedModule>> {
        self.root_file = Some(file.to_path_buf());
        let module = self.parse(file)?;
        self.declare(module.clone(), ROOT, None)?;
        Ok(module)
    }

    /// Parses `file` and registers its modules: a `.tla` file's first, or every module of a
    /// `.spock` file (RFD0003). Returns the first.
    fn parse(&mut self, file: &Path) -> Result<Rc<LoadedModule>> {
        let source = std::fs::read_to_string(file)
            .map_err(|err| LoadError::new(format!("{}: {err}", file.display())))?;
        let at = |err: spock_syntax::ParseError| {
            LoadError::at(err.message, file.to_path_buf(), err.span)
        };
        let modules = if is_spock(file) {
            parse_spock(&source).map_err(at)?
        } else {
            vec![parse_module(&source).map_err(at)?]
        };
        let mut first = None;
        for module in modules {
            let loaded = Rc::new(LoadedModule { module, file: file.to_path_buf() });
            self.modules.entry(loaded.module.name.text.clone()).or_insert_with(|| loaded.clone());
            first.get_or_insert(loaded);
        }
        Ok(first.expect("a file parses to at least one module"))
    }

    /// The module named `name`: nested in a loaded module, `name.tla` in the spec's directory,
    /// or a module after the spec's own in the spec's file.
    fn module(&mut self, name: &str) -> Result<Rc<LoadedModule>> {
        if let Some(module) = self.modules.get(name) {
            return Ok(module.clone());
        }
        let extension = if self.spock_root() { "spock" } else { "tla" };
        let file = self.dir.join(format!("{name}.{extension}"));
        let module = if file.exists() {
            self.parse(&file)?
        } else if let Some(source) = standard_source(name) {
            let file = PathBuf::from(format!("<built in>/{name}.tla"));
            let module = parse_module(source)
                .map_err(|err| LoadError::at(err.message, file.clone(), err.span))?;
            Rc::new(LoadedModule { module, file })
        } else if let Some(module) = self.module_in_root_file(name)? {
            module
        } else {
            return Err(LoadError::new(format!(
                "module {name} not found: it isn't next to the spec ({}) and spock doesn't build it in",
                file.display()
            )));
        };
        self.modules.insert(name.to_string(), module.clone());
        Ok(module)
    }

    /// The module `name` from the spec's file. TLC looks there for a module it finds nowhere
    /// else, taking the lines from `---- MODULE name ----` to the next line that starts with
    /// `====` (`FileUtil.createNamedInputStream`, `MonolithSpecExtractor.module`). The rest
    /// of the file is blanked, so positions in the module are positions in the file.
    fn module_in_root_file(&self, name: &str) -> Result<Option<Rc<LoadedModule>>> {
        let Some(root) = &self.root_file else {
            return Ok(None);
        };
        // A `.spock` file's modules were all registered when it was parsed.
        if is_spock(root) {
            return Ok(None);
        }
        let source = std::fs::read_to_string(root)
            .map_err(|err| LoadError::new(format!("{}: {err}", root.display())))?;
        let Some(lines) = module_lines(&source, name) else {
            return Ok(None);
        };
        let mut bytes = source.into_bytes();
        for (i, b) in bytes.iter_mut().enumerate() {
            if !lines.contains(&i) && *b != b'\n' {
                *b = b' ';
            }
        }
        let source = String::from_utf8(bytes).expect("blanking whole lines keeps UTF-8");
        let module = parse_module(&source)
            .map_err(|err| LoadError::at(err.message, root.clone(), err.span))?;
        Ok(Some(Rc::new(LoadedModule { module, file: root.clone() })))
    }

    fn insert(&mut self, table: usize, name: &str, entity: Entity) {
        self.tables[table].names.insert(name.to_string(), entity);
    }

    /// Declares `module`'s names into `table`. `instance` is the instance whose module context
    /// `table` is, if any: its constants and variables are substitutions.
    fn declare(
        &mut self,
        loaded: Rc<LoadedModule>,
        table: usize,
        instance: Option<usize>,
    ) -> Result<()> {
        let name = loaded.module.name.text.clone();
        if !self.tables[table].modules.insert(name.clone()) {
            return Ok(());
        }
        self.module_tables.entry(name).or_default().push(table);
        if table == ROOT {
            self.root_modules.push(loaded.clone());
        }
        for unit in &loaded.module.units {
            if let Unit::Module(nested) = unit {
                let nested = LoadedModule { module: nested.clone(), file: loaded.file.clone() };
                self.modules.insert(nested.module.name.text.clone(), Rc::new(nested));
            }
        }
        for extended in &loaded.module.extends {
            self.extend(&extended.text, table, instance)?;
        }
        for unit in &loaded.module.units {
            match unit {
                Unit::Constants(decls) => {
                    for decl in decls {
                        let name: Str = intern(&decl.name.text);
                        let entity = match instance {
                            None => Entity::Const { name, arity: decl.arity },
                            Some(instance) => Entity::Subst { instance, name, arity: decl.arity },
                        };
                        self.insert(table, &decl.name.text, entity);
                    }
                }
                Unit::Variables(decls) => {
                    for var in decls.iter().map(|decl| &decl.name) {
                        let entity = match instance {
                            None => {
                                self.vars.push(intern(&var.text));
                                Entity::Var(self.vars.len() - 1)
                            }
                            Some(instance) => {
                                Entity::Subst { instance, name: intern(&var.text), arity: 0 }
                            }
                        };
                        self.insert(table, &var.text, entity);
                    }
                }
                Unit::Definition(def) => self.declare_definition(def, table, &loaded.file)?,
                Unit::Instance(inst) => {
                    let id = self.instantiate(inst, table, &[], &loaded.file)?;
                    let inner = self.instances[id].table;
                    let names: Vec<(String, Entity)> = self.tables[inner]
                        .names
                        .iter()
                        .filter(|(_, e)| {
                            matches!(
                                e,
                                Entity::Op { .. } | Entity::Builtin(_) | Entity::Instance(_)
                            )
                        })
                        .map(|(n, e)| (n.clone(), e.clone()))
                        .collect();
                    for (name, entity) in names {
                        self.insert(table, &name, entity);
                    }
                }
                Unit::Assume { name, body } => {
                    self.assumptions.push(Assumption {
                        name: name.as_ref().map(|n| n.text.clone()),
                        table,
                        body: body.clone(),
                        file: loaded.file.clone(),
                    });
                    if let Some(name) = name {
                        self.declare_statement(name, body, table, &loaded.file)?;
                    }
                }
                // A named theorem's statement is a definition, as a named assumption's is.
                Unit::Theorem { name: Some(name), body: Some(body), .. } => {
                    self.declare_statement(name, body, table, &loaded.file)?;
                }
                Unit::Recursive(_) | Unit::Theorem { .. } | Unit::Module(_) | Unit::Model(_) => {}
            }
        }
        Ok(())
    }

    /// `name` for the statement of a named assumption or theorem.
    fn declare_statement(
        &mut self,
        name: &ast::Name,
        body: &ast::Expr,
        table: usize,
        file: &Path,
    ) -> Result<()> {
        let def = ast::Definition {
            local: false,
            name: name.clone(),
            kind: DefinitionKind::Operator { params: Vec::new(), body: body.clone() },
            span: body.span,
        };
        self.declare_definition(&def, table, file)
    }

    fn extend(&mut self, name: &str, table: usize, instance: Option<usize>) -> Result<()> {
        if let Some(builtins) = Builtin::standard_module(name) {
            for (op, builtin) in builtins {
                self.insert(table, op, Entity::Builtin(*builtin));
            }
            return Ok(());
        }
        if is_proof_module(name) {
            return Ok(());
        }
        let module = self.module(name)?;
        self.declare(module, table, instance)
    }

    fn declare_definition(
        &mut self,
        def: &ast::Definition,
        table: usize,
        file: &Path,
    ) -> Result<()> {
        match &def.kind {
            DefinitionKind::Operator { params, .. } => {
                let slot = self.new_slot(def, table, file);
                self.insert(table, &def.name.text, Entity::Op { slot, arity: params.len() });
            }
            DefinitionKind::Function { .. } => {
                let slot = self.new_slot(def, table, file);
                self.insert(table, &def.name.text, Entity::Op { slot, arity: 0 });
            }
            DefinitionKind::Instance { params, instance } => {
                let id = self.instantiate(instance, table, params, file)?;
                self.insert(table, &def.name.text, Entity::Instance(id));
            }
        }
        Ok(())
    }

    fn new_slot(&mut self, def: &ast::Definition, table: usize, file: &Path) -> OpId {
        self.slots.push(Slot {
            name: intern(&def.name.text),
            table,
            def: Rc::new(def.clone()),
            file: file.to_path_buf(),
        });
        self.lowered.push(None);
        self.slots.len() - 1
    }

    fn instantiate(
        &mut self,
        inst: &ast::Instance,
        outer: usize,
        params: &[ast::OpDecl],
        file: &Path,
    ) -> Result<usize> {
        let own_params: Vec<(String, Param)> = params
            .iter()
            .map(|p| (p.name.text.clone(), Param { id: self.fresh(), arity: p.arity }))
            .collect();
        let mut table_params = self.tables[outer].params.clone();
        table_params.extend(own_params.iter().cloned());
        self.tables.push(Table { params: table_params, ..Table::default() });
        let table = self.tables.len() - 1;
        let id = self.instances.len();
        self.instances.push(InstanceCtx {
            outer,
            table,
            substitutions: inst
                .substitutions
                .iter()
                .map(|(n, e)| (n.text.clone(), e.clone()))
                .collect(),
            own_params,
            file: file.to_path_buf(),
        });
        let name = &inst.module.text;
        if let Some(builtins) = Builtin::standard_module(name) {
            for (op, builtin) in builtins {
                self.insert(table, op, Entity::Builtin(*builtin));
            }
        } else {
            let module = self
                .module(name)
                .map_err(|err| LoadError::at(err.message, file.to_path_buf(), inst.span))?;
            self.declare(module, table, Some(id))?;
        }
        Ok(id)
    }

    /// Applies the config's overrides of definitions (`Op <- Def`, `Op = 3`) and its `[M]`
    /// bindings. Constants are bound when they are lowered.
    pub fn apply_overrides(&mut self, module_bindings: &[(String, String, Binding)]) -> Result<()> {
        let mut overrides: Vec<(String, Binding)> =
            self.bindings.iter().map(|(name, binding)| (name.clone(), binding.clone())).collect();
        overrides.sort_by(|a, b| a.0.cmp(&b.0));
        for (name, binding) in overrides {
            // Constants are bound where they are used, and TLC ignores a binding for a name
            // the spec doesn't declare.
            let overridden = self.tables[ROOT].names.get(&name).cloned();
            if let Some(Entity::Op { .. } | Entity::Builtin(_)) = overridden {
                let entity = match binding {
                    Binding::Value(v) => Entity::Value(v),
                    Binding::Substitution(with) => self.root_entity(&with)?,
                };
                // A built-in such as Seq is one definition wherever a module uses it, and TLC
                // overrides the definition, so `Seq <- BoundedSeq` holds in instances too.
                if let Some(Entity::Builtin(builtin)) = overridden {
                    for table in 0..self.tables.len() {
                        let uses: Vec<String> = self.tables[table]
                            .names
                            .iter()
                            .filter(|(_, e)| matches!(e, Entity::Builtin(b) if *b == builtin))
                            .map(|(n, _)| n.clone())
                            .collect();
                        for n in uses {
                            self.insert(table, &n, entity.clone());
                        }
                    }
                }
                self.insert(ROOT, &name, entity);
            }
        }
        for (module, name, binding) in module_bindings {
            let tables = self.module_tables.get(module).cloned().unwrap_or_default();
            if tables.is_empty() {
                return Err(LoadError::new(format!(
                    "the config binds {name} in module {module}, which the spec doesn't use"
                )));
            }
            let entity = match binding {
                Binding::Value(v) => Entity::Value(v.clone()),
                Binding::Substitution(with) => self.root_entity(with)?,
            };
            for table in tables {
                self.insert(table, name, entity.clone());
            }
        }
        Ok(())
    }

    fn root_entity(&self, name: &str) -> Result<Entity> {
        self.tables[ROOT].names.get(name).cloned().ok_or_else(|| {
            LoadError::new(format!("the config names {name}, which the spec doesn't define"))
        })
    }

    // ---- lowering ----

    /// The operator a name in the root table stands for.
    pub fn root_op(&self, name: &str) -> Result<(OpId, usize)> {
        match self.tables[ROOT].names.get(name) {
            Some(Entity::Op { slot, arity }) => Ok((*slot, *arity)),
            Some(_) => Err(LoadError::new(format!("{name} is not an operator definition"))),
            None => Err(LoadError::new(format!(
                "the config names {name}, which the spec doesn't define"
            ))),
        }
    }

    /// A call of the 0-arity root operator `name`.
    pub fn call_root(&mut self, name: &str) -> Result<Expr> {
        let (slot, arity) = self.root_op(name)?;
        if arity != 0 {
            return Err(LoadError::new(format!(
                "{name} takes {arity} arguments, so the config can't name it here"
            )));
        }
        self.use_slot(slot);
        Ok(Expr::Call(slot, Vec::new()))
    }

    fn use_slot(&mut self, slot: OpId) {
        if self.queued.insert(slot) {
            self.pending.push(slot);
        }
    }

    /// Lowers every definition the lowered expressions use.
    pub fn finish(&mut self) -> Result<()> {
        while let Some(slot) = self.pending.pop() {
            let def = self.lower_slot(slot)?;
            self.lowered[slot] = Some(def);
        }
        Ok(())
    }

    /// The program: every operator, the ones nothing used left unloaded.
    pub fn program(&mut self) -> Program {
        let ops = self
            .lowered
            .iter_mut()
            .zip(&self.slots)
            .map(|(def, slot)| {
                def.take().unwrap_or_else(|| OpDef {
                    name: slot.name,
                    params: Vec::new(),
                    body: Expr::Value(Value::Bool(false)),
                    kind: OpKind::Unused,
                })
            })
            .collect();
        Program { vars: self.vars.clone(), ops }
    }

    fn locals_for(&self, table: usize) -> Locals {
        let mut locals = Locals::default();
        for (name, param) in &self.tables[table].params {
            locals.push(name, param.id, param.arity);
        }
        locals
    }

    fn lower_slot(&mut self, slot: OpId) -> Result<OpDef> {
        let table = self.slots[slot].table;
        let def = self.slots[slot].def.clone();
        let file = self.slots[slot].file.clone();
        let mut locals = self.locals_for(table);
        let mut params: Vec<Param> = self.tables[table].params.iter().map(|(_, p)| *p).collect();
        let name = self.slots[slot].name;
        let lowered = match &def.kind {
            DefinitionKind::Operator { params: own, body } => {
                for p in own {
                    let id = self.fresh();
                    locals.push(&p.name.text, id, p.arity);
                    params.push(Param { id, arity: p.arity });
                }
                let body = self.lower(body, table, &mut locals, &file)?;
                OpDef { name, params, body, kind: OpKind::Operator }
            }
            DefinitionKind::Function { bounds, body } => {
                let binders = self.lower_bounds(bounds, table, &mut locals, &file)?;
                let body = self.lower(body, table, &mut locals, &file)?;
                let recursive = level::uses_op(&body, slot);
                OpDef { name, params, body, kind: OpKind::Function(FnSpec { binders, recursive }) }
            }
            DefinitionKind::Instance { .. } => unreachable!("instances aren't slots"),
        };
        Ok(lowered)
    }

    /// Lowers an expression of the root module context, such as an assumption.
    pub fn lower_in(&mut self, expr: &ast::Expr, table: usize, file: &Path) -> Result<Expr> {
        let mut locals = self.locals_for(table);
        self.lower(expr, table, &mut locals, file)
    }

    fn resolve(&self, name: &str, table: usize, locals: &Locals) -> Option<Resolved> {
        match locals.find(name) {
            Some(Local::Name(id, arity)) => return Some(Resolved::Local(id, arity)),
            Some(Local::Instance(id)) => return Some(Resolved::Entity(Entity::Instance(id))),
            None => {}
        }
        if let Some(entity) = self.tables[table].names.get(name) {
            return Some(Resolved::Entity(entity.clone()));
        }
        Builtin::core(name).map(|b| Resolved::Entity(Entity::Builtin(b)))
    }

    fn lower(
        &mut self,
        expr: &ast::Expr,
        table: usize,
        locals: &mut Locals,
        file: &Path,
    ) -> Result<Expr> {
        let err = |message: String| LoadError::at(message, file.to_path_buf(), expr.span);
        Ok(match &expr.kind {
            ExprKind::Bool(b) => Expr::Value(Value::Bool(*b)),
            ExprKind::Number(n) => Expr::Value(Value::Int(*n)),
            ExprKind::String(s) => Expr::Value(Value::str(s)),
            ExprKind::Name(name, args) => {
                let resolved = self
                    .resolve(&name.text, table, locals)
                    .ok_or_else(|| err(format!("unknown name `{}`", name.text)))?;
                self.lower_ref(resolved, &name.text, args, table, locals, file, expr.span)?
            }
            ExprKind::Op("~>", args) => {
                Expr::Temporal(TemporalKind::LeadsTo, self.lower_all(args, table, locals, file)?)
            }
            ExprKind::Op("-+->", args) => {
                Expr::Temporal(TemporalKind::WhilePlus, self.lower_all(args, table, locals, file)?)
            }
            ExprKind::Op("\\cdot", _) => {
                return Err(
                    LoadError::unsupported("action composition (\\cdot)").or_at(file, expr.span)
                );
            }
            ExprKind::Op(op, args) => {
                let resolved = self.resolve(op, table, locals).ok_or_else(|| {
                    err(format!(
                        "unknown operator `{op}`: is a module like Naturals missing from EXTENDS?"
                    ))
                })?;
                self.lower_ref(resolved, op, args, table, locals, file, expr.span)?
            }
            ExprKind::Qualified(steps) => {
                self.lower_qualified(steps, table, locals, file, expr.span)?
            }
            ExprKind::Label(_, _, body) => self.lower(body, table, locals, file)?,
            ExprKind::And(items) => Expr::And(self.lower_all(items, table, locals, file)?),
            ExprKind::Or(items) => Expr::Or(self.lower_all(items, table, locals, file)?),
            ExprKind::If(c, t, e) => Expr::If(
                Box::new(self.lower(c, table, locals, file)?),
                Box::new(self.lower(t, table, locals, file)?),
                Box::new(self.lower(e, table, locals, file)?),
            ),
            ExprKind::Case(arms, other) => {
                let mut lowered = Vec::with_capacity(arms.len());
                for (guard, body) in arms {
                    lowered.push((
                        self.lower(guard, table, locals, file)?,
                        self.lower(body, table, locals, file)?,
                    ));
                }
                let other = match other {
                    Some(other) => Some(Box::new(self.lower(other, table, locals, file)?)),
                    None => None,
                };
                Expr::Case(lowered, other)
            }
            ExprKind::Let(items, body) => {
                let mark = locals.mark();
                let mut defs = Vec::new();
                // All of a LET's names are in scope in all of its definitions, which covers
                // RECURSIVE ones.
                let mut ids = Vec::new();
                for item in items {
                    if let ast::LetItem::Definition(def) = item {
                        // An instance's substitutions are lowered where the LET is, which
                        // gives them their meaning unless they use the LET's bound names:
                        // TLA+ forbids shadowing, so those are unknown there.
                        if let DefinitionKind::Instance { params, instance } = &def.kind {
                            let id = self.instantiate(instance, table, params, file)?;
                            locals.push_instance(&def.name.text, id);
                            continue;
                        }
                        let id = self.fresh();
                        let arity = match &def.kind {
                            DefinitionKind::Operator { params, .. } => params.len(),
                            _ => 0,
                        };
                        locals.push(&def.name.text, id, arity);
                        ids.push(id);
                    }
                }
                let mut ids = ids.into_iter();
                for item in items {
                    let ast::LetItem::Definition(def) = item else { continue };
                    if matches!(def.kind, DefinitionKind::Instance { .. }) {
                        continue;
                    }
                    let id = ids.next().expect("one id per definition");
                    let inner = locals.mark();
                    let lowered = match &def.kind {
                        DefinitionKind::Operator { params, body } => {
                            let mut lowered_params = Vec::new();
                            for p in params {
                                let pid = self.fresh();
                                locals.push(&p.name.text, pid, p.arity);
                                lowered_params.push(Param { id: pid, arity: p.arity });
                            }
                            let body = self.lower(body, table, locals, file)?;
                            LetDef {
                                id,
                                name: intern(&def.name.text),
                                params: lowered_params,
                                body,
                                function: None,
                            }
                        }
                        DefinitionKind::Function { bounds, body } => {
                            let binders = self.lower_bounds(bounds, table, locals, file)?;
                            let body = self.lower(body, table, locals, file)?;
                            let recursive = level::uses_local(&body, id);
                            LetDef {
                                id,
                                name: intern(&def.name.text),
                                params: Vec::new(),
                                body,
                                function: Some(FnSpec { binders, recursive }),
                            }
                        }
                        DefinitionKind::Instance { .. } => unreachable!("instantiated above"),
                    };
                    locals.reset(inner);
                    defs.push(lowered);
                }
                let body = self.lower(body, table, locals, file)?;
                locals.reset(mark);
                Expr::Let(defs, Box::new(body))
            }
            ExprKind::Forall(bounds, body) | ExprKind::Exists(bounds, body) => {
                let mark = locals.mark();
                let binders = self.lower_bounds(bounds, table, locals, file)?;
                let body = Box::new(self.lower(body, table, locals, file)?);
                locals.reset(mark);
                if matches!(expr.kind, ExprKind::Forall(..)) {
                    Expr::Forall(binders, body)
                } else {
                    Expr::Exists(binders, body)
                }
            }
            ExprKind::Choose(bound, body) => {
                let mark = locals.mark();
                let mut binders =
                    self.lower_bounds(std::slice::from_ref(&**bound), table, locals, file)?;
                let body = self.lower(body, table, locals, file)?;
                locals.reset(mark);
                Expr::Choose(Box::new(binders.remove(0)), Box::new(body))
            }
            ExprKind::SetEnum(items) => Expr::SetEnum(self.lower_all(items, table, locals, file)?),
            ExprKind::SetFilter(bound, pred) => {
                let mark = locals.mark();
                let mut binders =
                    self.lower_bounds(std::slice::from_ref(&**bound), table, locals, file)?;
                let pred = self.lower(pred, table, locals, file)?;
                locals.reset(mark);
                Expr::SetFilter(Box::new(binders.remove(0)), Box::new(pred))
            }
            ExprKind::SetMap(body, bounds) => {
                let mark = locals.mark();
                let binders = self.lower_bounds(bounds, table, locals, file)?;
                let body = self.lower(body, table, locals, file)?;
                locals.reset(mark);
                Expr::SetMap(Box::new(body), binders)
            }
            ExprKind::Tuple(items) => Expr::Tuple(self.lower_all(items, table, locals, file)?),
            ExprKind::FnCons(bounds, body) => {
                let mark = locals.mark();
                let binders = self.lower_bounds(bounds, table, locals, file)?;
                let body = self.lower(body, table, locals, file)?;
                locals.reset(mark);
                Expr::FnCons(binders, Box::new(body))
            }
            ExprKind::FnApply(f, args) => {
                let arg = if args.len() == 1 {
                    self.lower(&args[0], table, locals, file)?
                } else {
                    Expr::Tuple(self.lower_all(args, table, locals, file)?)
                };
                // `f[x]` for `f[x \in S] == body` evaluates the body, so recursion works.
                if let ExprKind::Name(name, fargs) = &f.kind
                    && fargs.is_empty()
                    && let Some(Resolved::Entity(Entity::Op { slot, .. })) =
                        self.resolve(&name.text, table, locals)
                    && matches!(self.slots[slot].def.kind, DefinitionKind::Function { .. })
                {
                    self.use_slot(slot);
                    let leading = self.leading(self.slots[slot].table);
                    return Ok(Expr::ApplyFnDef(slot, leading, Box::new(arg)));
                }
                Expr::FnApply(Box::new(self.lower(f, table, locals, file)?), Box::new(arg))
            }
            ExprKind::FnSet(s, t) => Expr::FnSet(
                Box::new(self.lower(s, table, locals, file)?),
                Box::new(self.lower(t, table, locals, file)?),
            ),
            ExprKind::Record(fields) | ExprKind::RecordSet(fields) => {
                let mut lowered = Vec::with_capacity(fields.len());
                for (name, value) in fields {
                    lowered.push((intern(&name.text), self.lower(value, table, locals, file)?));
                }
                if matches!(expr.kind, ExprKind::Record(_)) {
                    Expr::Record(lowered)
                } else {
                    Expr::RecordSet(lowered)
                }
            }
            ExprKind::Field(record, name) => {
                Expr::Field(Box::new(self.lower(record, table, locals, file)?), intern(&name.text))
            }
            ExprKind::Except(base, updates) => {
                let base = self.lower(base, table, locals, file)?;
                let at = self.fresh();
                self.at.push(at);
                let mut lowered = Vec::with_capacity(updates.len());
                for update in updates {
                    let mut path = Vec::with_capacity(update.path.len());
                    for key in &update.path {
                        path.push(match key {
                            ast::ExceptKey::Index(args) if args.len() == 1 => {
                                ExceptKey::Index(self.lower(&args[0], table, locals, file)?)
                            }
                            ast::ExceptKey::Index(args) => ExceptKey::Index(Expr::Tuple(
                                self.lower_all(args, table, locals, file)?,
                            )),
                            ast::ExceptKey::Field(name) => ExceptKey::Field(intern(&name.text)),
                        });
                    }
                    let value = self.lower(&update.value, table, locals, file)?;
                    lowered.push(ExceptUpdate { path, value });
                }
                self.at.pop();
                Expr::Except(Box::new(base), lowered, at)
            }
            ExprKind::At => match self.at.last() {
                Some(at) => Expr::Local(*at),
                None => return Err(err("`@` outside an EXCEPT".into())),
            },
            ExprKind::Times(items) => Expr::Times(self.lower_all(items, table, locals, file)?),
            ExprKind::Prime(inner) => match self.lower(inner, table, locals, file)? {
                Expr::Var(i) => Expr::PrimedVar(i),
                other => Expr::Prime(Box::new(other)),
            },
            ExprKind::Unchanged(inner) => {
                Expr::Unchanged(Box::new(self.lower(inner, table, locals, file)?))
            }
            ExprKind::Enabled(inner) => {
                Expr::Enabled(Box::new(self.lower(inner, table, locals, file)?))
            }
            ExprKind::BoxAction(a, v) => Expr::BoxAction(
                Box::new(self.lower(a, table, locals, file)?),
                Box::new(self.lower(v, table, locals, file)?),
            ),
            ExprKind::AngleAction(a, v) => Expr::AngleAction(
                Box::new(self.lower(a, table, locals, file)?),
                Box::new(self.lower(v, table, locals, file)?),
            ),
            ExprKind::Always(inner) => {
                Expr::Temporal(TemporalKind::Always, vec![self.lower(inner, table, locals, file)?])
            }
            ExprKind::Eventually(inner) => Expr::Temporal(
                TemporalKind::Eventually,
                vec![self.lower(inner, table, locals, file)?],
            ),
            ExprKind::Fairness { strong, vars, action } => Expr::Temporal(
                if *strong { TemporalKind::StrongFairness } else { TemporalKind::WeakFairness },
                vec![
                    self.lower(vars, table, locals, file)?,
                    self.lower(action, table, locals, file)?,
                ],
            ),
            ExprKind::TemporalQuantifier { .. } => {
                Expr::Temporal(TemporalKind::Quantifier, Vec::new())
            }
            ExprKind::Lambda(..) => {
                return Err(err("LAMBDA is only allowed as an operator's argument".into()));
            }
        })
    }

    fn lower_all(
        &mut self,
        items: &[ast::Expr],
        table: usize,
        locals: &mut Locals,
        file: &Path,
    ) -> Result<Vec<Expr>> {
        items.iter().map(|item| self.lower(item, table, locals, file)).collect()
    }

    /// Lowers bounds, putting their names in scope; the caller resets the scope. Every set is
    /// lowered outside the bounds, as TLC evaluates them: `\E x \in S, y \in T` can't use `x`
    /// in `T`.
    fn lower_bounds(
        &mut self,
        bounds: &[ast::Bound],
        table: usize,
        locals: &mut Locals,
        file: &Path,
    ) -> Result<Vec<Binder>> {
        let mut sets = Vec::with_capacity(bounds.len());
        for bound in bounds {
            sets.push(match &bound.set {
                Some(set) => Some(self.lower(set, table, locals, file)?),
                None => None,
            });
        }
        let mut binders = Vec::with_capacity(bounds.len());
        for (bound, set) in bounds.iter().zip(sets) {
            let pattern = match &bound.pattern {
                ast::Pattern::Name(name) => {
                    let id = self.fresh();
                    locals.push(&name.text, id, 0);
                    Pattern::Name(id)
                }
                ast::Pattern::Tuple(names) => Pattern::Tuple(
                    names
                        .iter()
                        .map(|name| {
                            let id = self.fresh();
                            locals.push(&name.text, id, 0);
                            id
                        })
                        .collect(),
                ),
            };
            binders.push(Binder { pattern, set });
        }
        Ok(binders)
    }

    /// The leading arguments of a call of an operator declared in `table`, from inside the
    /// same module context: its instance parameters, passed through.
    fn leading(&self, table: usize) -> Vec<Expr> {
        self.tables[table].params.iter().map(|(_, p)| Expr::Local(p.id)).collect()
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_ref(
        &mut self,
        resolved: Resolved,
        name: &str,
        args: &[ast::Expr],
        table: usize,
        locals: &mut Locals,
        file: &Path,
        span: Span,
    ) -> Result<Expr> {
        let err = |message: String| LoadError::at(message, file.to_path_buf(), span);
        let arity_mismatch =
            |arity: usize| err(format!("{name} takes {arity} arguments, given {}", args.len()));
        match resolved {
            Resolved::Local(id, arity) => {
                if args.is_empty() && arity == 0 {
                    Ok(Expr::Local(id))
                } else if args.len() == arity {
                    let args = self.lower_args(args, None, table, locals, file)?;
                    Ok(Expr::CallLocal(id, args))
                } else {
                    Err(arity_mismatch(arity))
                }
            }
            Resolved::Entity(entity) => match entity {
                Entity::Var(i) if args.is_empty() => Ok(Expr::Var(i)),
                Entity::Var(_) => {
                    Err(err(format!("variable {name} can't be applied to arguments")))
                }
                Entity::Value(v) if args.is_empty() => Ok(Expr::Value(v)),
                Entity::Value(_) => Err(err(format!("{name} is a value, not an operator"))),
                Entity::Const { name: constant, arity } => {
                    if args.len() != arity {
                        return Err(arity_mismatch(arity));
                    }
                    self.lower_constant(constant, args, table, locals, file, span)
                }
                Entity::Subst { instance, name: constant, arity } => {
                    if args.len() != arity {
                        return Err(arity_mismatch(arity));
                    }
                    self.lower_subst(instance, constant, args, table, locals, file, span)
                }
                Entity::Op { slot, arity } => {
                    if args.len() != arity {
                        return Err(arity_mismatch(arity));
                    }
                    self.use_slot(slot);
                    let def = self.slots[slot].def.clone();
                    let arities: Vec<usize> = match &def.kind {
                        DefinitionKind::Operator { params, .. } => {
                            params.iter().map(|p| p.arity).collect()
                        }
                        _ => Vec::new(),
                    };
                    let mut lowered = self.leading(self.slots[slot].table);
                    lowered.extend(self.lower_args(args, Some(&arities), table, locals, file)?);
                    Ok(Expr::Call(slot, lowered))
                }
                Entity::Builtin(builtin) => {
                    if args.len() != builtin.arity() {
                        return Err(arity_mismatch(builtin.arity()));
                    }
                    let arities: Vec<usize> = match builtin {
                        Builtin::SelectSeq => vec![0, 1],
                        Builtin::SortSeq => vec![0, 2],
                        _ => vec![0; args.len()],
                    };
                    let args = self.lower_args(args, Some(&arities), table, locals, file)?;
                    Ok(Expr::Builtin(builtin, args))
                }
                Entity::Instance(_) => Err(err(format!("{name} is an instance: use {name}!Op"))),
            },
        }
    }

    /// Arguments of an operator. Where the parameter is an operator, the argument is an
    /// `OpArg`. Without arities (a parameter or `LET` operator), an argument that names an
    /// operator is passed as one.
    fn lower_args(
        &mut self,
        args: &[ast::Expr],
        arities: Option<&[usize]>,
        table: usize,
        locals: &mut Locals,
        file: &Path,
    ) -> Result<Vec<Expr>> {
        let mut lowered = Vec::with_capacity(args.len());
        for (i, arg) in args.iter().enumerate() {
            let wants_op = arities.map(|a| a.get(i).copied().unwrap_or(0) > 0);
            lowered.push(self.lower_arg(arg, wants_op, table, locals, file)?);
        }
        Ok(lowered)
    }

    fn lower_arg(
        &mut self,
        arg: &ast::Expr,
        wants_op: Option<bool>,
        table: usize,
        locals: &mut Locals,
        file: &Path,
    ) -> Result<Expr> {
        if let ExprKind::Lambda(names, body) = &arg.kind {
            let mark = locals.mark();
            let mut params = Vec::new();
            for name in names {
                let id = self.fresh();
                locals.push(&name.text, id, 0);
                params.push(Param { id, arity: 0 });
            }
            let body = self.lower(body, table, locals, file)?;
            locals.reset(mark);
            return Ok(Expr::OpArg(OpRef::Lambda { params, body: Box::new(body) }));
        }
        if wants_op != Some(false)
            && let ExprKind::Name(name, args) = &arg.kind
            && args.is_empty()
            && let Some(resolved) = self.resolve(&name.text, table, locals)
        {
            let op = match resolved {
                Resolved::Local(id, arity) if arity > 0 => Some(OpRef::Local(id)),
                Resolved::Entity(Entity::Op { slot, arity })
                    if arity > 0 || wants_op == Some(true) =>
                {
                    self.use_slot(slot);
                    Some(OpRef::User { op: slot, leading: self.leading(self.slots[slot].table) })
                }
                Resolved::Entity(Entity::Builtin(b)) if b.arity() > 0 => Some(OpRef::Builtin(b)),
                _ => None,
            };
            if let Some(op) = op {
                return Ok(Expr::OpArg(op));
            }
        }
        if wants_op == Some(true) {
            return Err(LoadError::at(
                "expected an operator as this argument",
                file.to_path_buf(),
                arg.span,
            ));
        }
        self.lower(arg, table, locals, file)
    }

    fn lower_constant(
        &mut self,
        name: &str,
        args: &[ast::Expr],
        table: usize,
        locals: &mut Locals,
        file: &Path,
        span: Span,
    ) -> Result<Expr> {
        match self.bindings.get(name).cloned() {
            Some(Binding::Value(v)) if args.is_empty() => Ok(Expr::Value(v)),
            Some(Binding::Value(_)) => Err(LoadError::at(
                format!("constant operator {name} needs a definition (<-), not a value"),
                file.to_path_buf(),
                span,
            )),
            Some(Binding::Substitution(with)) => {
                let entity = self.root_entity(&with)?;
                self.lower_ref(Resolved::Entity(entity), &with, args, table, locals, file, span)
            }
            None => Err(LoadError::at(
                format!("the config gives constant {name} no value"),
                file.to_path_buf(),
                span,
            )),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_subst(
        &mut self,
        instance: usize,
        name: &str,
        args: &[ast::Expr],
        table: usize,
        locals: &mut Locals,
        file: &Path,
        span: Span,
    ) -> Result<Expr> {
        let outer = self.instances[instance].outer;
        let inst_file = self.instances[instance].file.clone();
        let mut outer_locals = self.locals_for(outer);
        for (n, p) in self.instances[instance].own_params.clone() {
            outer_locals.push(&n, p.id, p.arity);
        }
        match self.instances[instance].substitutions.get(name).cloned() {
            Some(expr) if args.is_empty() => {
                self.lower(&expr, outer, &mut outer_locals, &inst_file)
            }
            Some(expr) => match &expr.kind {
                // `F <- G` for a constant operator F.
                ExprKind::Name(with, wargs) if wargs.is_empty() => {
                    let resolved =
                        self.resolve(&with.text, outer, &outer_locals).ok_or_else(|| {
                            LoadError::at(
                                format!("unknown name `{}`", with.text),
                                inst_file.clone(),
                                expr.span,
                            )
                        })?;
                    let lowered_args = self.lower_args(args, None, table, locals, file)?;
                    match self.lower_ref(
                        resolved,
                        &with.text,
                        &[],
                        outer,
                        &mut outer_locals,
                        &inst_file,
                        expr.span,
                    ) {
                        Ok(Expr::Call(slot, mut leading)) => {
                            leading.extend(lowered_args);
                            Ok(Expr::Call(slot, leading))
                        }
                        Ok(Expr::Builtin(b, _)) => Ok(Expr::Builtin(b, lowered_args)),
                        _ => {
                            let lowered = self.lower_arg(
                                &expr,
                                Some(true),
                                outer,
                                &mut outer_locals,
                                &inst_file,
                            )?;
                            apply_op_ref(lowered, lowered_args, span, file)
                        }
                    }
                }
                _ => {
                    let lowered =
                        self.lower_arg(&expr, Some(true), outer, &mut outer_locals, &inst_file)?;
                    let lowered_args = self.lower_args(args, None, table, locals, file)?;
                    apply_op_ref(lowered, lowered_args, span, file)
                }
            },
            None => {
                let resolved = self.resolve(name, outer, &outer_locals).ok_or_else(|| {
                    LoadError::at(
                        format!("the instance gives {name} no substitution, and there is no {name} where it is instantiated"),
                        inst_file.clone(),
                        span,
                    )
                })?;
                if args.is_empty() {
                    self.lower_ref(resolved, name, &[], outer, &mut outer_locals, &inst_file, span)
                } else {
                    match resolved {
                        Resolved::Entity(Entity::Op { slot, .. }) => {
                            let lowered_args = self.lower_args(args, None, table, locals, file)?;
                            self.use_slot(slot);
                            let mut lowered = self.leading(self.slots[slot].table);
                            lowered.extend(lowered_args);
                            Ok(Expr::Call(slot, lowered))
                        }
                        Resolved::Entity(Entity::Builtin(b)) => {
                            Ok(Expr::Builtin(b, self.lower_args(args, None, table, locals, file)?))
                        }
                        Resolved::Local(id, _) => Ok(Expr::CallLocal(
                            id,
                            self.lower_args(args, None, table, locals, file)?,
                        )),
                        // An operator constant of an instance inside an instance, as BlockDag's
                        // Leader(_) is Sailfish's, which is the spec's: follow the chain, with
                        // the arguments where they are written.
                        Resolved::Entity(Entity::Subst { instance, name: outer_name, .. }) => {
                            self.lower_subst(instance, outer_name, args, table, locals, file, span)
                        }
                        Resolved::Entity(Entity::Const { name: constant, .. }) => {
                            self.lower_constant(constant, args, table, locals, file, span)
                        }
                        _ => Err(LoadError::at(
                            format!("{name} is not an operator"),
                            file.to_path_buf(),
                            span,
                        )),
                    }
                }
            }
        }
    }

    fn lower_qualified(
        &mut self,
        steps: &[Step],
        table: usize,
        locals: &mut Locals,
        file: &Path,
        span: Span,
    ) -> Result<Expr> {
        let err = |message: String| LoadError::at(message, file.to_path_buf(), span);
        let mut context = table;
        let mut leading = self.leading(table);
        for (i, step) in steps.iter().enumerate() {
            let last = i + 1 == steps.len();
            let Step::Name(name, args) = step else {
                return Err(err("a selector like !1 or !: must follow a definition's name".into()));
            };
            let scope = if i == 0 { std::mem::take(locals) } else { Locals::default() };
            let resolved = self.resolve(&name.text, context, &scope);
            if i == 0 {
                *locals = scope;
            }
            let resolved = resolved.ok_or_else(|| err(format!("unknown name `{}`", name.text)))?;
            match resolved {
                Resolved::Entity(Entity::Instance(id)) if !last => {
                    for arg in args {
                        leading.push(self.lower(arg, table, locals, file)?);
                    }
                    context = self.instances[id].table;
                }
                Resolved::Entity(Entity::Op { slot, arity })
                    if last || matches!(steps[i + 1], Step::Name(..)) =>
                {
                    if !last {
                        return Err(err(format!("{} is not an instance", name.text)));
                    }
                    if args.len() != arity {
                        return Err(err(format!(
                            "{} takes {arity} arguments, given {}",
                            name.text,
                            args.len()
                        )));
                    }
                    self.use_slot(slot);
                    let def = self.slots[slot].def.clone();
                    let arities: Vec<usize> = match &def.kind {
                        DefinitionKind::Operator { params, .. } => {
                            params.iter().map(|p| p.arity).collect()
                        }
                        _ => Vec::new(),
                    };
                    let mut lowered = leading;
                    lowered.extend(self.lower_args(args, Some(&arities), table, locals, file)?);
                    return Ok(Expr::Call(slot, lowered));
                }
                Resolved::Entity(Entity::Op { slot, .. }) => {
                    // `Op!1`, `Op!:`: a part of the definition, chosen by position.
                    return self.lower_selection(slot, &steps[i + 1..], file, span);
                }
                resolved if last => {
                    let mut scope = if context == table {
                        std::mem::take(locals)
                    } else {
                        self.locals_for(context)
                    };
                    let lowered =
                        self.lower_ref(resolved, &name.text, args, context, &mut scope, file, span);
                    if context == table {
                        *locals = scope;
                    }
                    return lowered;
                }
                _ => return Err(err(format!("{} is not an instance", name.text))),
            }
        }
        Err(err("an empty qualified name".into()))
    }

    /// `Op!1!2` or `Op!:`: the part of `Op`'s body the selectors pick.
    fn lower_selection(
        &mut self,
        slot: OpId,
        selectors: &[Step],
        file: &Path,
        span: Span,
    ) -> Result<Expr> {
        let def = self.slots[slot].def.clone();
        let table = self.slots[slot].table;
        let slot_file = self.slots[slot].file.clone();
        let DefinitionKind::Operator { params, body } = &def.kind else {
            return Err(LoadError::at(
                "only an operator's body can be selected from",
                file.to_path_buf(),
                span,
            ));
        };
        if !params.is_empty() {
            return Err(LoadError::at(
                "selecting from an operator with parameters is not supported",
                file.to_path_buf(),
                span,
            ));
        }
        let mut part = body;
        for selector in selectors {
            part = match (selector, &part.kind) {
                (Step::Colon, _) => part,
                (Step::Nth(n), ExprKind::And(items) | ExprKind::Or(items))
                    if *n >= 1 && (*n as usize) <= items.len() =>
                {
                    &items[*n as usize - 1]
                }
                (Step::Nth(n), ExprKind::Label(_, _, inner)) => match &inner.kind {
                    ExprKind::And(items) | ExprKind::Or(items)
                        if *n >= 1 && (*n as usize) <= items.len() =>
                    {
                        &items[*n as usize - 1]
                    }
                    _ => {
                        return Err(LoadError::at(
                            "this selector picks nothing",
                            file.to_path_buf(),
                            span,
                        ));
                    }
                },
                _ => {
                    return Err(LoadError::at(
                        "this selector is not supported",
                        file.to_path_buf(),
                        span,
                    ));
                }
            };
        }
        let part = part.clone();
        self.lower_in(&part, table, &slot_file)
    }
}

/// Proof modules have nothing a model checker evaluates, so extending one adds nothing.
pub(crate) fn is_proof_module(name: &str) -> bool {
    matches!(
        name,
        "TLAPS"
            | "NaturalsInduction"
            | "FiniteSetTheorems"
            | "SequenceTheorems"
            | "WellFoundedInduction"
    )
}

fn is_spock(file: &Path) -> bool {
    file.extension().is_some_and(|e| e == "spock")
}

/// The source of a standard module spock takes from TLC's TLA+ definitions rather than
/// building in: TLC finds standard modules after the spec's directory and before the spec's
/// file.
pub(crate) fn standard_source(name: &str) -> Option<&'static str> {
    match name {
        "Bags" => Some(include_str!("modules/Bags.tla")),
        _ => None,
    }
}

/// The bytes of the lines of module `name` in `source`, as `MonolithSpecExtractor.module`
/// finds them: from a line `---- MODULE name ----` to the next line starting with `====`, or
/// to the end.
pub(crate) fn module_lines(source: &str, name: &str) -> Option<std::ops::Range<usize>> {
    let mut start = None;
    let mut offset = 0;
    for line in source.split_inclusive('\n') {
        let text = line.trim_end_matches(['\n', '\r']);
        match start {
            None if is_module_header(text, name) => start = Some(offset),
            Some(start) if text.starts_with("====") => return Some(start..offset + line.len()),
            _ => {}
        }
        offset += line.len();
    }
    start.map(|start| start..source.len())
}

/// Whether `line` is `-----*\s*MODULE\s+name\s*----*`, the whole line.
fn is_module_header(line: &str, name: &str) -> bool {
    let Some(rest) = line.strip_prefix("----") else {
        return false;
    };
    let Some(rest) = rest.trim_start_matches('-').trim_start().strip_prefix("MODULE") else {
        return false;
    };
    if !rest.starts_with(char::is_whitespace) {
        return false;
    }
    let Some(rest) = rest.trim_start().strip_prefix(name) else {
        return false;
    };
    let dashes = rest.trim_start();
    dashes.len() >= 3 && dashes.bytes().all(|b| b == b'-')
}

#[derive(Debug, Clone)]
enum Resolved {
    Local(LocalId, usize),
    Entity(Entity),
}

/// An operator argument applied to arguments, as a substitution `F <- LAMBDA x : e` used.
fn apply_op_ref(op: Expr, args: Vec<Expr>, span: Span, file: &Path) -> Result<Expr> {
    match op {
        Expr::OpArg(OpRef::User { op, mut leading }) => {
            leading.extend(args);
            Ok(Expr::Call(op, leading))
        }
        Expr::OpArg(OpRef::Builtin(b)) => Ok(Expr::Builtin(b, args)),
        Expr::OpArg(OpRef::Local(id)) => Ok(Expr::CallLocal(id, args)),
        Expr::OpArg(OpRef::Lambda { params, body }) => {
            let defs = params
                .iter()
                .zip(args)
                .map(|(p, arg)| LetDef {
                    id: p.id,
                    name: "lambda",
                    params: Vec::new(),
                    body: arg,
                    function: None,
                })
                .collect();
            Ok(Expr::Let(defs, body))
        }
        _ => Err(LoadError::at("expected an operator", file.to_path_buf(), span)),
    }
}
