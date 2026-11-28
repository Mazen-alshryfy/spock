//! A spec and its model, loaded: what to check, as IR the interpreter runs.

use std::{
    collections::HashMap,
    path::{Path, PathBuf},
};

use spock_syntax::{
    CfgValue, Config, ConstantRhs, Span,
    ast::{self, ExprKind, Name, Unit},
    parse_config, parse_spock,
    spock::print_spock_type,
};

use crate::{
    env::{Cx, Env, Slot},
    error::LoadError,
    eval::Interp,
    ir::*,
    level,
    lower::{Binding, Loader, ROOT},
    value::{Perm, Value, intern},
};

type Result<T> = std::result::Result<T, LoadError>;

/// A formula the model checks, with the environment it is evaluated in.
pub struct Check {
    pub name: String,
    pub expr: &'static Expr,
    pub env: Env,
}

/// A loaded model: the spec's IR and what the config asks to check.
pub struct Model {
    pub interp: Interp,
    /// The conjuncts of the initial predicate.
    pub init: Vec<(&'static Expr, Env)>,
    /// The next-state relation. `None` when the config names no behavior at all.
    pub next: Option<(&'static Expr, Env)>,
    /// Checked on every state found: the config's invariants, and properties `[]P`.
    pub invariants: Vec<Check>,
    /// The state predicates of properties, checked on initial states.
    pub implied_inits: Vec<Check>,
    /// Properties `[][A]_v`, checked on every step.
    pub implied_actions: Vec<Check>,
    pub constraints: Vec<Check>,
    pub action_constraints: Vec<Check>,
    pub assumptions: Vec<Check>,
    pub check_deadlock: bool,
    /// The parts of properties spock doesn't check yet: liveness.
    pub unchecked: Vec<String>,
    /// The group the SYMMETRY set generates, without the identity. States one of these
    /// permutations relates are found once, as TLC finds them (`TLCStateMut.fingerPrint`).
    pub symmetry: Vec<Perm>,
    /// The VIEW: states with the same value of it are found once.
    pub view: Option<Check>,
}

enum Behavior {
    None,
    Spec(Expr),
    InitNext(Expr, Expr),
}

/// The lowered roots of a model, leaked with its program.
struct Roots {
    behavior: Behavior,
    invariants: Vec<(String, Expr)>,
    properties: Vec<(String, Expr)>,
    constraints: Vec<(String, Expr)>,
    action_constraints: Vec<(String, Expr)>,
    assumptions: Vec<(String, Expr)>,
    symmetry: Option<(String, Expr)>,
    view: Option<(String, Expr)>,
}

fn cfg_value(value: &CfgValue) -> Value {
    match value {
        CfgValue::Number(n) => Value::Int(*n),
        CfgValue::String(s) => Value::str(s),
        CfgValue::Bool(b) => Value::Bool(*b),
        CfgValue::ModelValue(name) => Value::Model(intern(name)),
        CfgValue::Set(items) => Value::set(items.iter().map(cfg_value).collect()),
    }
}

impl Model {
    /// Loads `spec` with the config `cfg`, or the `.cfg` next to it.
    pub fn load_files(spec: &Path, cfg: Option<&Path>) -> Result<Model> {
        let cfg: PathBuf = cfg.map(Path::to_path_buf).unwrap_or_else(|| spec.with_extension("cfg"));
        let source = std::fs::read_to_string(&cfg)
            .map_err(|err| LoadError::new(format!("{}: {err}", cfg.display())))?;
        let config = parse_config(&source)
            .map_err(|err| LoadError::at(err.message, cfg.clone(), err.span))?;
        Model::load(spec, &config)
    }

    /// The names of the models a `.spock` file declares, in order.
    pub fn spock_models(spec: &Path) -> Result<Vec<String>> {
        Ok(Self::spock_configs(spec)?.into_iter().map(|(name, _)| name).collect())
    }

    fn spock_configs(spec: &Path) -> Result<Vec<(String, Config)>> {
        let source = std::fs::read_to_string(spec)
            .map_err(|err| LoadError::new(format!("{}: {err}", spec.display())))?;
        let modules = parse_spock(&source)
            .map_err(|err| LoadError::at(err.message, spec.to_path_buf(), err.span))?;
        Ok(modules[0]
            .units
            .iter()
            .filter_map(|unit| match unit {
                Unit::Model(model) => Some((model.name.text.clone(), model.config.clone())),
                _ => None,
            })
            .collect())
    }

    /// Loads a `.spock` spec with one of its models: `model`, or the only one it has.
    pub fn load_spock(spec: &Path, model: Option<&str>) -> Result<Model> {
        let mut configs = Self::spock_configs(spec)?;
        let names = || configs.iter().map(|(n, _)| n.as_str()).collect::<Vec<_>>().join(", ");
        let index = match model {
            Some(model) => configs.iter().position(|(name, _)| name == model).ok_or_else(|| {
                LoadError::new(format!(
                    "{} has no model {model}; its models: {}",
                    spec.display(),
                    names()
                ))
            })?,
            None if configs.len() == 1 => 0,
            None if configs.is_empty() => {
                return Err(LoadError::new(format!("{} declares no model", spec.display())));
            }
            None => {
                return Err(LoadError::new(format!(
                    "{} declares several models ({}); choose one with --model",
                    spec.display(),
                    names()
                )));
            }
        };
        let (_, config) = configs.swap_remove(index);
        Model::load(spec, &config)
    }

    pub fn load(spec: &Path, config: &Config) -> Result<Model> {
        if !config.experimental.is_empty() || !config.postconditions.is_empty() {
            return Err(LoadError::unsupported("TLC's experimental sections and POSTCONDITION"));
        }
        let mut bindings = HashMap::new();
        let mut module_bindings = Vec::new();
        for constant in &config.constants {
            let name = &constant.name.text;
            if !constant.instances.is_empty() {
                return Err(LoadError::unsupported(format!("binding {name} inside an instance")));
            }
            let binding = match &constant.rhs {
                ConstantRhs::Value { args, value } if args.is_empty() => {
                    Binding::Value(cfg_value(value))
                }
                ConstantRhs::Value { .. } => {
                    return Err(LoadError::unsupported(format!(
                        "constant operator {name} given point by point"
                    )));
                }
                ConstantRhs::Substitution(with) => Binding::Substitution(with.text.clone()),
            };
            match &constant.module {
                Some(module) => module_bindings.push((module.text.clone(), name.clone(), binding)),
                None => {
                    bindings.insert(name.clone(), binding);
                }
            }
        }

        let dir = spec.parent().filter(|d| !d.as_os_str().is_empty()).unwrap_or(Path::new("."));
        let mut loader = Loader::new(dir, bindings);
        loader.load_root(spec)?;
        loader.apply_overrides(&module_bindings)?;

        let behavior = match (&config.specification, &config.init, &config.next) {
            (Some(spec), _, _) => Behavior::Spec(loader.call_root(&spec.text)?),
            (None, Some(init), Some(next)) => {
                Behavior::InitNext(loader.call_root(&init.text)?, loader.call_root(&next.text)?)
            }
            (None, Some(_), None) => {
                return Err(LoadError::new("the config names INIT but no NEXT"));
            }
            (None, None, Some(_)) => {
                return Err(LoadError::new("the config names NEXT but no INIT"));
            }
            (None, None, None) => Behavior::None,
        };
        let named = |loader: &mut Loader, names: &[Name]| -> Result<Vec<(String, Expr)>> {
            names
                .iter()
                .map(|name| Ok((name.text.clone(), loader.call_root(&name.text)?)))
                .collect()
        };
        // Declared types come first: `var x: T` checks `x \in T` before the model's invariants
        // (RFD0003, Types).
        let mut invariants = Vec::new();
        let typed: Vec<_> = loader
            .root_modules()
            .iter()
            .flat_map(|loaded| {
                loaded
                    .module
                    .units
                    .iter()
                    .filter_map(|unit| match unit {
                        Unit::Variables(decls) => Some(decls),
                        _ => None,
                    })
                    .flatten()
                    .filter_map(|decl| {
                        Some((decl.name.clone(), decl.ty.clone()?, loaded.file.clone()))
                    })
                    .collect::<Vec<_>>()
            })
            .collect();
        for (var, ty, file) in typed {
            let name = format!("{}: {}", var.text, print_spock_type(&ty));
            let span = Span { start: var.span.start, end: ty.span.end };
            let var_expr = ast::Expr::new(ExprKind::Name(var, Vec::new()), span);
            let member = ast::Expr::new(ExprKind::Op("\\in", vec![var_expr, ty]), span);
            invariants.push((name, loader.lower_in(&member, ROOT, &file)?));
        }
        invariants.extend(named(&mut loader, &config.invariants)?);
        let properties = named(&mut loader, &config.properties)?;
        let constraints = named(&mut loader, &config.constraints)?;
        let action_constraints = named(&mut loader, &config.action_constraints)?;
        let symmetry = named(&mut loader, config.symmetry.as_slice())?.pop();
        let view = named(&mut loader, config.view.as_slice())?.pop();
        let mut assumptions = Vec::new();
        let roots: Vec<_> = loader
            .assumptions
            .iter()
            .filter(|a| a.table == ROOT)
            .map(|a| (a.name.clone(), a.body.clone(), a.file.clone()))
            .collect();
        for (i, (name, body, file)) in roots.into_iter().enumerate() {
            let name = name.unwrap_or_else(|| format!("ASSUME #{}", i + 1));
            assumptions.push((name, loader.lower_in(&body, ROOT, &file)?));
        }
        loader.finish()?;

        let program: &'static Program = Box::leak(Box::new(loader.program()));
        let roots: &'static Roots = Box::leak(Box::new(Roots {
            behavior,
            invariants,
            properties,
            constraints,
            action_constraints,
            assumptions,
            symmetry,
            view,
        }));
        let interp = Interp::new(program);
        let temporal = level::temporal_ops(program);
        let checks = |list: &'static [(String, Expr)]| -> Vec<Check> {
            list.iter()
                .map(|(name, expr)| Check { name: name.clone(), expr, env: Env::default() })
                .collect()
        };

        let mut split =
            Split { interp: &interp, temporal: &temporal, init: Vec::new(), next: None };
        match &roots.behavior {
            Behavior::None => {}
            Behavior::Spec(spec) => {
                split.conjunct(spec, &Env::default())?;
                if split.next.is_none() {
                    return Err(LoadError::new(
                        "the specification has no next-state relation [][Next]_vars",
                    ));
                }
            }
            Behavior::InitNext(init, next) => {
                split.init.push((init, Env::default()));
                split.next = Some((next, Env::default()));
            }
        }
        let (init, next) = (split.init, split.next);

        let mut properties =
            Properties { interp: Some(&interp), temporal: &temporal, ..Properties::default() };
        for (name, expr) in &roots.properties {
            properties.property(name, expr, &Env::default())?;
        }
        let mut invariants = checks(&roots.invariants);
        invariants.extend(properties.invariants);
        Ok(Model {
            init,
            next,
            invariants,
            implied_inits: properties.inits,
            implied_actions: properties.actions,
            constraints: checks(&roots.constraints),
            action_constraints: checks(&roots.action_constraints),
            assumptions: checks(&roots.assumptions),
            check_deadlock: config.check_deadlock.unwrap_or(true),
            unchecked: properties.unchecked,
            symmetry: match &roots.symmetry {
                Some((name, expr)) => symmetry_group(&interp, name, expr)?,
                None => Vec::new(),
            },
            view: roots.view.as_ref().map(|(name, expr)| Check {
                name: name.clone(),
                expr,
                env: Env::default(),
            }),
            interp,
        })
    }

    pub fn vars(&self) -> &[crate::value::Str] {
        &self.interp.program.vars
    }
}

/// The group a SYMMETRY set generates, as TLC computes it (`MVPerms.permutationSubgroup`):
/// the set's permutations of model values, closed under composition, without the identity.
fn symmetry_group(interp: &Interp, name: &str, expr: &'static Expr) -> Result<Vec<Perm>> {
    let err = |what: String| LoadError::new(format!("the symmetry set {name} {what}"));
    let set = interp
        .eval(expr, &Env::default(), Cx::CONSTANT)
        .map_err(|e| err(format!("can't be computed: {e}")))?;
    let elements = set.elements().map_err(|_| err("isn't a set".into()))?;
    let mut generators = Vec::new();
    for f in elements.iter() {
        let pairs = f.pairs().map_err(|_| err(format!("has {f}, which isn't a function")))?;
        let mut moves = Vec::with_capacity(pairs.len());
        for (k, v) in pairs {
            match (k, v) {
                (Value::Model(a), Value::Model(b)) => moves.push((a, b)),
                _ => return Err(err(format!("has {f}, which maps more than model values"))),
            }
        }
        let perm =
            Perm::new(moves).ok_or_else(|| err(format!("has {f}, which isn't one-to-one")))?;
        if !perm.is_identity() && !generators.contains(&perm) {
            generators.push(perm);
        }
    }
    let mut group = generators.clone();
    let mut seen: std::collections::HashSet<Perm> = group.iter().cloned().collect();
    let mut start = 0;
    loop {
        let end = group.len();
        for g in &generators {
            for i in start..end {
                let p = g.compose(&group[i]);
                if !p.is_identity() && seen.insert(p.clone()) {
                    group.push(p);
                }
            }
        }
        if group.len() == end {
            return Ok(group);
        }
        start = end;
    }
}

/// Follows `e` through definitions and parameters: what it stands for, and where.
fn unfold(interp: &Interp, e: &'static Expr, env: &Env) -> Result<(&'static Expr, Env)> {
    match e {
        Expr::Call(op, args) if matches!(interp.program.ops[*op].kind, OpKind::Operator) => {
            let callee = interp.callee_env(*op, args, env)?;
            unfold(interp, &interp.program.ops[*op].body, &callee)
        }
        Expr::Local(id) => match env.get(*id) {
            Some(Slot::Thunk(t)) => unfold(interp, t.expr, &t.env.clone()),
            _ => Ok((e, env.clone())),
        },
        Expr::Let(defs, body) => unfold(interp, body, &interp.bind_let(defs, env)),
        _ => Ok((e, env.clone())),
    }
}

/// A `SPECIFICATION`, split as TLC splits it: state predicates are the initial predicate,
/// `[][A]_v` is the next-state relation, and fairness only matters for liveness.
struct Split<'a> {
    interp: &'a Interp,
    temporal: &'a [bool],
    init: Vec<(&'static Expr, Env)>,
    next: Option<(&'static Expr, Env)>,
}

impl Split<'_> {
    fn conjunct(&mut self, e: &'static Expr, env: &Env) -> Result<()> {
        if !level::is_temporal(e, self.temporal) {
            self.init.push((e, env.clone()));
            return Ok(());
        }
        let (e, env) = unfold(self.interp, e, env)?;
        match e {
            Expr::And(items) => items.iter().try_for_each(|item| self.conjunct(item, &env)),
            Expr::Temporal(TemporalKind::Always, args) => {
                match unfold(self.interp, &args[0], &env)? {
                    (Expr::BoxAction(action, _), env) if self.next.is_none() => {
                        self.next = Some((action, env));
                        Ok(())
                    }
                    (Expr::BoxAction(..), _) => {
                        Err(LoadError::unsupported("a specification with two next-state relations"))
                    }
                    _ => Err(LoadError::unsupported("a conjunct []P in the specification")),
                }
            }
            // Fairness: spock doesn't check liveness yet, and safety doesn't depend on it.
            Expr::Temporal(..) | Expr::Forall(..) => Ok(()),
            _ => Err(LoadError::unsupported(
                "a temporal formula in the specification spock can't split",
            )),
        }
    }
}

/// Properties, sorted as TLC sorts them (`SpecProcessor.processConfigProps`).
#[derive(Default)]
struct Properties<'a> {
    interp: Option<&'a Interp>,
    temporal: &'a [bool],
    inits: Vec<Check>,
    invariants: Vec<Check>,
    actions: Vec<Check>,
    unchecked: Vec<String>,
}

impl Properties<'_> {
    fn property(&mut self, name: &str, e: &'static Expr, env: &Env) -> Result<()> {
        let check = |expr, env: &Env| Check { name: name.to_string(), expr, env: env.clone() };
        if !level::is_temporal(e, self.temporal) {
            self.inits.push(check(e, env));
            return Ok(());
        }
        let interp = self.interp.expect("set by Model::load");
        let (e, env) = unfold(interp, e, env)?;
        match e {
            Expr::And(items) => items.iter().try_for_each(|item| self.property(name, item, &env)),
            Expr::Temporal(TemporalKind::Always, args)
                if !level::is_temporal(&args[0], self.temporal) =>
            {
                match unfold(interp, &args[0], &env)? {
                    (Expr::BoxAction(..), _) => self.actions.push(check(&args[0], &env)),
                    _ => self.invariants.push(check(&args[0], &env)),
                }
                Ok(())
            }
            _ => {
                self.unchecked.push(name.to_string());
                Ok(())
            }
        }
    }
}
