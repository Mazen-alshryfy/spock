//! `spock import`: a TLA+ spec and its TLC configs as the modules of one `.spock` file
//! (RFD0003, `spock import`).
//!
//! The spec's module comes first, with one model per config. The modules it extends or
//! instantiates follow, found where TLC finds them. The standard modules spock builds in stay
//! names. Then the TypeOK rule turns the first invariant into declared types when that can't
//! change a verdict.

use std::{
    collections::{HashMap, HashSet},
    path::{Path, PathBuf},
};

use spock_syntax::{
    Config,
    ast::{DefinitionKind, Expr, ExprKind, LetItem, ModelDecl, Module, Name, Step, Unit, VarDecl},
    parse_config, parse_module,
    spock::print::type_printable,
};

use crate::{
    error::LoadError,
    ir::Builtin,
    lower::{is_proof_module, module_lines, standard_source},
};

type Result<T> = std::result::Result<T, LoadError>;

/// The modules of the `.spock` file that `spec` and `configs` import as, the spec's first.
pub fn import(spec: &Path, configs: &[PathBuf]) -> Result<Vec<Module>> {
    let mut root = parse_file(spec)?;
    for config in configs {
        let source = std::fs::read_to_string(config)
            .map_err(|err| LoadError::new(format!("{}: {err}", config.display())))?;
        let parsed = parse_config(&source)
            .map_err(|err| LoadError::at(err.message, config.clone(), err.span))?;
        root.units.push(Unit::Model(Box::new(ModelDecl {
            name: Name { text: model_name(config), span: root.name.span },
            config: parsed,
            span: root.name.span,
        })));
    }
    let dir = spec.parent().filter(|d| !d.as_os_str().is_empty()).unwrap_or(Path::new("."));
    let mut modules = vec![root];
    let mut known: HashSet<String> = HashSet::new();
    let mut next = 0;
    while next < modules.len() {
        let mut wanted = Vec::new();
        used_modules(&modules[next], &mut wanted);
        register(&modules[next], &mut known);
        for name in wanted {
            if known.contains(&name) || is_built_in(&name, dir) {
                continue;
            }
            let module = find(&name, dir, spec)?;
            register(&module, &mut known);
            modules.push(module);
        }
        next += 1;
    }
    declare_types(&mut modules);
    Ok(modules)
}

/// A model's name, from its config's file: `MCPaxos.cfg` is `MCPaxos`.
fn model_name(config: &Path) -> String {
    let stem = config.file_stem().and_then(|s| s.to_str()).unwrap_or("Model");
    let name: String =
        stem.chars().map(|c| if c.is_ascii_alphanumeric() { c } else { '_' }).collect();
    if name.bytes().any(|b| b.is_ascii_alphabetic()) { name } else { format!("Model{name}") }
}

fn parse_file(file: &Path) -> Result<Module> {
    let source = std::fs::read_to_string(file)
        .map_err(|err| LoadError::new(format!("{}: {err}", file.display())))?;
    parse_module(&source).map_err(|err| LoadError::at(err.message, file.to_path_buf(), err.span))
}

/// Whether spock supplies module `name`, so an import keeps only its name. The modules spock
/// builds in win over a file next to the spec, as they do when loading; TLC's TLA+ ones, such
/// as `Bags`, only when there is no such file.
fn is_built_in(name: &str, dir: &Path) -> bool {
    Builtin::standard_module(name).is_some()
        || is_proof_module(name)
        || (standard_source(name).is_some() && !dir.join(format!("{name}.tla")).exists())
}

/// Module `name`, where TLC finds it: next to the spec, then in the spec's own file.
fn find(name: &str, dir: &Path, spec: &Path) -> Result<Module> {
    let file = dir.join(format!("{name}.tla"));
    if file.exists() {
        return parse_file(&file);
    }
    let source = std::fs::read_to_string(spec)
        .map_err(|err| LoadError::new(format!("{}: {err}", spec.display())))?;
    let Some(lines) = module_lines(&source, name) else {
        return Err(LoadError::new(format!(
            "module {name} not found: it isn't next to the spec ({}) and spock doesn't build it in",
            file.display()
        )));
    };
    parse_module(&source[lines]).map_err(|err| {
        LoadError::new(format!("module {name} in {}: {}", spec.display(), err.message))
    })
}

/// Records `module` and the modules nested in it as found.
fn register(module: &Module, known: &mut HashSet<String>) {
    known.insert(module.name.text.clone());
    for unit in &module.units {
        if let Unit::Module(nested) = unit {
            register(nested, known);
        }
    }
}

/// The modules `module` extends or instantiates, nested modules and `LET`s included.
fn used_modules(module: &Module, out: &mut Vec<String>) {
    out.extend(module.extends.iter().map(|n| n.text.clone()));
    let in_expr = |expr: &Expr, out: &mut Vec<String>| {
        expr.walk(&mut |e| {
            if let ExprKind::Let(items, _) = &e.kind {
                for item in items {
                    if let LetItem::Definition(def) = item
                        && let DefinitionKind::Instance { instance, .. } = &def.kind
                    {
                        out.push(instance.module.text.clone());
                    }
                }
            }
        })
    };
    for unit in &module.units {
        match unit {
            Unit::Instance(instance) => out.push(instance.module.text.clone()),
            Unit::Definition(def) => {
                if let DefinitionKind::Instance { instance, .. } = &def.kind {
                    out.push(instance.module.text.clone());
                }
                def.walk(&mut |e| in_expr(e, out));
            }
            Unit::Assume { body, .. } | Unit::Theorem { body: Some(body), .. } => {
                in_expr(body, out)
            }
            Unit::Module(nested) => used_modules(nested, out),
            _ => {}
        }
    }
}

// ---- the TypeOK rule ----

/// Turns the first invariant of every model into declared types, when RFD0003's rule allows:
/// every model checks it first, it is the spec's own definition with no parameters, and its
/// body is a conjunction of `x \in T` and `x \subseteq T` about distinct variables of the spec,
/// with types that read no variable and print as types.
pub fn declare_types(modules: &mut [Module]) {
    let Some(types) = types_from_first_invariant(modules) else {
        return;
    };
    let (invariant, types) = types;
    let root = &mut modules[0];
    for unit in &mut root.units {
        match unit {
            Unit::Variables(decls) => {
                for decl in decls.iter_mut() {
                    if let Some(ty) = types.get(&decl.name.text) {
                        decl.ty = Some(ty.clone());
                    }
                }
            }
            Unit::Model(model) => {
                model.config.invariants.remove(0);
            }
            _ => {}
        }
    }
    if !is_used(modules, &invariant) {
        modules[0]
            .units
            .retain(|unit| !matches!(unit, Unit::Definition(def) if def.name.text == invariant));
    }
}

/// The invariant every model checks first, and the type of each variable it mentions, if the
/// rule applies.
fn types_from_first_invariant(modules: &[Module]) -> Option<(String, HashMap<String, Expr>)> {
    let root = &modules[0];
    let configs: Vec<&Config> = root
        .units
        .iter()
        .filter_map(|unit| match unit {
            Unit::Model(model) => Some(&model.config),
            _ => None,
        })
        .collect();
    let invariant = configs.first()?.invariants.first()?.text.clone();
    if !configs.iter().all(|c| c.invariants.first().is_some_and(|n| n.text == invariant)) {
        return None;
    }
    let body = root.units.iter().find_map(|unit| match unit {
        Unit::Definition(def) if def.name.text == invariant => match &def.kind {
            DefinitionKind::Operator { params, body } if params.is_empty() => Some(Some(body)),
            _ => Some(None),
        },
        _ => None,
    })??;
    let root_vars: HashSet<&str> = variables(root).map(|d| d.name.text.as_str()).collect();
    let reads = VariableReads::new(modules);
    let mut conjuncts = Vec::new();
    flatten_and(body, &mut conjuncts);
    let mut types = HashMap::new();
    for conjunct in conjuncts {
        let ExprKind::Op(op @ ("\\in" | "\\subseteq"), args) = &conjunct.kind else {
            return None;
        };
        let ExprKind::Name(var, var_args) = &args[0].kind else {
            return None;
        };
        if !var_args.is_empty() || !root_vars.contains(var.text.as_str()) {
            return None;
        }
        let ty = if *op == "\\in" {
            args[1].clone()
        } else {
            Expr::new(ExprKind::Op("SUBSET", vec![args[1].clone()]), args[1].span)
        };
        if !type_printable(&ty) || reads.reads_variables(&args[1]) {
            return None;
        }
        if types.insert(var.text.clone(), ty).is_some() {
            return None;
        }
    }
    Some((invariant, types))
}

fn variables(module: &Module) -> impl Iterator<Item = &VarDecl> {
    module.units.iter().flat_map(|unit| match unit {
        Unit::Variables(decls) => decls.as_slice(),
        _ => &[],
    })
}

fn flatten_and<'e>(expr: &'e Expr, out: &mut Vec<&'e Expr>) {
    match &expr.kind {
        ExprKind::And(items) => items.iter().for_each(|item| flatten_and(item, out)),
        _ => out.push(expr),
    }
}

/// Whether an expression may read a variable, through the definitions of any module of the
/// import. It errs on the side of yes: a name that some module declares as a variable, or
/// defines with a body that may read one, reads one, as does any `M!Op`.
struct VariableReads<'m> {
    variables: HashSet<&'m str>,
    definitions: HashMap<&'m str, Vec<&'m spock_syntax::ast::Definition>>,
}

impl<'m> VariableReads<'m> {
    fn new(modules: &'m [Module]) -> Self {
        let mut reads = VariableReads { variables: HashSet::new(), definitions: HashMap::new() };
        for module in modules {
            reads.add(module);
        }
        reads
    }

    fn add(&mut self, module: &'m Module) {
        for unit in &module.units {
            match unit {
                Unit::Variables(decls) => {
                    self.variables.extend(decls.iter().map(|d| d.name.text.as_str()))
                }
                Unit::Definition(def) => {
                    self.definitions.entry(def.name.text.as_str()).or_default().push(def)
                }
                Unit::Module(nested) => self.add(nested),
                _ => {}
            }
        }
    }

    fn reads_variables(&self, expr: &Expr) -> bool {
        let mut seen = HashSet::new();
        self.reads(expr, &mut seen)
    }

    fn reads<'a>(&'a self, expr: &Expr, seen: &mut HashSet<&'a str>) -> bool {
        let mut names: Vec<String> = Vec::new();
        let mut qualified = false;
        expr.walk(&mut |e| match &e.kind {
            ExprKind::Name(name, _) => names.push(name.text.clone()),
            ExprKind::Op(op, _) => names.push((*op).to_string()),
            ExprKind::Qualified(_) | ExprKind::Prime(_) => qualified = true,
            _ => {}
        });
        if qualified {
            return true;
        }
        for name in names {
            if self.variables.contains(name.as_str()) {
                return true;
            }
            let Some((key, defs)) = self.definitions.get_key_value(name.as_str()) else {
                continue;
            };
            if !seen.insert(key) {
                continue;
            }
            for def in defs {
                let mut reads = false;
                def.walk(&mut |e| reads |= self.reads(e, seen));
                if reads || matches!(def.kind, DefinitionKind::Instance { .. }) {
                    return true;
                }
            }
        }
        false
    }
}

/// Whether anything in the import names `name`: a definition, an assumption, a theorem, or a
/// model.
fn is_used(modules: &[Module], name: &str) -> bool {
    let mut used = false;
    let mut in_expr = |expr: &Expr| {
        expr.walk(&mut |e| match &e.kind {
            ExprKind::Name(n, _) => used |= n.text == name,
            ExprKind::Qualified(steps) => {
                used |= steps.iter().any(|s| matches!(s, Step::Name(n, _) if n.text == name))
            }
            _ => {}
        })
    };
    let mut configs = Vec::new();
    for module in modules {
        visit_units(module, &mut |unit| match unit {
            Unit::Definition(def) if def.name.text != name => def.walk(&mut |e| in_expr(e)),
            Unit::Assume { body, .. } | Unit::Theorem { body: Some(body), .. } => in_expr(body),
            Unit::Model(model) => configs.push(model.config.clone()),
            _ => {}
        });
    }
    used || configs.iter().any(|config| config_names(config).any(|n| n == name))
}

fn visit_units(module: &Module, f: &mut dyn FnMut(&Unit)) {
    for unit in &module.units {
        f(unit);
        if let Unit::Module(nested) = unit {
            visit_units(nested, f);
        }
    }
}

/// Every name a config uses.
fn config_names(config: &Config) -> impl Iterator<Item = &str> {
    let lists = [
        &config.invariants,
        &config.properties,
        &config.constraints,
        &config.action_constraints,
        &config.postconditions,
    ];
    let singles = [
        &config.init,
        &config.next,
        &config.specification,
        &config.symmetry,
        &config.view,
        &config.alias,
    ];
    let substitutions = config.constants.iter().filter_map(|binding| match &binding.rhs {
        spock_syntax::ConstantRhs::Substitution(with) => Some(with.text.as_str()),
        spock_syntax::ConstantRhs::Value { .. } => None,
    });
    lists
        .into_iter()
        .flatten()
        .chain(singles.into_iter().flatten())
        .map(|n| n.text.as_str())
        .chain(substitutions)
        .collect::<Vec<_>>()
        .into_iter()
}
