//! Checking a recorded trace against a spec, with spock's front end and engine.

use std::{fmt, path::Path};

use spock_engine::{
    State,
    trace::{Difference, Matched as Step, Options, Outcome, Select, Why},
};
use spock_ir::{Program, Ty, Type, TypeDefKind, Value};
use spock_syntax::Diagnostic;

use crate::Trace;

/// A trace that a behavior of the model matches.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Matched {
    /// The lines checked.
    pub lines: usize,
    /// The most states the run could have been in at one line: 1 when every line pins the
    /// state down, more when the trace leaves the state open.
    pub most: usize,
}

/// Why a trace doesn't check: no behavior of the model matches it, or the spec or the trace
/// has an error. It prints the reason, so a test that unwraps the check fails with it.
pub struct Rejected {
    /// The line, from 1, that no behavior explains, or that has an error.
    pub line: Option<u32>,
    message: String,
}

impl Rejected {
    fn error(message: String) -> Rejected {
        Rejected { line: None, message }
    }
}

impl fmt::Display for Rejected {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

impl fmt::Debug for Rejected {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "\n{}", self.message)
    }
}

impl std::error::Error for Rejected {}

/// Checks `trace` against the model `model` of the spec at `spec`, or its only model: `Ok`
/// if some behavior of the model matches every line.
pub fn check(
    spec: impl AsRef<Path>,
    model: Option<&str>,
    trace: &Trace,
) -> Result<Matched, Rejected> {
    let path = spec.as_ref().display().to_string();
    let source = std::fs::read_to_string(spec.as_ref())
        .map_err(|err| Rejected::error(format!("can't read {path}: {err}")))?;
    let program = spock_types::load_all(&path, &source, model)
        .map_err(|errors| Rejected::error(render(&errors, &path, &source)))?;
    let text = trace.text();
    let read = spock_types::trace(&program, "the trace", &text)
        .map_err(|errors| Rejected { line: None, message: render(&errors, "the trace", &text) })?;
    let report = spock_engine::validate(&program, &read, &Options::default());
    let line_of = |event: usize| read.events[event].line;
    let lines = trace.lines();
    match report.outcome {
        Outcome::Matches { .. } => Ok(Matched { lines: read.events.len(), most: report.most }),
        Outcome::Diverges { at, behavior, misses } => {
            let line = line_of(at);
            let mut message = format!(
                "no behavior of {} matches line {line} of the trace:\n  {}\n",
                program.model.name,
                lines[line as usize - 1]
            );
            let action = read.events[at].action.as_ref().map(|(a, _)| a.index());
            for miss in &misses {
                message.push_str(&why(&program, action, &miss.from, &miss.why));
                message.push('\n');
            }
            if !behavior.is_empty() {
                message.push_str(&format!(
                    "a behavior that matches lines 1 to {}:\n",
                    line_of(at - 1)
                ));
                message.push_str(&show_behavior(&program, &behavior, &line_of));
            }
            Err(Rejected { line: Some(line), message })
        }
        Outcome::Error { message, at, behavior, .. } => {
            let mut message = format!("the trace can't be checked: {message}\n");
            if !behavior.is_empty() {
                message.push_str("after:\n");
                message.push_str(&show_behavior(&program, &behavior, &line_of));
            }
            Err(Rejected { line: at.map(line_of), message })
        }
    }
}

fn render(errors: &[Diagnostic], path: &str, source: &str) -> String {
    let render = |d: &Diagnostic| match &d.file {
        Some(file) if file != path => format!("{file}: {}", d.message),
        _ => d.render(path, source),
    };
    errors.iter().map(render).collect::<Vec<_>>().join("\n")
}

fn show_behavior(program: &Program, behavior: &[Step], line_of: &dyn Fn(usize) -> u32) -> String {
    let mut out = String::new();
    for step in behavior {
        let at = match step.event {
            Some(event) => format!("line {}", line_of(event)),
            None => "hidden".to_owned(),
        };
        let state = show_state(program, &step.state.fields);
        match step.state.action {
            Some(_) => out
                .push_str(&format!("  {at:>8}  {} -> {state}\n", show_step(program, &step.state))),
            None => out.push_str(&format!("  {at:>8}  {state}\n")),
        }
    }
    out
}

fn show_state(program: &Program, fields: &[Value]) -> String {
    Value::Struct(program.state, fields.to_vec()).show(program)
}

/// A step's action and arguments: `State::incr(a)`.
fn show_step(program: &Program, state: &State) -> String {
    let Some(action) = state.action else { return "a stutter".to_owned() };
    let name = &program.actions[action.index()].name;
    if state.args.is_empty() {
        return name.clone();
    }
    let args: Vec<String> = state.args.iter().map(|a| a.show(program)).collect();
    format!("{name}({})", args.join(", "))
}

/// Why the step of the line, which names `action` or none, fails from `from`.
fn why(program: &Program, action: Option<usize>, from: &Option<State>, why: &Why) -> String {
    let name = action.map_or("a step", |a| program.actions[a].name.as_str());
    let from = match from {
        Some(state) => format!("from {}, ", show_state(program, &state.fields)),
        None => "of the initial states, ".to_owned(),
    };
    match why {
        Why::NotEnabled if action.is_none() => format!("{from}the model has none"),
        Why::NotEnabled => format!("{from}{name} isn't enabled"),
        Why::Arguments(lists) => {
            let lists: Vec<String> = lists
                .iter()
                .map(|args| {
                    format!(
                        "({})",
                        args.iter().map(|a| a.show(program)).collect::<Vec<_>>().join(", ")
                    )
                })
                .collect();
            format!("{from}{name} takes only other arguments: {}", lists.join(", "))
        }
        Why::Differs { step, differences } => {
            let what = match step {
                Some(state) if state.action.is_some() => show_step(program, state),
                Some(_) => "the closest".to_owned(),
                None => "staying put".to_owned(),
            };
            let differences: Vec<String> =
                differences.iter().map(|d| difference(program, d)).collect();
            format!("{from}{what} gives {}", differences.join("; "))
        }
    }
}

/// `x = 2, and the line says 1`.
fn difference(program: &Program, d: &Difference) -> String {
    let path = show_path(program, &d.path);
    match (&d.seen, &d.spec) {
        (Some(seen), Some(spec)) => {
            format!("{path} = {}, and the line says {}", spec.show(program), seen.show(program))
        }
        (Some(seen), None) => format!("no {path}, and the line says {}", seen.show(program)),
        (None, _) => format!("no {path}, and the line sees one"),
    }
}

/// A path into the state: `pc[a]`, `log[2].term`, `last.1`.
fn show_path(program: &Program, path: &[Select]) -> String {
    let fields = program.state_fields();
    let mut ty: Option<Ty> = None;
    let mut out = String::new();
    for select in path {
        match (select, ty) {
            (Select::Field(i), None) => {
                let field = &fields[*i as usize];
                out.push_str(&field.name);
                ty = Some(field.ty);
            }
            (Select::Field(i), Some(t)) => {
                let (name, next) = part(program, t, *i as usize);
                out.push('.');
                out.push_str(&name);
                ty = next;
            }
            (Select::Key(key), t) => {
                out.push_str(&format!("[{}]", key.show(program)));
                ty = t.and_then(|t| match program.ty(t) {
                    Type::Map(_, v) => Some(*v),
                    _ => None,
                });
            }
            (Select::Item(i), t) => {
                out.push_str(&format!("[{i}]"));
                ty = t.and_then(|t| match program.ty(t) {
                    Type::Seq(e) => Some(*e),
                    _ => None,
                });
            }
        }
    }
    out
}

/// The name and type of part `i` of a value of type `ty`: a struct's field or a tuple's
/// component.
fn part(program: &Program, ty: Ty, i: usize) -> (String, Option<Ty>) {
    match program.ty(ty) {
        Type::Tuple(tys) => (i.to_string(), tys.get(i).copied()),
        Type::Def(id) => match &program.def(*id).kind {
            TypeDefKind::Struct(fields) => (fields[i].name.clone(), Some(fields[i].ty)),
            _ => (i.to_string(), None),
        },
        _ => (i.to_string(), None),
    }
}
