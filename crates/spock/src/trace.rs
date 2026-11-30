//! `spock trace`: a trace of a system's run, checked against a model (RFD0008), and what the
//! check found, for people or as RFD0003's JSON report.

use std::process::ExitCode;

use spock_engine::{
    State, Value,
    trace::{Difference, Matched, Miss, Options, Outcome, Report, Why},
};
use spock_ir::{Program, Seen, Trace};
use spock_syntax::{Diagnostic, Span};

use crate::{Files, SPEC_ERROR, in_color, json, load, location, show};

/// The exit code for a trace that no behavior of the model matches.
const DIVERGES: u8 = 14;

#[derive(clap::Args)]
pub struct TraceArgs {
    /// The `.spock` file.
    spec: String,
    /// The trace: JSON lines, or a behavior as `spock check` prints one.
    trace: String,
    /// The model to check the trace against, which a file with one model needn't name.
    #[arg(long, value_name = "NAME")]
    model: Option<String>,
    /// Stop with an error when the run could be in more than N states at one of the trace's
    /// [default: 1000000].
    #[arg(long, value_name = "N", value_parser = clap::value_parser!(u64).range(1..))]
    max_states: Option<u64>,
    /// Print the report as JSON (RFD0003).
    #[arg(long)]
    json: bool,
}

pub fn run(args: TraceArgs) -> ExitCode {
    let (spec, model, path) = (args.spec.as_str(), args.model.as_deref(), args.trace.as_str());
    let cannot = |message: &str, location: Option<json::Location>, text: &str| {
        if args.json {
            println!("{}", json::trace_error(spec, model, path, message, location));
        }
        eprint!("{text}");
        ExitCode::from(SPEC_ERROR)
    };
    let (source, program) = match load(spec, model) {
        Ok(loaded) => loaded,
        Err(not) => return cannot(&not.message, not.location, &not.text),
    };
    let text = match std::fs::read_to_string(path) {
        Ok(text) => text,
        Err(err) => return cannot(&err.to_string(), None, &format!("{path}: {err}\n")),
    };
    let trace = match spock_types::trace(&program, path, &text) {
        Ok(trace) => trace,
        Err(diagnostics) => {
            let color = in_color(&std::io::stderr());
            let rendered: Vec<String> = diagnostics
                .iter()
                .map(|d| if color { d.render_in_color(path, &text) } else { d.render(path, &text) })
                .collect();
            let mut out = rendered.join("\n");
            if diagnostics.len() > 1 {
                out += &format!("\n{} errors\n", diagnostics.len());
            }
            let first = &diagnostics[0];
            return cannot(&first.message, Some(location(path, &text, first.span)), &out);
        }
    };
    let defaults = Options::default();
    let options =
        Options { max_states: args.max_states.map_or(defaults.max_states, |n| n as usize) };
    let report = spock_engine::validate(&program, &trace, &options);
    let color = in_color(&std::io::stdout());
    let files = Files { spec, source: &source, program: &program, color };
    let run = Run { files: &files, path, text: &text, trace: &trace };
    if args.json {
        let location = match &report.outcome {
            Outcome::Error { span: Some(span), .. } => files.location(*span),
            Outcome::Error { span: None, at: Some(at), .. } => {
                Some(location(path, &text, run.line_span(*at)))
            }
            _ => None,
        };
        let lines: Vec<u32> = trace.events.iter().map(|e| e.line).collect();
        println!("{}", json::trace_report(spec, path, &program, &lines, &report, location));
    } else {
        print!("{}", run.report(&report));
    }
    ExitCode::from(match report.outcome {
        Outcome::Matches { .. } => 0,
        Outcome::Diverges { .. } => DIVERGES,
        Outcome::Error { .. } => SPEC_ERROR,
    })
}

/// A trace being checked, and the files it is checked against.
struct Run<'a> {
    files: &'a Files<'a>,
    path: &'a str,
    text: &'a str,
    trace: &'a Trace,
}

impl Run<'_> {
    fn program(&self) -> &Program {
        self.files.program
    }

    /// The line of the trace where its state `event` starts.
    fn line(&self, event: usize) -> u32 {
        self.trace.events[event].line
    }

    /// The text of that line, without its indentation.
    fn line_span(&self, event: usize) -> Span {
        let n = self.line(event) as usize;
        let mut at = 0;
        for (i, line) in self.text.split_inclusive('\n').enumerate() {
            if i + 1 == n {
                let body = line.trim_end();
                let indent = body.len() - body.trim_start().len();
                return Span::new(at + indent, at + body.len());
            }
            at += line.len();
        }
        Span::new(at, at)
    }

    /// `error: {message}`, at the trace's state `event`.
    fn error_at(&self, event: usize, message: String) -> String {
        let diagnostic = Diagnostic::new(self.line_span(event), message);
        match self.files.color {
            true => diagnostic.render_in_color(self.path, self.text),
            false => diagnostic.render(self.path, self.text),
        }
    }

    /// The report for people.
    fn report(&self, report: &Report) -> String {
        let program = self.program();
        let model = &program.model.name;
        let mut out = match &report.outcome {
            Outcome::Matches { .. } => String::new(),
            Outcome::Diverges { at, behavior, misses } => {
                let line = self.line(*at);
                let message =
                    format!("no behavior of {model} matches line {line} of {}", self.path);
                self.error_at(*at, message)
                    + &self.misses(*at, behavior, misses)
                    + &self.behavior(behavior)
            }
            Outcome::Error { message, span, at, behavior } => {
                let error = match (span, at) {
                    (Some(_), Some(at)) => {
                        let line = self.line(*at);
                        self.files.error(message.clone(), *span)
                            + &format!("while matching line {line} of {}\n", self.path)
                    }
                    (None, Some(at)) => self.error_at(*at, message.clone()),
                    (_, None) => self.files.error(message.clone(), *span),
                };
                error + &self.behavior(behavior)
            }
        };
        out += &self.summary(report);
        out
    }

    /// `two: ok, a behavior matches all 3 states of run.jsonl (..)`.
    fn summary(&self, report: &Report) -> String {
        let model = &self.program().model.name;
        let total = self.trace.events.len();
        let states = |n: usize| if n == 1 { "1 state".to_owned() } else { format!("{n} states") };
        let matched = match (&report.outcome, report.matched) {
            (Outcome::Matches { .. }, _) => format!("ok, a behavior matches all {}", states(total)),
            (_, 0) => format!("no behavior matches the first of {}", states(total)),
            (_, n) => format!("a behavior matches {n} of {}", states(total)),
        };
        let most = match report.most {
            1 => "1 candidate state".to_owned(),
            n => format!("{} candidate states", show::count(n as u64)),
        };
        format!(
            "{model}: {matched} of {} (at most {most}, {} generated in {})\n",
            self.path,
            show::count(report.generated),
            show::seconds(report.elapsed)
        )
    }

    /// The behavior that matches the trace up to where it stopped, each state noted with the
    /// line it matches, or as hidden.
    fn behavior(&self, behavior: &[Matched]) -> String {
        let lines: Vec<u32> =
            behavior.iter().filter_map(|m| m.event).map(|e| self.line(e)).collect();
        let (Some(first), Some(last)) = (lines.first(), lines.last()) else {
            return String::new();
        };
        let lines = if first == last {
            format!("line {first}")
        } else {
            format!("lines {first} to {last}")
        };
        let states = if behavior.len() == 1 {
            "1 state".to_owned()
        } else {
            format!("{} states", behavior.len())
        };
        let trace: Vec<State> = behavior.iter().map(|m| m.state.clone()).collect();
        let note = |i: usize| match behavior[i].event {
            Some(event) => Some(format!("line {}", self.line(event))),
            None => Some("hidden".to_owned()),
        };
        format!(
            "a behavior that matches {lines}, {states}:\n{}",
            show::noted(self.program(), &trace, note)
        )
    }

    /// Why the state `at` of the trace fails from the states the run could be in before it.
    fn misses(&self, at: usize, behavior: &[Matched], misses: &[Miss]) -> String {
        let mut out = String::new();
        if let [miss] = misses {
            for line in self.why(at, miss) {
                out += &format!("{line}\n");
            }
            return out;
        }
        out +=
            &format!("why, from {} of the states the run could be in before it:\n", misses.len());
        let last = behavior.last().map(|m| &m.state.fields);
        for miss in misses {
            let from = match &miss.from {
                Some(from) if Some(&from.fields) == last => {
                    "the last state of the behavior below".to_owned()
                }
                Some(from) => show::value(
                    self.program(),
                    &Value::Struct(self.program().state, from.fields.clone()),
                ),
                None => "the start".to_owned(),
            };
            let mut lines = self.why(at, miss).into_iter();
            out += &format!("- from {from}: {}\n", lines.next().unwrap_or_default());
            for line in lines {
                out += &format!("  {line}\n");
            }
        }
        out
    }

    /// Why the trace's state `at` fails after `miss.from`, in lines.
    fn why(&self, at: usize, miss: &Miss) -> Vec<String> {
        let program = self.program();
        let event = &self.trace.events[at];
        let name = |id: spock_ir::ActionId| program.actions[id.index()].name.clone();
        match &miss.why {
            Why::NotEnabled => match (&miss.from, &event.action) {
                (None, _) => vec!["the model has no initial state".to_owned()],
                (Some(_), Some((id, args))) => {
                    let args: Vec<String> = args.iter().map(|a| seen(program, a)).collect();
                    let call = if args.is_empty() {
                        name(*id)
                    } else {
                        format!("{}({})", name(*id), args.join(", "))
                    };
                    vec![format!("the spec's {call} isn't enabled")]
                }
                (Some(_), None) => vec!["no step of next is enabled".to_owned()],
            },
            Why::Arguments(lists) => {
                let action = event.action.as_ref().map_or_else(String::new, |(id, _)| name(*id));
                let calls: Vec<String> =
                    lists.iter().map(|args| show::call(program, &action, args)).collect();
                vec![format!("the spec takes {action} here only as {}", or_list(&calls))]
            }
            Why::Differs { step, differences } => {
                let subject = match (step, &event.action) {
                    (None, _) => "the closest step is a stutter, which".to_owned(),
                    (Some(State { action: None, .. }), _) => {
                        format!("the spec's {}", name(program.model.init))
                    }
                    (Some(State { action: Some(id), args, .. }), Some(_)) => {
                        format!("the spec's {}", show::call(program, &name(*id), args))
                    }
                    (Some(State { action: Some(id), args, .. }), None) => {
                        format!("the closest step, {},", show::call(program, &name(*id), args))
                    }
                };
                let verb = if step.is_none() { "keeps" } else { "gives" };
                match differences.as_slice() {
                    [Difference { path, seen: Some(seen), spec: Some(spec) }] => {
                        let path = show::path(program, path);
                        vec![format!(
                            "{subject} {verb} {path} = {}, and the line says {path} = {}",
                            show::value(program, spec),
                            show::value(program, seen)
                        )]
                    }
                    _ => {
                        let mut lines = vec![format!("{subject} differs from the line:")];
                        lines.extend(
                            differences.iter().map(|d| format!("  {}", self.difference(d))),
                        );
                        lines
                    }
                }
            }
        }
    }

    /// `pc[a]: the line says Done, the spec gives Write`.
    fn difference(&self, d: &Difference) -> String {
        let program = self.program();
        let path = show::path(program, &d.path);
        match (&d.seen, &d.spec) {
            (Some(seen), Some(spec)) => format!(
                "{path}: the line says {}, the spec gives {}",
                show::value(program, seen),
                show::value(program, spec)
            ),
            (Some(seen), None) => format!(
                "{path}: the line says {}, and the spec has nothing there",
                show::value(program, seen)
            ),
            (None, Some(spec)) => {
                format!("{path}: the spec gives {}", show::value(program, spec))
            }
            (None, None) => {
                format!("{path}: the line sees parts of it, and the spec has nothing there")
            }
        }
    }
}

/// What a trace saw of an argument, as it would write it: `_` for what it doesn't know.
fn seen(program: &Program, seen: &Seen) -> String {
    match seen {
        Seen::Unknown => "_".to_owned(),
        Seen::Is(value) => show::value(program, value),
        Seen::Fields(parts) => {
            let parts: Vec<String> = parts.iter().map(|p| self::seen(program, p)).collect();
            format!("({})", parts.join(", "))
        }
        Seen::Keys(_) => "{..}".to_owned(),
        Seen::Items(_) => "[..]".to_owned(),
    }
}

/// `a`, `a or b`, `a, b or c`.
fn or_list(items: &[String]) -> String {
    match items {
        [] => String::new(),
        [one] => one.clone(),
        [init @ .., last] => format!("{} or {last}", init.join(", ")),
    }
}
