//! The `spock` command.
//!
//! `spock check X.spock [--model NAME] [--workers N] [--max-distinct N] [--json]` checks a model
//! of a `.spock` file with the compiled engine (RFD0001, RFD0004), and prints what it found:
//! for people, or as RFD0003's JSON report. `--ir` prints the model's IR instead, for working on
//! the engine. The exit codes are TLC's: 0 when nothing is violated, 11 a deadlock, 12 an
//! invariant, 13 a property, 150 an error in the spec.
//!
//! A check is answered from the cache when the same build checked the same model with the same
//! options before (RFD0002): the output and exit code are the same, and a line on stderr says
//! so. `--no-cache` checks without it, and `--cache-dir DIR` (or `SPOCK_CACHE_DIR`) moves
//! it from the user's cache directory.

mod json;
mod show;

use std::{path::PathBuf, process::ExitCode};

use spock_check::Cache;
use spock_engine::{Options, Outcome, Report};
use spock_ir::Program;
use spock_syntax::{Diagnostic, Span, line_col};

const USAGE: &str = "usage:
  spock check X.spock [--model NAME] [--workers N] [--max-distinct N] [--json] [--ir]
              [--no-cache] [--cache-dir DIR]";

/// The exit code for an error in the spec, as TLC's.
const SPEC_ERROR: u8 = 150;

fn main() -> ExitCode {
    let mut args = std::env::args().skip(1);
    match args.next().as_deref() {
        Some("check") => check(args),
        Some("help" | "--help" | "-h") => {
            println!("{USAGE}");
            ExitCode::SUCCESS
        }
        _ => usage(),
    }
}

struct Args {
    spec: String,
    model: Option<String>,
    ir: bool,
    json: bool,
    options: Options,
    /// Where the cache is, or `None` to check without one.
    cache: Option<PathBuf>,
}

fn parse_args(mut args: impl Iterator<Item = String>) -> Option<Args> {
    let mut spec = None;
    let mut model = None;
    let mut ir = false;
    let mut json = false;
    let mut options = Options { progress: true, ..Options::default() };
    let mut cache = Cache::default_path();
    let mut no_cache = false;
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--model" => model = Some(args.next()?),
            "--workers" => options.workers = args.next()?.parse().ok().filter(|&n| n > 0)?,
            "--max-distinct" => options.max_distinct = Some(args.next()?.parse().ok()?),
            "--ir" => ir = true,
            "--json" => json = true,
            "--no-cache" => no_cache = true,
            "--cache-dir" => cache = Some(args.next()?.into()),
            _ if spec.is_none() && !arg.starts_with("--") => spec = Some(arg),
            _ => return None,
        }
    }
    let cache = if no_cache { None } else { cache };
    Some(Args { spec: spec?, model, ir, json, options, cache })
}

fn check(args: impl Iterator<Item = String>) -> ExitCode {
    let Some(args) = parse_args(args) else { return usage() };
    let spec = args.spec.as_str();
    let source = match std::fs::read_to_string(spec) {
        Ok(source) => source,
        Err(err) => {
            let message = err.to_string();
            if args.json {
                println!("{}", json::spec_error(spec, args.model.as_deref(), &message, None));
            }
            eprintln!("{spec}: {message}");
            return ExitCode::from(SPEC_ERROR);
        }
    };
    let program = match spock_types::load_all(spec, &source, args.model.as_deref()) {
        Ok(program) => program,
        Err(diagnostics) => {
            // An error is in the file checked, or in a file it uses.
            let file_of = |d: &Diagnostic| -> (String, String) {
                match &d.file {
                    Some(path) => {
                        let text = std::fs::read_to_string(path).unwrap_or_default();
                        (path.clone(), text)
                    }
                    None => (spec.to_owned(), source.clone()),
                }
            };
            // The report has one outcome, the first error; the text has every one.
            if let (true, Some(first)) = (args.json, diagnostics.first()) {
                let (path, text) = file_of(first);
                let location = location(&path, &text, first.span);
                let json =
                    json::spec_error(spec, args.model.as_deref(), &first.message, Some(location));
                println!("{json}");
            }
            let color = in_color(&std::io::stderr());
            let rendered: Vec<String> = diagnostics
                .iter()
                .map(|d| {
                    let (path, text) = file_of(d);
                    if color { d.render_in_color(&path, &text) } else { d.render(&path, &text) }
                })
                .collect();
            eprint!("{}", rendered.join("\n"));
            if diagnostics.len() > 1 {
                eprintln!("\n{} errors", diagnostics.len());
            }
            return ExitCode::from(SPEC_ERROR);
        }
    };
    if args.ir {
        println!("{program:#?}");
        return ExitCode::SUCCESS;
    }
    let cache = args.cache.as_deref().and_then(Cache::open);
    let checked = spock_check::check(&program, &args.options, cache.as_ref());
    if let Some(note) = checked.source.note() {
        eprintln!("spock: {note}");
    }
    let report = checked.report;
    let color = in_color(&std::io::stdout());
    let files = Files { spec, source: &source, program: &program, color };
    if args.json {
        let location = match &report.outcome {
            Outcome::Error { span: Some(span), .. } => files.location(*span),
            _ => None,
        };
        println!("{}", json::report(spec, &program, &report, location));
    } else {
        print!("{}", text(&files, &report));
    }
    ExitCode::from(u8::try_from(report.outcome.exit_code()).unwrap_or(SPEC_ERROR))
}

/// The source of each file a program's spans point into.
struct Files<'a> {
    spec: &'a str,
    source: &'a str,
    program: &'a Program,
    /// Whether errors print in a terminal's colors.
    color: bool,
}

impl Files<'_> {
    fn source(&self, span: spock_ir::Span) -> Option<(String, String)> {
        let path = self.program.files.get(span.file as usize)?;
        if path == self.spec {
            return Some((path.clone(), self.source.to_owned()));
        }
        Some((path.clone(), std::fs::read_to_string(path).ok()?))
    }

    fn location(&self, span: spock_ir::Span) -> Option<json::Location> {
        let (path, source) = self.source(span)?;
        Some(location(&path, &source, Span { lo: span.lo, hi: span.hi }))
    }

    /// `error: {message}`, and where, if `span` says.
    fn error(&self, message: String, span: Option<spock_ir::Span>) -> String {
        match span.and_then(|span| Some((span, self.source(span)?))) {
            Some((span, (path, source))) => {
                let diagnostic = Diagnostic::new(Span { lo: span.lo, hi: span.hi }, message);
                match self.color {
                    true => diagnostic.render_in_color(&path, &source),
                    false => diagnostic.render(&path, &source),
                }
            }
            None => format!("error: {message}\n"),
        }
    }

    /// Where the invariant or property `name` is declared: a function's name in its
    /// declaration, or for a field's range check, `State.x: 0..=N - 1`, the field.
    fn function(&self, name: &str) -> Option<spock_ir::Span> {
        let Some(function) = self.program.fns.iter().find(|f| f.name == name) else {
            let (field, _) = name.split_once(": ")?;
            let (state, field) = field.split_once('.')?;
            if state != self.program.def(self.program.state).name {
                return None;
            }
            return Some(self.program.state_fields().iter().find(|f| f.name == field)?.span);
        };
        let span = function.span;
        let short = name.rsplit("::").next()?;
        let (_, source) = self.source(span)?;
        let declaration = source.get(span.lo as usize..span.hi as usize)?;
        match declaration.find(&format!("fn {short}")) {
            Some(at) => {
                let lo = span.lo + at as u32 + 3;
                Some(spock_ir::Span { lo, hi: lo + short.len() as u32, ..span })
            }
            None => Some(span),
        }
    }
}

/// Whether to print to `stream` in color: when it's a terminal, unless `NO_COLOR` is set.
fn in_color(stream: &impl std::io::IsTerminal) -> bool {
    stream.is_terminal() && std::env::var_os("NO_COLOR").is_none()
}

fn location(path: &str, source: &str, span: Span) -> json::Location {
    let (line, column) = line_col(source, span.lo);
    json::Location { file: path.to_owned(), line, column }
}

/// The report for people.
fn text(files: &Files, report: &Report) -> String {
    let program = files.program;
    let model = &program.model.name;
    let behavior = |what: &str, trace: &[spock_engine::State]| {
        let states =
            if trace.len() == 1 { "1 state".to_owned() } else { format!("{} states", trace.len()) };
        format!("{what}, {states}:\n{}", show::trace(program, trace))
    };
    let mut out = match &report.outcome {
        Outcome::Ok => String::new(),
        Outcome::InvariantViolated { name, trace } => {
            files.error(format!("invariant {name} is violated"), files.function(name))
                + &behavior("a shortest behavior to a state that violates it", trace)
        }
        Outcome::PropertyViolated { name, trace } => {
            files.error(format!("step property {name} is violated"), files.function(name))
                + &behavior("a shortest behavior whose last step violates it", trace)
        }
        Outcome::Deadlock { trace } => {
            files.error("deadlock".to_owned(), None)
                + &behavior("a shortest behavior to a state with no successor", trace)
        }
        Outcome::Error { message, span, trace } => {
            let mut out = files.error(message.clone(), *span);
            if !trace.is_empty() {
                out += &behavior("while exploring the last state of", trace);
            }
            out
        }
    };
    out += &format!("{model}: {}\n", show::summary(report));
    if !report.unchecked.is_empty() {
        out += &format!(
            "warning: the engine doesn't check temporal properties yet, so it didn't check {}\n",
            report.unchecked.join(", ")
        );
    }
    out
}

fn usage() -> ExitCode {
    eprintln!("{USAGE}");
    ExitCode::from(2)
}
