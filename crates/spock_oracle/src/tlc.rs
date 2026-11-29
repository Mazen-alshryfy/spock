//! Running TLC, reading its answer, and remembering it.

use std::{
    collections::HashMap,
    hash::{DefaultHasher, Hash, Hasher},
    path::{Path, PathBuf},
};

use crate::answer::{Answer, Kind};

/// What TLC checks: a spec with a config.
pub struct Model {
    pub tla: PathBuf,
    pub cfg: PathBuf,
    /// False to drop the config's SYMMETRY, so that TLC checks the whole state graph, as
    /// spock does for a port whose symmetry the engine doesn't apply yet.
    pub symmetry: bool,
    /// True to turn on TLC's action composition, `\cdot`, as Examples' CI does for the
    /// models that use it.
    pub action_composition: bool,
}

/// The Java system property that turns on TLC's action composition.
const ACTION_COMPOSITION: &str = "-Dtlc2.tool.impl.Tool.cdot=true";

pub struct Tlc {
    pub jar: PathBuf,
    pub java: PathBuf,
    /// Where TLC finds modules it doesn't ship, after its own jar.
    pub class_path: Vec<PathBuf>,
}

impl Tlc {
    /// What TLC prints checking the model, or why it didn't run. TLC runs with one worker,
    /// since with several its depth is an estimate and its counterexample may not be a
    /// shortest one.
    pub fn output(&self, model: &Model) -> Result<String, String> {
        let scratch = std::env::temp_dir().join(format!("spock-oracle-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&scratch);
        if let Err(err) = std::fs::create_dir_all(&scratch) {
            return Err(format!("{}: {err}", scratch.display()));
        }
        let cfg = if model.symmetry {
            model.cfg.clone()
        } else {
            let cfg = scratch.join("without-symmetry.cfg");
            let written = std::fs::read_to_string(&model.cfg)
                .and_then(|text| std::fs::write(&cfg, without_symmetry(&text)));
            if let Err(err) = written {
                return Err(format!("{}: {err}", model.cfg.display()));
            }
            cfg
        };
        let class_path = std::env::join_paths(std::iter::once(&self.jar).chain(&self.class_path))
            .map_err(|err| format!("TLC's class path: {err}"))?;
        let output = std::process::Command::new(&self.java)
            .current_dir(&scratch)
            .arg("-XX:+UseParallelGC")
            .args(model.action_composition.then_some(ACTION_COMPOSITION))
            .arg("-cp")
            .arg(class_path)
            .arg("tlc2.TLC")
            .args([
                "-workers",
                "1",
                "-lncheck",
                "final",
                "-cleanup",
                "-noGenerateSpecTE",
                "-metadir",
            ])
            .arg(scratch.join("meta"))
            .arg("-config")
            .arg(cfg)
            .arg(&model.tla)
            .output();
        let _ = std::fs::remove_dir_all(&scratch);
        match output {
            Err(err) => Err(format!("running {} failed: {err}", self.java.display())),
            Ok(output) => Ok(String::from_utf8_lossy(&output.stdout).into_owned()),
        }
    }
}

/// The name of the property TLC says is violated, from what follows "Property ". TLC names
/// a part of a formula by where it is instead, such as a refined spec's `[][Next]_vars`:
/// "line 33, col 5 to line 33, col 24 of module abstract", which names no property.
fn property_name(rest: &str) -> Option<String> {
    if rest.starts_with("line ") && rest.contains(" of module ") {
        return None;
    }
    rest.split(' ').next().map(str::to_owned)
}

/// TLC's answer, from what it printed.
pub fn parse(stdout: &str) -> Answer {
    let number = |line: &str, before: &str| -> Option<u64> {
        let end = line.find(before)?;
        line[..end].split_whitespace().last()?.replace(',', "").parse().ok()
    };
    let mut answer = Answer::not_run(String::new());
    let mut message = None;
    let mut trace = 0;
    for line in stdout.lines() {
        let line = line.trim_end();
        if line.contains("states generated,") && line.contains("distinct states found") {
            answer.distinct = number(line, " distinct states found");
            answer.generated = number(line, " states generated");
        } else if let Some(depth) =
            line.strip_prefix("The depth of the complete state graph search is ")
        {
            answer.depth = depth.trim_end_matches('.').parse().ok();
        } else if line == "Model checking completed. No error has been found." {
            answer.kind = Kind::Ok;
        } else if let Some(rest) = line.strip_prefix("Error: Invariant ") {
            answer.kind = Kind::Invariant;
            if let Some(name) = rest.strip_suffix(" is violated by the initial state:") {
                // TLC prints the state without a "State 1:" line.
                answer.name = Some(name.to_owned());
                trace = trace.max(1);
            } else {
                answer.name = rest.strip_suffix(" is violated.").map(str::to_owned);
            }
        } else if let Some(rest) = line.strip_prefix("Error: Action property ") {
            answer.kind = Kind::StepProperty;
            answer.name = property_name(rest);
        } else if let Some(rest) = line.strip_prefix("Error: Property ") {
            // A temporal property false of an initial state, such as a refined spec's Init.
            answer.kind = Kind::Temporal;
            answer.name = property_name(rest);
            trace = trace.max(1);
        } else if line.starts_with("Error: Temporal properties were violated") {
            answer.kind = Kind::Temporal;
        } else if let Some(rest) = line.strip_prefix("Error: Temporal property ") {
            // One property violated: "Temporal property ErrorTemporal was violated."
            answer.kind = Kind::Temporal;
            answer.name = property_name(rest);
        } else if line == "Error: Deadlock reached." {
            answer.kind = Kind::Deadlock;
        } else if line.starts_with("Error: Assumption ") {
            answer.kind = Kind::Assumption;
            answer.name = Some(line.trim_start_matches("Error: ").to_owned());
        } else if let Some(state) = line.strip_prefix("State ") {
            if let Some(n) = state.split(':').next().and_then(|n| n.parse::<u64>().ok()) {
                trace = trace.max(n);
            }
        } else if line.starts_with("Error: ") && message.is_none() && answer.kind == Kind::NotRun {
            message = Some(line.trim_start_matches("Error: ").to_owned());
        }
    }
    if trace > 0 && answer.kind != Kind::Ok {
        answer.trace = Some(trace);
    }
    if answer.kind == Kind::NotRun {
        if let Some(message) = message {
            answer.kind = Kind::Error;
            answer.message = Some(message);
        } else {
            let tail: Vec<&str> = stdout.lines().rev().take(3).collect();
            answer.message = Some(format!(
                "TLC gave no verdict: {}",
                tail.into_iter().rev().collect::<Vec<_>>().join(" / ")
            ));
        }
    } else {
        answer.message = None;
    }
    answer
}

/// What TLC printed, by the contents of what it depends on. The oracle reads TLC's answer
/// from it each time, so reading TLC better takes no new run.
#[derive(Default, serde::Serialize, serde::Deserialize)]
#[serde(default)]
pub struct Cache {
    runs: HashMap<String, String>,
}

impl Cache {
    pub fn load(path: &Path) -> Cache {
        std::fs::read_to_string(path)
            .ok()
            .and_then(|text| serde_json::from_str(&text).ok())
            .unwrap_or_default()
    }

    /// Writes the answers, with those another run saved since this one loaded, so that runs
    /// side by side keep each other's answers.
    pub fn save(&self, path: &Path) {
        if let Some(dir) = path.parent() {
            let _ = std::fs::create_dir_all(dir);
        }
        let mut all = Cache::load(path);
        all.runs.extend(self.runs.iter().map(|(k, out)| (k.clone(), out.clone())));
        if let Ok(text) = serde_json::to_string_pretty(&all) {
            let _ = std::fs::write(path, text);
        }
    }

    /// TLC's answer for the model, from what it printed before if the cache has that. A run
    /// without a verdict, which TLC didn't finish, isn't kept.
    pub fn answer(&mut self, tlc: &Tlc, model: &Model) -> Answer {
        let key = key(tlc, model);
        if let Some(output) = key.as_ref().and_then(|k| self.runs.get(k)) {
            return parse(output);
        }
        let output = match tlc.output(model) {
            Ok(output) => output,
            Err(why) => return Answer::not_run(why),
        };
        let answer = parse(&output);
        if let Some(key) = key
            && !matches!(answer.kind, Kind::NotRun)
        {
            self.runs.insert(key, output);
        }
        answer
    }
}

/// What TLC's answer depends on: the modules and configs next to the spec, the config,
/// whether its symmetry is kept and action composition on, and the jar and class path.
fn key(tlc: &Tlc, model: &Model) -> Option<String> {
    let mut hasher = DefaultHasher::new();
    model.tla.hash(&mut hasher);
    model.cfg.hash(&mut hasher);
    std::fs::read(&model.cfg).ok()?.hash(&mut hasher);
    if !model.symmetry {
        "without symmetry".hash(&mut hasher);
    }
    if model.action_composition {
        ACTION_COMPOSITION.hash(&mut hasher);
    }
    let dir = model.tla.parent()?;
    let mut files: Vec<PathBuf> = std::fs::read_dir(dir)
        .ok()?
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.extension().is_some_and(|e| e == "tla" || e == "cfg"))
        .collect();
    files.sort();
    for file in files {
        file.hash(&mut hasher);
        std::fs::read(&file).ok()?.hash(&mut hasher);
    }
    for entry in std::iter::once(&tlc.jar).chain(&tlc.class_path) {
        entry.hash(&mut hasher);
        let meta = std::fs::metadata(entry).ok()?;
        meta.len().hash(&mut hasher);
        meta.modified().ok()?.hash(&mut hasher);
    }
    Some(format!("{:016x}", hasher.finish()))
}

/// A TLC config without its comments and its SYMMETRY statements.
fn without_symmetry(cfg: &str) -> String {
    let text = without_comments(cfg);
    let is_name = |c: char| c.is_alphanumeric() || c == '_';
    let mut out = String::new();
    let mut rest = text.as_str();
    while let Some(at) = rest.find("SYMMETRY") {
        let after = &rest[at + "SYMMETRY".len()..];
        let whole = !rest[..at].ends_with(is_name) && !after.starts_with(is_name);
        if !whole {
            out.push_str(&rest[..at + "SYMMETRY".len()]);
            rest = after;
            continue;
        }
        out.push_str(&rest[..at]);
        let operand = after.trim_start();
        rest = &operand[operand.find(|c: char| !is_name(c)).unwrap_or(operand.len())..];
    }
    out.push_str(rest);
    out
}

/// A TLC config without `\*` and `(* *)` comments, which may nest.
fn without_comments(cfg: &str) -> String {
    let mut out = String::new();
    let mut depth = 0;
    let mut chars = cfg.chars().peekable();
    while let Some(c) = chars.next() {
        match (c, chars.peek()) {
            ('(', Some('*')) => {
                chars.next();
                depth += 1;
            }
            ('*', Some(')')) if depth > 0 => {
                chars.next();
                depth -= 1;
            }
            ('\\', Some('*')) if depth == 0 => while chars.next_if(|&c| c != '\n').is_some() {},
            _ if depth > 0 => {}
            _ => out.push(c),
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn drops_a_configs_symmetry() {
        let cfg = "SPECIFICATION Spec \\* the spec\nSYMMETRY\n  Perms (* by (* nested *) *)\n\
            INVARIANT TypeOK\nCONSTANT SYMMETRYish = 1\n";
        assert_eq!(
            without_symmetry(cfg),
            "SPECIFICATION Spec \n \nINVARIANT TypeOK\nCONSTANT SYMMETRYish = 1\n"
        );
    }

    #[test]
    fn reads_a_violation_and_its_trace() {
        let out = "Error: Invariant NotSolved is violated.\nError: The behavior up to this point is:\n\
            State 1: <Initial predicate>\n/\\ big = 0\n\nState 2: <FillBigJug line 68>\n/\\ big = 5\n\n\
            73 states generated, 14 distinct states found, 1 states left on queue.\n\
            The depth of the complete state graph search is 7.\n";
        let answer = parse(out);
        assert_eq!(answer.kind, Kind::Invariant);
        assert_eq!(answer.name.as_deref(), Some("NotSolved"));
        assert_eq!(
            (answer.distinct, answer.generated, answer.depth, answer.trace),
            (Some(14), Some(73), Some(7), Some(2))
        );
    }

    #[test]
    fn reads_a_success_and_an_error() {
        let ok = parse(
            "Model checking completed. No error has been found.\n\
             1,146 states generated, 288 distinct states found, 0 states left on queue.\n\
             The depth of the complete state graph search is 11.\n",
        );
        assert_eq!(
            (ok.kind, ok.distinct, ok.depth, ok.trace),
            (Kind::Ok, Some(288), Some(11), None)
        );
        let error = parse("Error: Cannot find source file for module Foo.\n");
        assert_eq!(error.kind, Kind::Error);
    }

    #[test]
    fn reads_a_property_violated_where_tlc_names_it_by_its_place() {
        let step = parse(
            "Error: Action property line 33, col 5 to line 33, col 24 of module abstract is \
             violated.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\n\
             x = 0\n\nState 2: <Next line 20>\nx = 1\n\n\
             13 states generated, 12 distinct states found, 3 states left on queue.\n",
        );
        assert_eq!((step.kind, step.name, step.trace), (Kind::StepProperty, None, Some(2)));
        let named = parse("Error: Action property NoSkip is violated.\n");
        assert_eq!(named.name.as_deref(), Some("NoSkip"));
        let init = parse(
            "Error: Property line 30, col 3 to line 30, col 9 of module abstract is violated by \
             the initial state:\nx = 1\n\n1 states generated, 1 distinct states found.\n",
        );
        assert_eq!((init.kind, init.name, init.trace), (Kind::Temporal, None, Some(1)));
        let one = parse("Error: Temporal property ErrorTemporal was violated.\n");
        assert_eq!((one.kind, one.name.as_deref()), (Kind::Temporal, Some("ErrorTemporal")));
    }

    #[test]
    fn the_cache_reads_what_tlc_printed_again() {
        let dir = std::env::temp_dir().join(format!("spock-oracle-cache-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("M.tla"), "---- MODULE M ----\n====\n").unwrap();
        std::fs::write(dir.join("M.cfg"), "SPECIFICATION Spec\n").unwrap();
        std::fs::write(dir.join("tla2tools.jar"), "").unwrap();
        // No JVM, so an answer can only come from the cache.
        let tlc =
            Tlc { jar: dir.join("tla2tools.jar"), java: dir.join("no-java"), class_path: vec![] };
        let model = Model {
            tla: dir.join("M.tla"),
            cfg: dir.join("M.cfg"),
            symmetry: true,
            action_composition: false,
        };
        let mut cache = Cache::default();
        let printed =
            "Error: Action property line 3, col 1 to line 3, col 9 of module M is violated.";
        cache.runs.insert(key(&tlc, &model).unwrap(), printed.into());
        let answer = cache.answer(&tlc, &model);
        let _ = std::fs::remove_dir_all(&dir);
        assert_eq!((answer.kind, answer.name), (Kind::StepProperty, None));
    }

    #[test]
    fn reads_a_violation_by_an_initial_state() {
        let answer = parse(
            "Error: Invariant Inv is violated by the initial state:\nx = 5\n\n\
             2 states generated, 1 distinct states found, 0 states left on queue.\n",
        );
        assert_eq!(answer.kind, Kind::Invariant);
        assert_eq!((answer.name.as_deref(), answer.trace), (Some("Inv"), Some(1)));
    }
}
