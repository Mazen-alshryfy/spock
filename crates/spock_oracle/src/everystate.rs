//! Running everystate, the TLA+ model checker in `crates/everystate`, and reading its answer.

use std::path::{Path, PathBuf};

use crate::{
    answer::{Answer, Kind},
    tla::{Checker, Model, Scratch},
};

pub struct Everystate {
    pub binary: PathBuf,
}

impl Checker for Everystate {
    fn tools(&self) -> Vec<&Path> {
        vec![&self.binary]
    }

    /// What everystate prints checking the model with `-json`: one JSON object. It runs with
    /// one worker, as TLC does.
    fn output(&self, model: &Model) -> Result<String, String> {
        let scratch = Scratch::new("everystate")?;
        let cfg = model.config(&scratch)?;
        let output = std::process::Command::new(&self.binary)
            .current_dir(scratch.path())
            .args(model.action_composition.then_some("-cdot"))
            .args(["-json", "-workers", "1", "-config"])
            .arg(cfg)
            .arg(&model.tla)
            .output()
            .map_err(|err| format!("running {} failed: {err}", self.binary.display()))?;
        Ok(String::from_utf8_lossy(&output.stdout).into_owned())
    }

    fn parse(&self, output: &str) -> Answer {
        parse(output)
    }
}

/// The object everystate's `-json` prints.
#[derive(serde::Deserialize)]
struct Report {
    status: String,
    name: Option<String>,
    message: Option<String>,
    distinct: Option<u64>,
    generated: Option<u64>,
    depth: Option<u64>,
    #[serde(default)]
    trace: Vec<serde_json::Value>,
}

/// everystate's answer, from the JSON object it printed last.
pub fn parse(stdout: &str) -> Answer {
    let last = stdout.lines().rev().find(|line| line.trim_start().starts_with('{'));
    let report: Report = match last.map(serde_json::from_str) {
        Some(Ok(report)) => report,
        Some(Err(err)) => return Answer::not_run(format!("everystate's report: {err}")),
        None => {
            let tail: Vec<&str> = stdout.lines().rev().take(3).collect();
            return Answer::not_run(format!(
                "everystate gave no report: {}",
                tail.into_iter().rev().collect::<Vec<_>>().join(" / ")
            ));
        }
    };
    let kind = match report.status.as_str() {
        "ok" => Kind::Ok,
        "invariant" | "invariant-init" => Kind::Invariant,
        "action-property" => Kind::StepProperty,
        // "implied-init" is a temporal property false of an initial state, such as a refined
        // spec's Init.
        "liveness" | "implied-init" => Kind::Temporal,
        "deadlock" => Kind::Deadlock,
        "assumption" => Kind::Assumption,
        // It stopped before it was done.
        "incomplete" => Kind::NotRun,
        // "error", "init-error" and "setup-error": an error in the spec, the config or the
        // checker.
        _ => Kind::Error,
    };
    let failed = matches!(kind, Kind::Error | Kind::NotRun);
    let trace = (!failed && kind != Kind::Ok && !report.trace.is_empty())
        .then_some(report.trace.len() as u64);
    Answer {
        kind,
        name: report.name,
        message: failed.then(|| report.message.unwrap_or(report.status)),
        distinct: report.distinct,
        generated: report.generated,
        depth: report.depth,
        trace,
        unchecked: Vec::new(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_a_violation_and_its_trace() {
        let answer = parse(
            r#"{"status":"action-property","name":"Mapping!Spec","generated":13,"distinct":12,
            "queue":3,"depth":5,"trace":[{"action":null,"state":{}},{"action":"Next","state":{}},
            {"action":"Next","state":{}},{"action":"Next","state":{}},{"action":"Next","state":{}}]}"#
                .replace('\n', "")
                .as_str(),
        );
        assert_eq!(answer.kind, Kind::StepProperty);
        assert_eq!(answer.name.as_deref(), Some("Mapping!Spec"));
        assert_eq!(
            (answer.distinct, answer.generated, answer.depth, answer.trace),
            (Some(12), Some(13), Some(5), Some(5))
        );
    }

    #[test]
    fn reads_a_success_and_errors() {
        let ok = parse(
            r#"{"status":"ok","generated":1146,"distinct":288,"queue":0,"depth":11,"trace":[]}"#,
        );
        assert_eq!(
            (ok.kind, ok.distinct, ok.depth, ok.trace),
            (Kind::Ok, Some(288), Some(11), None)
        );
        let setup =
            parse(r#"{"status":"setup-error","kind":"parse","message":"Unknown operator Foo"}"#);
        assert_eq!(setup.kind, Kind::Error);
        assert_eq!(setup.message.as_deref(), Some("Unknown operator Foo"));
        let init = parse(r#"{"status":"implied-init","name":"Spec","distinct":1,"trace":[{}]}"#);
        assert_eq!((init.kind, init.trace), (Kind::Temporal, Some(1)));
        assert_eq!(parse("thread 'main' panicked").kind, Kind::NotRun);
    }
}
