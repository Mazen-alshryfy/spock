//! What a checker answered, in terms spock, TLC and everystate all give.

use serde::{Deserialize, Serialize};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Kind {
    /// Every state was explored and nothing was violated.
    Ok,
    Invariant,
    /// A property of steps: TLA+'s `[][P]_vars`, TLC's "action property".
    StepProperty,
    /// A temporal property.
    Temporal,
    Deadlock,
    /// A false assumption, TLA+'s `ASSUME`: the checker stops before any state.
    Assumption,
    /// The checker stopped with an error in the spec.
    Error,
    /// The checker didn't run, or gave no answer.
    NotRun,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Answer {
    pub kind: Kind,
    /// The violated invariant or property, as the checker names it.
    pub name: Option<String>,
    pub message: Option<String>,
    pub distinct: Option<u64>,
    pub generated: Option<u64>,
    pub depth: Option<u64>,
    /// The number of states in the counterexample.
    pub trace: Option<u64>,
    /// The properties spock didn't check.
    #[serde(default)]
    pub unchecked: Vec<String>,
}

impl Answer {
    pub fn not_run(message: String) -> Answer {
        Answer {
            kind: Kind::NotRun,
            name: None,
            message: Some(message),
            distinct: None,
            generated: None,
            depth: None,
            trace: None,
            unchecked: Vec::new(),
        }
    }

    /// Whether the checker gave a verdict, rather than an error or nothing.
    pub fn answered(&self) -> bool {
        !matches!(self.kind, Kind::Error | Kind::NotRun)
    }

    pub fn describe(&self) -> String {
        let what = match (self.kind, &self.name) {
            (Kind::Ok, _) => "no error".to_owned(),
            (Kind::Invariant, Some(n)) => format!("invariant {n} violated"),
            (Kind::StepProperty, Some(n)) => format!("step property {n} violated"),
            (Kind::StepProperty, None) => "a step property violated".to_owned(),
            (Kind::Temporal, Some(n)) => format!("temporal property {n} violated"),
            (Kind::Temporal, None) => "a temporal property violated".to_owned(),
            (Kind::Deadlock, _) => "deadlock".to_owned(),
            (Kind::Assumption, Some(n)) => format!("assumption {n} false"),
            (Kind::Error | Kind::NotRun, _) => {
                return format!(
                    "{}: {}",
                    if self.kind == Kind::Error { "error" } else { "not run" },
                    self.message.as_deref().unwrap_or("?")
                );
            }
            (kind, None) => format!("{kind:?} violated"),
        };
        let mut parts = vec![what];
        if let Some(trace) = self.trace {
            parts.push(format!("after {trace} states"));
        }
        if let Some(distinct) = self.distinct {
            parts.push(format!("{distinct} distinct"));
        }
        if let Some(generated) = self.generated {
            parts.push(format!("{generated} generated"));
        }
        if let Some(depth) = self.depth {
            parts.push(format!("depth {depth}"));
        }
        parts.join(", ")
    }
}

/// The report `spock check --json` prints (RFD0003, The report).
#[derive(Deserialize)]
struct Report {
    version: u32,
    outcome: Outcome,
    distinct: u64,
    generated: u64,
    depth: u64,
    #[serde(default)]
    unchecked: Vec<String>,
    #[serde(default)]
    trace: Vec<serde_json::Value>,
}

#[derive(Deserialize)]
struct Outcome {
    kind: String,
    name: Option<String>,
    message: Option<String>,
}

pub fn from_spock_json(text: &str) -> Result<Answer, String> {
    let report: Report = serde_json::from_str(text).map_err(|e| format!("not a report: {e}"))?;
    if report.version != 1 {
        return Err(format!("report version {} is unknown", report.version));
    }
    let kind = match report.outcome.kind.as_str() {
        "ok" => Kind::Ok,
        "assumption" => Kind::Assumption,
        "invariant" => Kind::Invariant,
        "step_property" => Kind::StepProperty,
        "property" => Kind::Temporal,
        "deadlock" => Kind::Deadlock,
        "error" => Kind::Error,
        other => return Err(format!("outcome {other} is unknown")),
    };
    let trace = (!report.trace.is_empty()).then_some(report.trace.len() as u64);
    Ok(Answer {
        kind,
        name: report.outcome.name,
        message: report.outcome.message,
        distinct: Some(report.distinct),
        generated: Some(report.generated),
        depth: Some(report.depth),
        trace,
        unchecked: report.unchecked,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_spock_reports() {
        let answer = from_spock_json(
            r#"{"version": 1, "spec": "s.spock", "model": "m",
                "outcome": {"kind": "invariant", "name": "State::safe"},
                "distinct": 14, "generated": 73, "depth": 7, "seconds": 0.01,
                "trace": [{}, {}, {}]}"#,
        )
        .unwrap();
        assert_eq!(answer.kind, Kind::Invariant);
        assert_eq!(answer.trace, Some(3));
        assert_eq!(
            answer.describe(),
            "invariant State::safe violated, after 3 states, 14 distinct, 73 generated, depth 7"
        );
        assert!(from_spock_json(r#"{"version": 2}"#).is_err());
        let assumption = from_spock_json(
            r#"{"version": 1, "spec": "s.spock", "model": "m",
                "outcome": {"kind": "assumption", "name": "even"},
                "distinct": 0, "generated": 0, "depth": 0, "seconds": 0.01, "trace": []}"#,
        )
        .unwrap();
        assert_eq!((assumption.kind, assumption.trace), (Kind::Assumption, None));
        assert_eq!(
            assumption.describe(),
            "assumption even false, 0 distinct, 0 generated, depth 0"
        );
    }
}
