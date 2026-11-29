//! RFD0003's parity rule: when spock's answer is TLC's.

use crate::answer::{Answer, Kind};

pub enum Verdict {
    Pass(String),
    /// The same answer, but spock didn't check some of what TLC did: properties the engine
    /// doesn't check yet, or that the port leaves out.
    Partial(String),
    Fail(String),
    /// Nothing to compare: TLC didn't answer, or answered about what the port leaves out.
    Skip(String),
}

impl Verdict {
    pub fn why(&self) -> &str {
        match self {
            Verdict::Pass(why)
            | Verdict::Partial(why)
            | Verdict::Fail(why)
            | Verdict::Skip(why) => why,
        }
    }
}

fn safety(kind: Kind) -> bool {
    matches!(kind, Kind::Invariant | Kind::StepProperty | Kind::Deadlock)
}

/// Whether `spock` is equivalent to `tlc`:
/// - a complete run explores the same distinct states to the same depth;
/// - a run that stops at a safety problem finds one with a counterexample as short;
/// - a temporal violation is found by both, without comparing the lassos.
///
/// Generated states aren't compared: that count depends on the order of exploration.
pub fn compare(spock: &Answer, tlc: &Answer, unported: &[String]) -> Verdict {
    if matches!(tlc.kind, Kind::NotRun | Kind::Error) {
        return Verdict::Skip(format!("TLC: {}", tlc.describe()));
    }
    if matches!(spock.kind, Kind::NotRun | Kind::Error) {
        return Verdict::Fail(format!("spock: {}", spock.describe()));
    }
    if !spock.unchecked.is_empty() && spock.kind == Kind::Ok && tlc.kind == Kind::Temporal {
        return Verdict::Skip(format!(
            "TLC finds a temporal property violated, and spock didn't check {}",
            spock.unchecked.join(", ")
        ));
    }
    if !unported.is_empty()
        && spock.kind == Kind::Ok
        && matches!(tlc.kind, Kind::Temporal | Kind::StepProperty)
    {
        let named = tlc.name.as_ref().is_none_or(|n| unported.contains(n));
        if named {
            return Verdict::Skip(format!(
                "TLC finds a violation, possibly of {}, which the port doesn't check",
                unported.join(", ")
            ));
        }
    }
    match (spock.kind, tlc.kind) {
        (Kind::Ok, Kind::Ok) => {
            let missing: Vec<&str> =
                spock.unchecked.iter().chain(unported).map(String::as_str).collect();
            if spock.distinct == tlc.distinct && spock.depth == tlc.depth && missing.is_empty() {
                Verdict::Pass("the same distinct states and depth".to_owned())
            } else if spock.distinct == tlc.distinct && spock.depth == tlc.depth {
                Verdict::Partial(format!(
                    "the same distinct states and depth; spock didn't check {}",
                    missing.join(", ")
                ))
            } else {
                Verdict::Fail(format!(
                    "distinct {} and depth {}, TLC's {} and {}",
                    show(spock.distinct),
                    show(spock.depth),
                    show(tlc.distinct),
                    show(tlc.depth)
                ))
            }
        }
        (a, b) if safety(a) && safety(b) => {
            if spock.trace != tlc.trace {
                Verdict::Fail(format!(
                    "a counterexample of {} states, TLC's of {}",
                    show(spock.trace),
                    show(tlc.trace)
                ))
            } else if a == b {
                Verdict::Pass(format!("the same problem, after {} states", show(tlc.trace)))
            } else {
                Verdict::Pass(format!(
                    "a different problem at the same depth, after {} states",
                    show(tlc.trace)
                ))
            }
        }
        (Kind::Temporal, Kind::Temporal) => {
            Verdict::Pass("both find a temporal property violated".to_owned())
        }
        _ => Verdict::Fail(format!("spock: {}; TLC: {}", spock.describe(), tlc.describe())),
    }
}

/// Whether two builds of spock give one answer: the same outcome and unchecked properties,
/// the same distinct states and depth for a complete run, and a counterexample as long for a
/// violation. Counts at a violation aren't compared, since with several workers they depend on
/// the order of exploration.
pub fn same(new: &Answer, old: &Answer) -> bool {
    let answer = |a: &Answer| {
        let complete = a.kind == Kind::Ok;
        let failed = matches!(a.kind, Kind::Error | Kind::NotRun);
        (
            a.kind,
            a.name.clone(),
            complete.then_some((a.distinct, a.depth)),
            a.trace,
            a.unchecked.clone(),
            failed.then(|| a.message.clone()),
        )
    };
    answer(new) == answer(old)
}

fn show(n: Option<u64>) -> String {
    n.map_or_else(|| "?".to_owned(), |n| n.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn answer(kind: Kind, distinct: u64, depth: u64, trace: Option<u64>) -> Answer {
        Answer {
            kind,
            name: None,
            message: None,
            distinct: Some(distinct),
            generated: Some(0),
            depth: Some(depth),
            trace,
            unchecked: Vec::new(),
        }
    }

    #[test]
    fn complete_runs_compare_distinct_states_and_depth() {
        let tlc = answer(Kind::Ok, 288, 11, None);
        assert!(matches!(compare(&answer(Kind::Ok, 288, 11, None), &tlc, &[]), Verdict::Pass(_)));
        assert!(matches!(compare(&answer(Kind::Ok, 287, 11, None), &tlc, &[]), Verdict::Fail(_)));
    }

    #[test]
    fn violations_compare_counterexample_lengths() {
        let tlc = answer(Kind::Invariant, 14, 7, Some(7));
        // Counts at a violation depend on the order of exploration, so they aren't compared.
        assert!(matches!(
            compare(&answer(Kind::Invariant, 20, 7, Some(7)), &tlc, &[]),
            Verdict::Pass(_)
        ));
        assert!(matches!(
            compare(&answer(Kind::Deadlock, 20, 7, Some(7)), &tlc, &[]),
            Verdict::Pass(_)
        ));
        assert!(matches!(
            compare(&answer(Kind::Invariant, 20, 8, Some(8)), &tlc, &[]),
            Verdict::Fail(_)
        ));
        assert!(matches!(compare(&answer(Kind::Ok, 20, 8, None), &tlc, &[]), Verdict::Fail(_)));
    }

    #[test]
    fn two_builds_agree_on_answers_not_on_counts_at_a_violation() {
        let ok = answer(Kind::Ok, 288, 11, None);
        assert!(same(&ok, &answer(Kind::Ok, 288, 11, None)));
        assert!(!same(&ok, &answer(Kind::Ok, 289, 11, None)));
        let checked_more = Answer { unchecked: vec!["State::live".into()], ..ok.clone() };
        assert!(!same(&ok, &checked_more));
        let violation = answer(Kind::Invariant, 14, 7, Some(7));
        assert!(same(&violation, &answer(Kind::Invariant, 20, 7, Some(7))));
        assert!(!same(&violation, &answer(Kind::Invariant, 14, 8, Some(8))));
    }

    #[test]
    fn unported_properties_and_tlc_errors_skip() {
        let temporal = Answer { name: None, ..answer(Kind::Temporal, 302, 10, None) };
        assert!(matches!(
            compare(&answer(Kind::Ok, 302, 10, None), &temporal, &["TDSpec".into()]),
            Verdict::Skip(_)
        ));
        assert!(matches!(
            compare(&answer(Kind::Ok, 302, 10, None), &temporal, &[]),
            Verdict::Fail(_)
        ));
        // A refinement's step violated, which TLC names by its place in the refined spec.
        let refinement = answer(Kind::StepProperty, 12, 5, Some(5));
        assert!(matches!(
            compare(&answer(Kind::Ok, 13, 5, None), &refinement, &["Refinement".into()]),
            Verdict::Skip(_)
        ));
        let unchecked =
            Answer { unchecked: vec!["State::liveness".into()], ..answer(Kind::Ok, 302, 10, None) };
        assert!(matches!(compare(&unchecked, &temporal, &[]), Verdict::Skip(_)));
        let ok = answer(Kind::Ok, 302, 10, None);
        assert!(
            matches!(compare(&unchecked, &ok, &[]), Verdict::Partial(why) if why.contains("State::liveness"))
        );
        let unported = compare(&ok, &ok, &["LSpec".into()]);
        assert!(matches!(unported, Verdict::Partial(why) if why.ends_with("didn't check LSpec")));
        let error = Answer::not_run("no java".into());
        assert!(matches!(compare(&answer(Kind::Ok, 1, 1, None), &error, &[]), Verdict::Skip(_)));
    }
}
