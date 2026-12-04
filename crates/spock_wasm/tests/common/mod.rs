//! What the tests of `check` and `trace` share.

/// `text`, what `spock` prints for a report, with the time, which differs from run to run, as
/// `T`: `generated in T s`.
pub fn timeless(text: &str) -> String {
    let Some((before, after)) = text.split_once("generated in ") else {
        return text.to_owned();
    };
    let (_, rest) = after.split_once(" s").expect("a time in seconds");
    format!("{before}generated in T s{rest}")
}
