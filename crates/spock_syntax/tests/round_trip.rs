//! Every `.tla` and `.cfg` file of the tlaplus/Examples corpus, printed as `.spock`, parses back
//! to the same tree, spans aside (RFD0003, Invariants).
//!
//! The corpus is `$SPOCK_CORPUS`, or `~/Developer/github.com/tlaplus/Examples/main`. Without
//! it the test passes with a note.

use std::path::{Path, PathBuf};

use spock_syntax::{
    ast::{Module, Unit},
    parse_config, parse_module, parse_spock, print_model, print_spock,
    spans::without_spans,
};

fn corpus() -> Option<PathBuf> {
    let root = std::env::var_os("SPOCK_CORPUS").map(PathBuf::from).or_else(|| {
        std::env::var_os("HOME")
            .map(|home| PathBuf::from(home).join("Developer/github.com/tlaplus/Examples/main"))
    })?;
    root.is_dir().then_some(root)
}

fn walk(dir: &Path, files: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            walk(&path, files);
        } else if path.extension().is_some_and(|e| e == "tla" || e == "cfg") {
            files.push(path);
        }
    }
}

/// Where two renderings first differ, with some context.
fn first_difference(a: &str, b: &str) -> String {
    let at = a.bytes().zip(b.bytes()).take_while(|(x, y)| x == y).count();
    let from = at.saturating_sub(80);
    let context = |s: &str| s.get(from..(at + 80).min(s.len())).unwrap_or_default().to_string();
    format!("\n    tla:   …{}…\n    spock: …{}…", context(a), context(b))
}

/// The module printed and parsed back, or why that failed.
fn round_trip_module(module: &Module) -> Result<(), String> {
    let printed = print_spock(std::slice::from_ref(module));
    let parsed = parse_spock(&printed).map_err(|err| {
        let start = err.span.start as usize;
        let line = printed[..start.min(printed.len())].matches('\n').count() + 1;
        let text = printed.lines().nth(line - 1).unwrap_or_default();
        format!("the printed module doesn't parse: {} at line {line}: {text}", err.message)
    })?;
    let [back] = &parsed[..] else {
        return Err(format!("printed one module, parsed {}", parsed.len()));
    };
    let (want, got) = (without_spans(module), without_spans(back));
    if want == got {
        Ok(())
    } else {
        Err(format!("the trees differ:{}", first_difference(&want, &got)))
    }
}

fn round_trip_config(source: &str) -> Result<(), String> {
    let config = parse_config(source).map_err(|err| format!("TLC config: {}", err.message))?;
    let printed = format!("module M\n\n{}\n", print_model("M", &config, 0));
    let parsed = parse_spock(&printed)
        .map_err(|err| format!("the printed model doesn't parse: {}\n{printed}", err.message))?;
    let Some(Unit::Model(model)) = parsed[0].units.first() else {
        return Err("no model parsed".into());
    };
    let (want, got) = (without_spans(&config), without_spans(&model.config));
    if want == got {
        Ok(())
    } else {
        Err(format!("the configs differ:{}", first_difference(&want, &got)))
    }
}

#[test]
fn round_trip() {
    let Some(root) = corpus() else {
        eprintln!("no tlaplus/Examples corpus; set SPOCK_CORPUS to run the round trip");
        return;
    };
    let mut files = Vec::new();
    walk(&root, &mut files);
    files.sort();
    let mut failures = Vec::new();
    let mut checked = 0;
    for path in &files {
        let Ok(source) = std::fs::read_to_string(path) else {
            continue;
        };
        let result = if path.extension().is_some_and(|e| e == "tla") {
            match parse_module(&source) {
                Ok(module) => round_trip_module(&module),
                Err(err) => Err(format!("TLA+: {}", err.message)),
            }
        } else {
            round_trip_config(&source)
        };
        checked += 1;
        if let Err(why) = result {
            failures.push(format!("{}: {why}", path.strip_prefix(&root).unwrap_or(path).display()));
        }
    }
    for failure in failures.iter().take(30) {
        eprintln!("{failure}");
    }
    assert!(failures.is_empty(), "{} of {checked} files don't round-trip", failures.len());
    assert!(checked >= 678, "only {checked} corpus files");
}
