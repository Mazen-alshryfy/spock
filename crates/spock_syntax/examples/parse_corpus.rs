//! Parses every `.tla` and `.cfg` file under a directory and reports the ones that fail.
//!
//! `cargo gc run -p spock_syntax --example parse_corpus -- <dir>`

use std::{fs, path::Path};

use spock_syntax::{
    LineIndex,
    ast::{Module, Unit},
    lexer::{Tok, lex},
    parse_config, parse_module,
};

fn main() {
    let root = std::env::args().nth(1).expect("usage: parse_corpus <dir>");
    let mut files = Vec::new();
    walk(Path::new(&root), &mut files);
    files.sort();
    let (mut ok, mut failed) = (0, 0);
    for path in &files {
        let Ok(source) = fs::read_to_string(path) else {
            continue;
        };
        let error = if path.extension().is_some_and(|e| e == "tla") {
            if let Ok(module) = parse_module(&source) {
                report_skipped_definitions(path, &source, &module);
            }
            parse_module(&source).err().map(|e| (e.message, e.span))
        } else {
            parse_config(&source).err().map(|e| (e.message, e.span))
        };
        match error {
            None => ok += 1,
            Some((message, span)) => {
                failed += 1;
                let at = LineIndex::new(&source).position(&source, span.start);
                println!("{}:{at}: {message}", path.display());
            }
        }
    }
    println!("parsed {ok}, failed {failed}");
}

fn walk(dir: &Path, files: &mut Vec<std::path::PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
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

/// Prints `Name ==` inside a skipped proof that isn't a proof's own `DEFINE`, as a definition
/// the parser may have swallowed.
fn report_skipped_definitions(path: &Path, source: &str, module: &Module) {
    let tokens = lex(source).unwrap();
    let index = LineIndex::new(source);
    let mut theorems = Vec::new();
    collect_theorems(module, &mut theorems);
    for (start, end) in theorems {
        let inside: Vec<_> =
            tokens.iter().filter(|t| t.span.start >= start && t.span.end <= end).collect();
        for pair in inside.windows(3) {
            let (Tok::Ident(name), Tok::Op("==")) = (&pair[1].tok, &pair[2].tok) else {
                continue;
            };
            // A theorem's own name, a proof's `DEFINE`, or a step's definition (`<1> x == e`).
            let proof_own = matches!(
                pair[0].tok,
                Tok::Keyword("THEOREM" | "LEMMA" | "PROPOSITION" | "COROLLARY" | "DEFINE")
                    | Tok::Op(">" | ".")
            );
            if proof_own {
                continue;
            }
            let at = index.position(source, pair[1].span.start);
            println!("SKIPPED? {}:{at}: {name} ==", path.display());
        }
    }
}

fn collect_theorems(module: &Module, out: &mut Vec<(u32, u32)>) {
    for unit in &module.units {
        match unit {
            Unit::Theorem { span, .. } => out.push((span.start, span.end)),
            Unit::Module(inner) => collect_theorems(inner, out),
            _ => {}
        }
    }
}
