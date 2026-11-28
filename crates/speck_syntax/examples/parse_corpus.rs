//! Parses every `.tla` and `.cfg` file under a directory and reports the ones that fail.
//!
//! `cargo run -p speck_syntax --example parse_corpus -- <dir>`

use std::{fs, path::Path};

use speck_syntax::{LineIndex, parse_config, parse_module};

fn main() {
    let root = std::env::args().nth(1).expect("usage: parse_corpus <dir>");
    let mut files = Vec::new();
    walk(Path::new(&root), &mut files);
    files.sort();
    let (mut ok, mut failed) = (0, 0);
    for path in &files {
        let Ok(source) = fs::read_to_string(path) else { continue };
        let error = if path.extension().is_some_and(|e| e == "tla") {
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
    let Ok(entries) = fs::read_dir(dir) else { return };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            walk(&path, files);
        } else if path.extension().is_some_and(|e| e == "tla" || e == "cfg") {
            files.push(path);
        }
    }
}
