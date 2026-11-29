//! The TLA+ side of a pair: a spec with a config, the checkers that check it, and what they
//! printed, remembered.

use std::{
    collections::HashMap,
    hash::{DefaultHasher, Hash, Hasher},
    path::{Path, PathBuf},
};

use crate::answer::{Answer, Kind};

/// What TLC and everystate check: a spec with a config.
pub struct Model {
    pub tla: PathBuf,
    pub cfg: PathBuf,
    /// False to drop the config's SYMMETRY, so that the checker explores the whole state
    /// graph, as spock does for a port whose symmetry the engine doesn't apply yet.
    pub symmetry: bool,
    /// True to turn on TLA+'s action composition, `\cdot`, as Examples' CI does for the
    /// models that use it.
    pub action_composition: bool,
}

impl Model {
    /// The config to check: the model's own, or a copy without its SYMMETRY in `scratch`.
    pub fn config(&self, scratch: &Scratch) -> Result<PathBuf, String> {
        if self.symmetry {
            return Ok(self.cfg.clone());
        }
        let cfg = scratch.0.join("without-symmetry.cfg");
        std::fs::read_to_string(&self.cfg)
            .and_then(|text| std::fs::write(&cfg, without_symmetry(&text)))
            .map_err(|err| format!("{}: {err}", self.cfg.display()))?;
        Ok(cfg)
    }
}

/// A TLA+ model checker: TLC, or everystate.
pub trait Checker {
    /// What its answer depends on besides the model: its binary, or its jar and class path.
    fn tools(&self) -> Vec<&Path>;

    /// What it prints checking the model, or why it didn't run.
    fn output(&self, model: &Model) -> Result<String, String>;

    /// Its answer, from what it printed.
    fn parse(&self, output: &str) -> Answer;
}

/// A directory for one run's files, removed when the run is done.
pub struct Scratch(PathBuf);

impl Scratch {
    pub fn new(checker: &str) -> Result<Scratch, String> {
        let name = format!("spock-oracle-{}-{checker}", std::process::id());
        let path = std::env::temp_dir().join(name);
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path).map_err(|err| format!("{}: {err}", path.display()))?;
        Ok(Scratch(path))
    }

    pub fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// What a checker printed, by the contents of what it depends on. The oracle reads the
/// checker's answer from it each time, so reading the output better takes no new run.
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

    /// The checker's answer for the model, from what it printed before if the cache has that.
    /// A run without a verdict, which the checker didn't finish, isn't kept.
    pub fn answer(&mut self, checker: &dyn Checker, model: &Model) -> Answer {
        let key = key(checker, model);
        if let Some(output) = key.as_ref().and_then(|k| self.runs.get(k)) {
            return checker.parse(output);
        }
        let output = match checker.output(model) {
            Ok(output) => output,
            Err(why) => return Answer::not_run(why),
        };
        let answer = checker.parse(&output);
        if let Some(key) = key
            && !matches!(answer.kind, Kind::NotRun)
        {
            self.runs.insert(key, output);
        }
        answer
    }
}

/// What a checker's answer depends on: the modules and configs next to the spec, the config,
/// whether its symmetry is kept and action composition on, and the checker's own files.
fn key(checker: &dyn Checker, model: &Model) -> Option<String> {
    let mut hasher = DefaultHasher::new();
    model.tla.hash(&mut hasher);
    model.cfg.hash(&mut hasher);
    std::fs::read(&model.cfg).ok()?.hash(&mut hasher);
    if !model.symmetry {
        "without symmetry".hash(&mut hasher);
    }
    if model.action_composition {
        "with action composition".hash(&mut hasher);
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
    for tool in checker.tools() {
        tool.hash(&mut hasher);
        let meta = std::fs::metadata(tool).ok()?;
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

    /// A checker that can't run, so that an answer can only come from the cache.
    struct Absent {
        tool: PathBuf,
    }

    impl Checker for Absent {
        fn tools(&self) -> Vec<&Path> {
            vec![&self.tool]
        }

        fn output(&self, _: &Model) -> Result<String, String> {
            Err("absent".into())
        }

        fn parse(&self, output: &str) -> Answer {
            crate::tlc::parse(output)
        }
    }

    #[test]
    fn the_cache_reads_what_a_checker_printed_again() {
        let dir = std::env::temp_dir().join(format!("spock-oracle-cache-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("M.tla"), "---- MODULE M ----\n====\n").unwrap();
        std::fs::write(dir.join("M.cfg"), "SPECIFICATION Spec\n").unwrap();
        std::fs::write(dir.join("checker"), "").unwrap();
        let checker = Absent { tool: dir.join("checker") };
        let model = Model {
            tla: dir.join("M.tla"),
            cfg: dir.join("M.cfg"),
            symmetry: true,
            action_composition: false,
        };
        let mut cache = Cache::default();
        assert_eq!(cache.answer(&checker, &model).kind, Kind::NotRun);
        let printed =
            "Error: Action property line 3, col 1 to line 3, col 9 of module M is violated.";
        cache.runs.insert(key(&checker, &model).unwrap(), printed.into());
        let answer = cache.answer(&checker, &model);
        let _ = std::fs::remove_dir_all(&dir);
        assert_eq!((answer.kind, answer.name), (Kind::StepProperty, None));
    }
}
