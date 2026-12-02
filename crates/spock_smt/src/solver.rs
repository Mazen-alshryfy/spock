//! External SMT-LIB2 solver driver (`z3` or `cvc5`) over stdin/stdout pipes.

use std::{
    io::{BufRead, BufReader, Write},
    process::{Child, ChildStdin, ChildStdout, Command, Stdio},
    time::Duration,
};

use serde::{Deserialize, Serialize};

use crate::sexp::{self, Sexp};

/// Which external SMT-LIB2 solver binary to invoke.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
pub enum Solver {
    #[default]
    Z3,
    Cvc5,
}

impl Solver {
    pub fn binary(self) -> &'static str {
        match self {
            Solver::Z3 => "z3",
            Solver::Cvc5 => "cvc5",
        }
    }

    pub fn install_hint(self) -> &'static str {
        match self {
            Solver::Z3 => "install Z3 (e.g. `brew install z3` or `apt install z3`)",
            Solver::Cvc5 => "install cvc5 (e.g. `brew install cvc5`)",
        }
    }
}

/// Result of a `(check-sat)` query.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CheckSat {
    Sat,
    Unsat,
    Unknown(String),
}

/// A live incremental SMT-LIB2 solver session.
pub struct Session {
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
    transcript: Option<String>,
}

impl Session {
    /// Spawns `solver` in incremental SMT-LIB2 mode with a per-query timeout.
    pub fn start(solver: Solver, timeout: Duration, record: bool) -> Result<Self, String> {
        let mut cmd = Command::new(solver.binary());
        let ms = timeout.as_millis().max(1);
        match solver {
            Solver::Z3 => {
                cmd.args(["-in", "-smt2"]);
            }
            Solver::Cvc5 => {
                cmd.args(["--lang", "smt2", "--incremental", &format!("--tlimit-per={ms}")]);
            }
        }
        cmd.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped());
        let mut child = cmd.spawn().map_err(|err| {
            if err.kind() == std::io::ErrorKind::NotFound {
                format!("`{}` not found on PATH; {}", solver.binary(), solver.install_hint())
            } else {
                format!("failed to start `{}`: {err}", solver.binary())
            }
        })?;
        let stdin = child.stdin.take().ok_or("solver stdin unavailable")?;
        let stdout = BufReader::new(child.stdout.take().ok_or("solver stdout unavailable")?);
        let mut session = Session { child, stdin, stdout, transcript: record.then(String::new) };
        session.send("(set-option :produce-models true)\n")?;
        if solver == Solver::Z3 {
            session.send(&format!("(set-option :timeout {ms})\n"))?;
            session.send("(set-option :model.compact true)\n")?;
        }
        Ok(session)
    }

    /// Sends raw SMT-LIB2 commands to the solver without expecting output.
    pub fn send(&mut self, commands: &str) -> Result<(), String> {
        if let Some(log) = &mut self.transcript {
            log.push_str(commands);
        }
        self.stdin
            .write_all(commands.as_bytes())
            .map_err(|err| format!("writing to solver: {err}"))?;
        self.stdin.flush().map_err(|err| format!("flushing solver: {err}"))
    }

    pub fn push(&mut self) -> Result<(), String> {
        self.send("(push 1)\n")
    }

    pub fn pop(&mut self) -> Result<(), String> {
        self.send("(pop 1)\n")
    }

    /// Runs `(check-sat)` and parses `sat`, `unsat`, or `unknown` (with `(get-info :reason-unknown)`).
    pub fn check_sat(&mut self) -> Result<CheckSat, String> {
        self.send("(check-sat)\n")?;
        let resp = self.read_sexp()?;
        match resp.as_atom() {
            Some("sat") => Ok(CheckSat::Sat),
            Some("unsat") => Ok(CheckSat::Unsat),
            Some("unknown") => {
                self.send("(get-info :reason-unknown)\n")?;
                let info = self.read_sexp().ok();
                let reason = info
                    .and_then(|s| match s {
                        Sexp::List(mut items) if items.len() >= 2 => match items.remove(1) {
                            Sexp::Atom(r) => Some(r),
                            _ => None,
                        },
                        _ => None,
                    })
                    .unwrap_or_else(|| "unknown".to_owned());
                Ok(CheckSat::Unknown(reason))
            }
            _ => Err(format!("unexpected solver response to check-sat: {resp:?}")),
        }
    }

    /// Runs `(get-value (exprs...))` after `Sat`, returning the parsed value for each expression.
    pub fn get_values(&mut self, exprs: &[String]) -> Result<Vec<Sexp>, String> {
        if exprs.is_empty() {
            return Ok(Vec::new());
        }
        let mut cmd = String::from("(get-value (");
        for (i, e) in exprs.iter().enumerate() {
            if i > 0 {
                cmd.push(' ');
            }
            cmd.push_str(e);
        }
        cmd.push_str("))\n");
        self.send(&cmd)?;
        let resp = self.read_sexp()?;
        let Sexp::List(pairs) = resp else {
            return Err(format!("unexpected solver response to get-value: {resp:?}"));
        };
        if pairs.len() != exprs.len() {
            return Err(format!(
                "solver returned {} values for {} expressions: {pairs:?}",
                pairs.len(),
                exprs.len()
            ));
        }
        let mut out = Vec::with_capacity(pairs.len());
        for pair in pairs {
            let Sexp::List(mut items) = pair else {
                return Err(format!("expected (expr val) pair in get-value, got {pair:?}"));
            };
            if items.len() != 2 {
                return Err(format!("expected 2-element pair in get-value, got {items:?}"));
            }
            out.push(items.pop().unwrap());
        }
        Ok(out)
    }

    pub fn transcript(&self) -> Option<&str> {
        self.transcript.as_deref()
    }

    /// Reads one complete balanced S-expression from solver stdout.
    fn read_sexp(&mut self) -> Result<Sexp, String> {
        let mut buf = String::new();
        let mut depth: i32 = 0;
        let mut in_string = false;
        let mut in_quoted = false;
        let mut saw_token = false;
        loop {
            let mut line = String::new();
            let n = self
                .stdout
                .read_line(&mut line)
                .map_err(|err| format!("reading from solver: {err}"))?;
            if n == 0 {
                if buf.trim().is_empty() {
                    return Err("solver exited unexpectedly".to_owned());
                }
                break;
            }
            let bytes = line.as_bytes();
            let mut i = 0;
            while i < bytes.len() {
                let b = bytes[i];
                if in_string {
                    if b == b'"' {
                        if i + 1 < bytes.len() && bytes[i + 1] == b'"' {
                            i += 1;
                        } else {
                            in_string = false;
                        }
                    }
                } else if in_quoted {
                    if b == b'|' {
                        in_quoted = false;
                    }
                } else {
                    match b {
                        b';' => break,
                        b'"' => {
                            in_string = true;
                            saw_token = true;
                        }
                        b'|' => {
                            in_quoted = true;
                            saw_token = true;
                        }
                        b'(' => {
                            depth += 1;
                            saw_token = true;
                        }
                        b')' => {
                            depth -= 1;
                            saw_token = true;
                        }
                        b' ' | b'\t' | b'\r' | b'\n' => {}
                        _ => saw_token = true,
                    }
                }
                i += 1;
            }
            buf.push_str(&line);
            if saw_token && depth <= 0 && !in_string && !in_quoted {
                break;
            }
        }
        let (sexp, _) = sexp::parse_one(&buf)?;
        if let Sexp::List(items) = &sexp
            && items.first().and_then(Sexp::as_atom) == Some("error")
        {
            let msg = items.get(1).and_then(Sexp::as_atom).unwrap_or("solver error");
            return Err(format!("solver error: {msg}"));
        }
        Ok(sexp)
    }
}

impl Drop for Session {
    fn drop(&mut self) {
        let _ = self.stdin.write_all(b"(exit)\n");
        let _ = self.stdin.flush();
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}
