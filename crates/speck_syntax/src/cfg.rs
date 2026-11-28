//! TLC's model configuration files (`.cfg`): which constants have which values, and what to
//! check.

use crate::{ast::Name, span::Span};

#[derive(Debug, Clone, Default)]
pub struct Config {
    pub constants: Vec<ConstantBinding>,
    pub init: Option<Name>,
    pub next: Option<Name>,
    pub specification: Option<Name>,
    pub invariants: Vec<Name>,
    pub properties: Vec<Name>,
    pub constraints: Vec<Name>,
    pub action_constraints: Vec<Name>,
    pub symmetry: Option<Name>,
    pub view: Option<Name>,
    pub alias: Option<Name>,
    pub postconditions: Vec<Name>,
    pub check_deadlock: Option<bool>,
}

#[derive(Debug, Clone)]
pub enum ConstantBinding {
    /// `N = 3`, `Procs = {p1, p2}`.
    Value { name: Name, value: CfgValue },
    /// `N <- MCN`: the constant is the definition `MCN`.
    Substitution { name: Name, with: Name },
}

/// A value written in a config file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CfgValue {
    Number(i64),
    String(String),
    Bool(bool),
    /// A name that isn't a number, string or boolean: a model value.
    ModelValue(String),
    Set(Vec<CfgValue>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CfgError {
    pub message: String,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Tok {
    Word(String),
    Number(i64),
    String(String),
    Punct(&'static str),
    Eof,
}

const SECTIONS: &[&str] = &[
    "CONSTANT",
    "CONSTANTS",
    "INIT",
    "NEXT",
    "SPECIFICATION",
    "INVARIANT",
    "INVARIANTS",
    "PROPERTY",
    "PROPERTIES",
    "CONSTRAINT",
    "CONSTRAINTS",
    "ACTION_CONSTRAINT",
    "ACTION_CONSTRAINTS",
    "SYMMETRY",
    "VIEW",
    "ALIAS",
    "POSTCONDITION",
    "CHECK_DEADLOCK",
];

fn tokenize(source: &str) -> Result<Vec<(Tok, Span)>, CfgError> {
    let bytes = source.as_bytes();
    let mut tokens = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        let c = bytes[i];
        let start = i;
        match c {
            b' ' | b'\t' | b'\r' | b'\n' => i += 1,
            b'\\' if bytes.get(i + 1) == Some(&b'*') => {
                while i < bytes.len() && bytes[i] != b'\n' {
                    i += 1;
                }
            }
            b'(' if bytes.get(i + 1) == Some(&b'*') => {
                let mut depth = 0;
                while i < bytes.len() {
                    if bytes[i] == b'(' && bytes.get(i + 1) == Some(&b'*') {
                        depth += 1;
                        i += 2;
                    } else if bytes[i] == b'*' && bytes.get(i + 1) == Some(&b')') {
                        depth -= 1;
                        i += 2;
                        if depth == 0 {
                            break;
                        }
                    } else {
                        i += 1;
                    }
                }
            }
            b'-' if bytes.get(i + 1).is_some_and(u8::is_ascii_digit) => {
                i += 1;
                while i < bytes.len() && bytes[i].is_ascii_digit() {
                    i += 1;
                }
                tokens.push((Tok::Number(number(source, start, i)?), Span::new(start, i)));
            }
            b'0'..=b'9' => {
                while i < bytes.len() && bytes[i].is_ascii_digit() {
                    i += 1;
                }
                if i < bytes.len() && (bytes[i].is_ascii_alphabetic() || bytes[i] == b'_') {
                    while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                        i += 1;
                    }
                    tokens.push((Tok::Word(source[start..i].to_string()), Span::new(start, i)));
                } else {
                    tokens.push((Tok::Number(number(source, start, i)?), Span::new(start, i)));
                }
            }
            b'"' => {
                i += 1;
                let mut text = String::new();
                while i < bytes.len() && bytes[i] != b'"' {
                    if bytes[i] == b'\\' && i + 1 < bytes.len() {
                        i += 1;
                    }
                    let ch = source[i..].chars().next().unwrap_or('\0');
                    text.push(ch);
                    i += ch.len_utf8();
                }
                i += 1;
                tokens.push((Tok::String(text), Span::new(start, i)));
            }
            c if c.is_ascii_alphabetic() || c == b'_' => {
                while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                    i += 1;
                }
                tokens.push((Tok::Word(source[start..i].to_string()), Span::new(start, i)));
            }
            _ => {
                let punct = ["<-", "=", "{", "}", ",", "[", "]"]
                    .into_iter()
                    .find(|p| source[i..].starts_with(p));
                let Some(punct) = punct else {
                    return Err(CfgError {
                        message: format!("unexpected character `{}`", c as char),
                        span: Span::new(i, i + 1),
                    });
                };
                i += punct.len();
                tokens.push((Tok::Punct(punct), Span::new(start, i)));
            }
        }
    }
    tokens.push((Tok::Eof, Span::new(bytes.len(), bytes.len())));
    Ok(tokens)
}

fn number(source: &str, start: usize, end: usize) -> Result<i64, CfgError> {
    source[start..end].parse().map_err(|_| CfgError {
        message: format!("number `{}` is too large", &source[start..end]),
        span: Span::new(start, end),
    })
}

/// Parses a TLC configuration file.
pub fn parse_config(source: &str) -> Result<Config, CfgError> {
    let tokens = tokenize(source)?;
    let mut p = CfgParser { tokens, pos: 0 };
    let mut config = Config::default();
    while !p.at_eof() {
        let (section, span) = p.word()?;
        match section.as_str() {
            "CONSTANT" | "CONSTANTS" => {
                while p.at_name() {
                    config.constants.push(p.binding()?);
                }
            }
            "INIT" => config.init = Some(p.name()?),
            "NEXT" => config.next = Some(p.name()?),
            "SPECIFICATION" => config.specification = Some(p.name()?),
            "INVARIANT" | "INVARIANTS" => config.invariants.extend(p.names()),
            "PROPERTY" | "PROPERTIES" => config.properties.extend(p.names()),
            "CONSTRAINT" | "CONSTRAINTS" => config.constraints.extend(p.names()),
            "ACTION_CONSTRAINT" | "ACTION_CONSTRAINTS" => config.action_constraints.extend(p.names()),
            "SYMMETRY" => config.symmetry = Some(p.name()?),
            "VIEW" => config.view = Some(p.name()?),
            "ALIAS" => config.alias = Some(p.name()?),
            "POSTCONDITION" => config.postconditions.extend(p.names()),
            "CHECK_DEADLOCK" => {
                let (value, span) = p.word()?;
                config.check_deadlock = Some(match value.as_str() {
                    "TRUE" => true,
                    "FALSE" => false,
                    _ => return Err(CfgError { message: "expected TRUE or FALSE".into(), span }),
                });
            }
            other => {
                return Err(CfgError { message: format!("unknown config section `{other}`"), span });
            }
        }
    }
    Ok(config)
}

struct CfgParser {
    tokens: Vec<(Tok, Span)>,
    pos: usize,
}

impl CfgParser {
    fn peek(&self) -> &Tok {
        &self.tokens[self.pos].0
    }

    fn span(&self) -> Span {
        self.tokens[self.pos].1
    }

    fn bump(&mut self) -> (Tok, Span) {
        let token = self.tokens[self.pos].clone();
        if self.pos < self.tokens.len() - 1 {
            self.pos += 1;
        }
        token
    }

    fn at_eof(&self) -> bool {
        *self.peek() == Tok::Eof
    }

    /// Whether the next token is a name, not the start of the next section.
    fn at_name(&self) -> bool {
        matches!(self.peek(), Tok::Word(w) if !SECTIONS.contains(&w.as_str()))
    }

    fn error<T>(&self, message: &str) -> Result<T, CfgError> {
        Err(CfgError { message: message.into(), span: self.span() })
    }

    fn word(&mut self) -> Result<(String, Span), CfgError> {
        match self.bump() {
            (Tok::Word(w), span) => Ok((w, span)),
            (_, span) => Err(CfgError { message: "expected a name".into(), span }),
        }
    }

    fn name(&mut self) -> Result<Name, CfgError> {
        if !self.at_name() {
            return self.error("expected a name");
        }
        let (text, span) = self.word()?;
        Ok(Name { text, span })
    }

    fn names(&mut self) -> Vec<Name> {
        let mut names = Vec::new();
        while self.at_name() {
            if let Ok(name) = self.name() {
                names.push(name);
            }
        }
        names
    }

    fn binding(&mut self) -> Result<ConstantBinding, CfgError> {
        let name = self.name()?;
        match self.bump() {
            (Tok::Punct("="), _) => Ok(ConstantBinding::Value { name, value: self.value()? }),
            (Tok::Punct("<-"), _) => {
                // `N <- [Module] Def` names the module the definition is in; speck resolves it
                // by name.
                if *self.peek() == Tok::Punct("[") {
                    self.bump();
                    self.name()?;
                    if self.bump().0 != Tok::Punct("]") {
                        return self.error("expected `]`");
                    }
                }
                Ok(ConstantBinding::Substitution { name, with: self.name()? })
            }
            (_, span) => Err(CfgError { message: "expected `=` or `<-`".into(), span }),
        }
    }

    fn value(&mut self) -> Result<CfgValue, CfgError> {
        match self.bump() {
            (Tok::Number(n), _) => Ok(CfgValue::Number(n)),
            (Tok::String(s), _) => Ok(CfgValue::String(s)),
            (Tok::Word(w), _) if w == "TRUE" => Ok(CfgValue::Bool(true)),
            (Tok::Word(w), _) if w == "FALSE" => Ok(CfgValue::Bool(false)),
            (Tok::Word(w), _) => Ok(CfgValue::ModelValue(w)),
            (Tok::Punct("{"), _) => {
                let mut items = Vec::new();
                if *self.peek() == Tok::Punct("}") {
                    self.bump();
                    return Ok(CfgValue::Set(items));
                }
                loop {
                    items.push(self.value()?);
                    match self.bump() {
                        (Tok::Punct(","), _) => continue,
                        (Tok::Punct("}"), _) => return Ok(CfgValue::Set(items)),
                        (_, span) => {
                            return Err(CfgError { message: "expected `,` or `}`".into(), span });
                        }
                    }
                }
            }
            (_, span) => Err(CfgError { message: "expected a value".into(), span }),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_tlc_configs() {
        let config = parse_config(
            "\\* comment\nCONSTANTS\n  RM = {r1, r2}\n  N = -3\n  Max <- MCMax\n  None = None\n\
             INVARIANT PCTypeOK Other\nSPECIFICATION PCSpec\nCHECK_DEADLOCK FALSE\n",
        )
        .unwrap();
        assert_eq!(config.constants.len(), 4);
        assert!(matches!(&config.constants[0], ConstantBinding::Value { value: CfgValue::Set(v), .. } if v.len() == 2));
        assert!(matches!(&config.constants[1], ConstantBinding::Value { value: CfgValue::Number(-3), .. }));
        assert!(matches!(&config.constants[2], ConstantBinding::Substitution { with, .. } if with.text == "MCMax"));
        assert_eq!(config.invariants.len(), 2);
        assert_eq!(config.specification.unwrap().text, "PCSpec");
        assert_eq!(config.check_deadlock, Some(false));
    }
}
