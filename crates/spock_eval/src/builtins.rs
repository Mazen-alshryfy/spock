//! The operators TLA+ and its standard modules define, with TLC's meaning.

use std::cmp::Ordering;

use crate::{
    env::{Cx, Env, Slot},
    error::{EvalError, Result},
    eval::{Interp, values_equal},
    ir::{Builtin, Expr},
    value::{FALSE, LazySet, TRUE, Value},
};

fn overflow(what: &str) -> EvalError {
    EvalError::new(format!("integer overflow in {what}"))
}

/// Floor division, as TLC's `\div`.
fn floor_div(a: i64, b: i64) -> Option<i64> {
    let q = a.checked_div(b)?;
    if a % b != 0 && ((a < 0) != (b < 0)) { q.checked_sub(1) } else { Some(q) }
}

/// `s \cup t`, `s \cap t` or `s \ t` of two enumerated sets. Both are sorted, so one pass
/// over them gives the result sorted, and adding or removing one element, as `msgs \cup {m}`
/// does, is a binary search.
fn merge_sets(b: Builtin, s: &[Value], t: &[Value]) -> Value {
    use Builtin::{Cap, Cup, SetMinus};
    match (b, s, t) {
        (Cup, s, [x]) | (Cup, [x], s) => match s.binary_search(x) {
            Ok(_) => return Value::Set(s.into()),
            Err(at) => {
                let mut out = Vec::with_capacity(s.len() + 1);
                out.extend_from_slice(&s[..at]);
                out.push(x.clone());
                out.extend_from_slice(&s[at..]);
                return Value::Set(out.into());
            }
        },
        (SetMinus, s, [x]) => match s.binary_search(x) {
            Ok(at) => {
                let mut out = Vec::with_capacity(s.len() - 1);
                out.extend_from_slice(&s[..at]);
                out.extend_from_slice(&s[at + 1..]);
                return Value::Set(out.into());
            }
            Err(_) => return Value::Set(s.into()),
        },
        _ => {}
    }
    let mut out = Vec::with_capacity(match b {
        Cup => s.len() + t.len(),
        Cap => s.len().min(t.len()),
        _ => s.len(),
    });
    let (mut i, mut j) = (0, 0);
    while i < s.len() && j < t.len() {
        match s[i].cmp(&t[j]) {
            Ordering::Less => {
                if matches!(b, Cup | SetMinus) {
                    out.push(s[i].clone());
                }
                i += 1;
            }
            Ordering::Greater => {
                if matches!(b, Cup) {
                    out.push(t[j].clone());
                }
                j += 1;
            }
            Ordering::Equal => {
                if matches!(b, Cup | Cap) {
                    out.push(s[i].clone());
                }
                i += 1;
                j += 1;
            }
        }
    }
    if matches!(b, Cup | SetMinus) {
        out.extend_from_slice(&s[i..]);
    }
    if matches!(b, Cup) {
        out.extend_from_slice(&t[j..]);
    }
    Value::Set(out.into())
}

impl Interp {
    pub(crate) fn builtin(
        &self,
        b: Builtin,
        args: &'static [Expr],
        env: &Env,
        cx: Cx,
    ) -> Result<Value> {
        match b {
            Builtin::Implies => {
                if !self.eval_bool(&args[0], env, cx)? {
                    return Ok(TRUE);
                }
                Ok(Value::Bool(self.eval_bool(&args[1], env, cx)?))
            }
            // Membership is tested against the set's expression, so a set that can't be
            // enumerated, as `{n \in Nat : n > 0}`, still has members (TLC's `SetPredValue`).
            Builtin::In | Builtin::NotIn => {
                let x = self.eval(&args[0], env, cx)?.normalize()?;
                let member = self.member(&x, &args[1], env, cx)?;
                Ok(Value::Bool(member == (b == Builtin::In)))
            }
            Builtin::Subseteq => {
                for x in self.eval(&args[0], env, cx)?.elements()?.iter() {
                    if !self.member(x, &args[1], env, cx)? {
                        return Ok(FALSE);
                    }
                }
                Ok(TRUE)
            }
            Builtin::SelectSeq => {
                let s = self.eval(&args[0], env, cx)?;
                let test = self.op_arg(&args[1], env)?;
                let mut kept = Vec::new();
                for e in s.as_seq()?.iter() {
                    if self.apply_op(&test, vec![Slot::Value(e.clone())], cx)?.as_bool()? {
                        kept.push(e.clone());
                    }
                }
                Ok(Value::seq(kept))
            }
            Builtin::SortSeq => {
                let s = self.eval(&args[0], env, cx)?;
                let less = self.op_arg(&args[1], env)?;
                let mut elements = s.as_seq()?.to_vec();
                let mut failed = None;
                elements.sort_by(|a, b| {
                    if a == b || failed.is_some() {
                        return Ordering::Equal;
                    }
                    let call = self.apply_op(
                        &less,
                        vec![Slot::Value(a.clone()), Slot::Value(b.clone())],
                        cx,
                    );
                    match call.and_then(|v| v.as_bool()) {
                        Ok(true) => Ordering::Less,
                        Ok(false) => Ordering::Greater,
                        Err(err) => {
                            failed = Some(err);
                            Ordering::Equal
                        }
                    }
                });
                match failed {
                    Some(err) => Err(err),
                    None => Ok(Value::seq(elements)),
                }
            }
            _ => {
                let mut values = Vec::with_capacity(args.len());
                for arg in args {
                    values.push(self.eval(arg, env, cx)?);
                }
                self.apply_builtin(b, values)
            }
        }
    }

    /// A built-in applied to values. The ones that take operators can't be.
    pub fn apply_builtin(&self, b: Builtin, args: Vec<Value>) -> Result<Value> {
        use Builtin::*;
        let int = |i: usize| args[i].as_int();
        let boolean = |i: usize| args[i].as_bool();
        Ok(match b {
            Not => Value::Bool(!boolean(0)?),
            Implies => Value::Bool(!boolean(0)? || boolean(1)?),
            Equiv => Value::Bool(boolean(0)? == boolean(1)?),
            Eq => Value::Bool(values_equal(&args[0], &args[1])?),
            Neq => Value::Bool(!values_equal(&args[0], &args[1])?),
            In => Value::Bool(args[1].contains(&args[0])?),
            NotIn => Value::Bool(!args[1].contains(&args[0])?),
            Subseteq => Value::Bool(args[0].is_subset_of(&args[1])?),
            Supseteq => Value::Bool(args[1].is_subset_of(&args[0])?),
            ProperSubset => {
                Value::Bool(args[0].is_subset_of(&args[1])? && !values_equal(&args[0], &args[1])?)
            }
            ProperSupset => {
                Value::Bool(args[1].is_subset_of(&args[0])? && !values_equal(&args[0], &args[1])?)
            }
            Cup | Cap | SetMinus if let (Value::Set(s), Value::Set(t)) = (&args[0], &args[1]) => {
                merge_sets(b, s, t)
            }
            Cup | Cap | SetMinus => {
                let (s, t) = (args[0].clone(), args[1].clone());
                let lazy = match b {
                    Cup => LazySet::Union(s, t),
                    Cap => LazySet::Intersection(s, t),
                    _ => LazySet::Difference(s, t),
                };
                let lazy = Value::lazy(lazy);
                // Kept lazy only when it can't be enumerated, as `Nat \ {0}`.
                if lazy.is_finite_set()? { lazy.normalize()? } else { lazy }
            }
            Powerset => Value::lazy(LazySet::Subset(args[0].clone())),
            BigUnion => {
                let mut elements = Vec::new();
                for set in args[0].elements()?.iter() {
                    elements.extend(set.elements()?.iter().cloned());
                }
                Value::set(elements)
            }
            Domain => args[0].domain()?,
            Boolean => Value::set(vec![FALSE, TRUE]),
            StringSet => Value::lazy(LazySet::Strings),
            Plus => Value::Int(int(0)?.checked_add(int(1)?).ok_or_else(|| overflow("+"))?),
            Minus => Value::Int(int(0)?.checked_sub(int(1)?).ok_or_else(|| overflow("-"))?),
            Times => Value::Int(int(0)?.checked_mul(int(1)?).ok_or_else(|| overflow("*"))?),
            Exp => {
                let exponent = int(1)?;
                let exponent = u32::try_from(exponent).map_err(|_| {
                    EvalError::new(format!(
                        "the exponent of ^ must be a natural number, not {exponent}"
                    ))
                })?;
                Value::Int(int(0)?.checked_pow(exponent).ok_or_else(|| overflow("^"))?)
            }
            Div => {
                let divisor = int(1)?;
                if divisor == 0 {
                    return Err(EvalError::new("division by zero in \\div"));
                }
                Value::Int(floor_div(int(0)?, divisor).ok_or_else(|| overflow("\\div"))?)
            }
            Mod => {
                let modulus = int(1)?;
                if modulus <= 0 {
                    return Err(EvalError::new(format!(
                        "the second argument of % must be positive, not {modulus}"
                    )));
                }
                Value::Int(int(0)?.rem_euclid(modulus))
            }
            Neg => Value::Int(int(0)?.checked_neg().ok_or_else(|| overflow("-"))?),
            Lt => Value::Bool(int(0)? < int(1)?),
            Gt => Value::Bool(int(0)? > int(1)?),
            Le => Value::Bool(int(0)? <= int(1)?),
            Ge => Value::Bool(int(0)? >= int(1)?),
            Range => Value::lazy(LazySet::Interval(int(0)?, int(1)?)),
            Nat => Value::lazy(LazySet::Nat),
            Int => Value::lazy(LazySet::Int),
            Seq => Value::lazy(LazySet::Seqs(args[0].clone())),
            Len => Value::Int(args[0].as_seq()?.len() as i64),
            Concat => {
                let mut elements = args[0].as_seq()?.to_vec();
                elements.extend(args[1].as_seq()?.iter().cloned());
                Value::seq(elements)
            }
            Append => {
                let mut elements = args[0].as_seq()?.to_vec();
                elements.push(args[1].clone().normalize()?);
                Value::seq(elements)
            }
            Head => match args[0].as_seq()?.first() {
                Some(first) => first.clone(),
                None => return Err(EvalError::new("Head of the empty sequence")),
            },
            Tail => match args[0].as_seq()?.split_first() {
                Some((_, rest)) => Value::seq(rest.to_vec()),
                None => return Err(EvalError::new("Tail of the empty sequence")),
            },
            SubSeq => {
                let s = args[0].as_seq()?;
                let (m, n) = (int(1)?, int(2)?);
                if m > n {
                    Value::seq(Vec::new())
                } else if m < 1 || n > s.len() as i64 {
                    return Err(EvalError::new(format!(
                        "SubSeq({}, {m}, {n}) is out of range",
                        args[0]
                    )));
                } else {
                    Value::seq(s[(m - 1) as usize..n as usize].to_vec())
                }
            }
            SelectSeq | SortSeq => {
                return Err(EvalError::new(
                    "an operator that takes an operator can't be applied to values",
                ));
            }
            IsFiniteSet => Value::Bool(args[0].is_finite_set()?),
            Cardinality => Value::Int(args[0].cardinality()? as i64),
            Print => {
                eprintln!("{}", args[0]);
                args[1].clone()
            }
            PrintT => {
                eprintln!("{}", args[0]);
                TRUE
            }
            Assert => {
                if !boolean(0)? {
                    return Err(EvalError::new(format!("assertion failed: {}", args[1])));
                }
                TRUE
            }
            JavaTime => {
                let now = std::time::SystemTime::now()
                    .duration_since(std::time::UNIX_EPOCH)
                    .unwrap_or_default();
                Value::Int(now.as_secs() as i64)
            }
            SingletonFn => {
                Value::function(vec![(args[0].clone().normalize()?, args[1].clone().normalize()?)])
            }
            MergeFn => {
                let mut pairs = args[0].pairs()?;
                for (k, v) in args[1].pairs()? {
                    if !args[0].in_domain(&k) {
                        pairs.push((k, v));
                    }
                }
                Value::function(pairs)
            }
            Permutations => {
                let elements = args[0].elements()?;
                let mut permutations = Vec::new();
                let mut order: Vec<usize> = (0..elements.len()).collect();
                permute(&mut order, 0, &mut |order| {
                    let pairs = elements
                        .iter()
                        .cloned()
                        .zip(order.iter().map(|&i| elements[i].clone()))
                        .collect();
                    permutations.push(Value::function(pairs));
                });
                Value::set(permutations)
            }
            RandomElement => match args[0].elements()?.first() {
                Some(first) => first.clone(),
                None => return Err(EvalError::new("RandomElement of the empty set")),
            },
            ToString => Value::str(&args[0].to_string()),
            TLCEval => args[0].clone(),
        })
    }
}

/// Calls `f` with every ordering of `order[k..]`, keeping `order[..k]`.
fn permute(order: &mut Vec<usize>, k: usize, f: &mut dyn FnMut(&[usize])) {
    if k == order.len() {
        f(order);
        return;
    }
    for i in k..order.len() {
        order.swap(k, i);
        permute(order, k + 1, f);
        order.swap(k, i);
    }
}
