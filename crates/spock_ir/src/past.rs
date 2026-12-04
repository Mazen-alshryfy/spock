//! Closed history predicates, interpreted at a position in a path (`TypedTLA/Past.lean`).
use serde::{Deserialize, Serialize};

use crate::{FnId, Temporal};

#[derive(Serialize, Deserialize, Debug, Clone, PartialEq, Eq)]
pub enum PastFormula {
    State(FnId),
    Not(Box<Self>),
    And(Box<Self>, Box<Self>),
    Or(Box<Self>, Box<Self>),
    Implies(Box<Self>, Box<Self>),
    Once(Box<Self>),
    Historically(Box<Self>),
    Since(Box<Self>, Box<Self>),
    Previously(Box<Self>),
    WeakPreviously(Box<Self>),
    PrevDistinct(Box<Self>),
}

impl PastFormula {
    /// Preorder, with the depth of each node (the root is at depth one).
    pub fn nodes(&self) -> impl Iterator<Item = (&Self, usize)> {
        let mut todo = vec![(self, 1)];
        std::iter::from_fn(move || {
            let (node, depth) = todo.pop()?;
            match node {
                Self::State(_) => {}
                Self::Not(p)
                | Self::Once(p)
                | Self::Historically(p)
                | Self::Previously(p)
                | Self::WeakPreviously(p)
                | Self::PrevDistinct(p) => todo.push((p, depth + 1)),
                Self::And(p, q) | Self::Or(p, q) | Self::Implies(p, q) | Self::Since(p, q) => {
                    todo.push((q, depth + 1));
                    todo.push((p, depth + 1));
                }
            }
            Some((node, depth))
        })
    }

    pub fn check_depth(&self) -> Result<(), &'static str> {
        let limit = if cfg!(target_arch = "wasm32") { 32 } else { 128 };
        if self.nodes().any(|(_, depth)| depth > limit) {
            Err("past-time formula is nested too deeply")
        } else {
            Ok(())
        }
    }

    pub(crate) fn into_children(self, mut child: impl FnMut(Self)) {
        match self {
            Self::State(_) => {}
            Self::Not(p)
            | Self::Once(p)
            | Self::Historically(p)
            | Self::Previously(p)
            | Self::WeakPreviously(p)
            | Self::PrevDistinct(p) => child(*p),
            Self::And(p, q) | Self::Or(p, q) | Self::Implies(p, q) | Self::Since(p, q) => {
                child(*p);
                child(*q);
            }
        }
    }
}

impl Temporal {
    /// The history predicate of a whole-property `always(history)`. Only this fragment
    /// can run on the pure-past safety product rather than a general LTL+past automaton.
    pub fn past_safety(&self) -> Option<&PastFormula> {
        if let Self::Always(p) = self
            && let Self::Past(tree) = p.as_ref()
        {
            Some(tree)
        } else {
            None
        }
    }

    /// A history predicate at any level of the temporal tree (including invalid placements).
    pub fn contains_past(&self) -> bool {
        let mut todo = vec![self];
        while let Some(formula) = todo.pop() {
            match formula {
                Self::Past(_) => return true,
                Self::Always(p)
                | Self::Eventually(p)
                | Self::Not(p)
                | Self::Any(_, _, p)
                | Self::All(_, _, p) => todo.push(p),
                Self::Implies(p, q) | Self::LeadsTo(p, q) => {
                    todo.push(q);
                    todo.push(p);
                }
                Self::And(ps) | Self::Or(ps) => todo.extend(ps),
                Self::State(..) | Self::Step(..) | Self::Branch(_) => {}
            }
        }
        false
    }
}
