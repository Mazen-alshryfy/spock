//! Values as machine words (RFD0004).
//!
//! A word is a tag and a payload. Booleans, integers, strings and model values are the
//! payload itself. Sets, functions and lazy sets are ids into the [`crate::store::Store`],
//! which keeps one copy of each distinct value, so two values are equal exactly when their
//! words are.
//!
//! Tags are ordered as the interpreter orders kinds of values (`Value::rank`), so comparing
//! two words of different kinds is comparing their tags.

use std::{
    cell::RefCell,
    collections::HashMap,
    sync::{Mutex, OnceLock},
};

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[repr(transparent)]
pub struct Word(u64);

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
#[repr(u8)]
pub enum Tag {
    Bool = 0,
    Int = 1,
    Str = 2,
    Model = 3,
    Set = 4,
    /// A function with domain `1..n`: a tuple or a sequence. `<<>>` is every empty function.
    Seq = 5,
    /// A function whose domain is a nonempty set of strings.
    Record = 6,
    /// Any other function.
    Fcn = 7,
    /// A set kept symbolic until it must be enumerated. Never stored in a state.
    Lazy = 8,
}

const TAG_SHIFT: u32 = 56;
const PAYLOAD: u64 = (1 << TAG_SHIFT) - 1;

impl Word {
    pub const FALSE: Word = Word(0);
    pub const TRUE: Word = Word(1);

    pub const fn bool(b: bool) -> Word {
        Word(b as u64)
    }

    /// TLC's integers are 32-bit (`IntValue.val`), and so are spock's compiled ones.
    pub const fn int(n: i32) -> Word {
        Word(((Tag::Int as u64) << TAG_SHIFT) | (n as u32 as u64))
    }

    /// A word for a compound value: `tag` is `Set`, `Seq`, `Record`, `Fcn` or `Lazy`.
    pub(crate) const fn compound(tag: Tag, id: u64) -> Word {
        Word(((tag as u64) << TAG_SHIFT) | id)
    }

    pub fn str(text: &str) -> Word {
        Word(((Tag::Str as u64) << TAG_SHIFT) | cell(text) as *const &str as u64)
    }

    pub fn model(name: &str) -> Word {
        Word(((Tag::Model as u64) << TAG_SHIFT) | cell(name) as *const &str as u64)
    }

    pub fn tag(self) -> Tag {
        match self.0 >> TAG_SHIFT {
            0 => Tag::Bool,
            1 => Tag::Int,
            2 => Tag::Str,
            3 => Tag::Model,
            4 => Tag::Set,
            5 => Tag::Seq,
            6 => Tag::Record,
            7 => Tag::Fcn,
            8 => Tag::Lazy,
            tag => unreachable!("a word with tag {tag}"),
        }
    }

    pub fn as_bool(self) -> Option<bool> {
        match self.0 {
            0 => Some(false),
            1 => Some(true),
            _ => None,
        }
    }

    pub fn as_int(self) -> Option<i32> {
        (self.tag() == Tag::Int).then_some(self.0 as u32 as i32)
    }

    /// The text of a string or the name of a model value.
    pub fn as_text(self) -> Option<&'static str> {
        match self.tag() {
            // SAFETY: a string or model value's payload is the address of a cell `cell`
            // leaked, so it is valid for the whole program.
            Tag::Str | Tag::Model => Some(unsafe { *((self.0 & PAYLOAD) as *const &'static str) }),
            _ => None,
        }
    }

    /// The store id of a compound value.
    pub(crate) fn id(self) -> u64 {
        self.0 & PAYLOAD
    }

    pub fn is_compound(self) -> bool {
        self.tag() >= Tag::Set
    }

    pub fn raw(self) -> u64 {
        self.0
    }
}

impl std::fmt::Debug for Word {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.tag() {
            Tag::Bool => write!(f, "{}", self.0 == 1),
            Tag::Int => write!(f, "{}", self.as_int().unwrap()),
            Tag::Str => write!(f, "{:?}", self.as_text().unwrap()),
            Tag::Model => write!(f, "{}", self.as_text().unwrap()),
            tag => write!(f, "{tag:?}#{}", self.id()),
        }
    }
}

/// The one cell holding this text, leaked, so a string's word is a thin pointer to it and
/// the same text always gives the same word.
///
/// Each thread remembers the cells it has used, so workers turning strings into words don't
/// contend for the lock on every one.
fn cell(text: &str) -> &'static &'static str {
    type Cells = HashMap<&'static str, &'static &'static str>;
    thread_local! {
        static NEAR: RefCell<Cells> = RefCell::default();
    }
    if let Some(cell) = NEAR.with_borrow(|near| near.get(text).copied()) {
        return cell;
    }
    static CELLS: OnceLock<Mutex<Cells>> = OnceLock::new();
    let cell = {
        let mut cells = CELLS.get_or_init(Default::default).lock().expect("the string cells");
        match cells.get(text) {
            Some(cell) => *cell,
            None => {
                let text: &'static str = spock_eval::value::intern(text);
                let cell: &'static &'static str = Box::leak(Box::new(text));
                cells.insert(text, cell);
                cell
            }
        }
    };
    NEAR.with_borrow_mut(|near| near.insert(*cell, cell));
    cell
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn immediates_round_trip() {
        for n in [0, 1, -1, i32::MAX, i32::MIN] {
            assert_eq!(Word::int(n).as_int(), Some(n));
            assert_eq!(Word::int(n).tag(), Tag::Int);
        }
        assert_eq!(Word::TRUE.as_bool(), Some(true));
        assert_eq!(Word::bool(false), Word::FALSE);
        assert_eq!(Word::str("ack").as_text(), Some("ack"));
        assert_eq!(Word::model("p1").tag(), Tag::Model);
    }

    #[test]
    fn the_same_text_is_the_same_word() {
        let owned = String::from("req");
        assert_eq!(Word::str(&owned), Word::str("req"));
        assert_ne!(Word::str("req"), Word::model("req"));
    }

    #[test]
    fn kinds_are_ordered_by_tag() {
        assert!(Word::TRUE.tag() < Word::int(0).tag());
        assert!(Word::int(5).tag() < Word::str("a").tag());
        assert!(Word::str("a").tag() < Word::model("a").tag());
    }
}
