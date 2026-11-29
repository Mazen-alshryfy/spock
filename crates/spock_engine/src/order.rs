//! TLC's order on words, the interpreter's `Value::cmp`: kinds by tag; booleans, integers,
//! and strings and model values alphabetically; sets, sequences and functions shorter first,
//! then element by element; records by length, then field names, then values. Equal words
//! are equal values, so only words that differ are looked into.

use std::cmp::Ordering;

use crate::{
    store::Store,
    word::{Tag, Word},
};

pub(crate) fn cmp(store: &Store, a: Word, b: Word) -> Ordering {
    if a == b {
        return Ordering::Equal;
    }
    let (ta, tb) = (a.tag(), b.tag());
    if ta != tb {
        return ta.cmp(&tb);
    }
    match ta {
        Tag::Bool => a.raw().cmp(&b.raw()),
        Tag::Int => a.as_int().cmp(&b.as_int()),
        Tag::Str | Tag::Model => a.as_text().cmp(&b.as_text()),
        Tag::Set | Tag::Seq | Tag::Fcn => {
            let (x, y) = (store.words(a), store.words(b));
            x.len().cmp(&y.len()).then_with(|| cmp_all(store, x, y))
        }
        Tag::Record => {
            let (x, y) = (store.words(a), store.words(b));
            x.len().cmp(&y.len()).then_with(|| {
                let names = x.iter().step_by(2).zip(y.iter().step_by(2));
                for (m, n) in names {
                    let o = cmp(store, *m, *n);
                    if o.is_ne() {
                        return o;
                    }
                }
                let values = x.iter().skip(1).step_by(2).zip(y.iter().skip(1).step_by(2));
                for (v, w) in values {
                    let o = cmp(store, *v, *w);
                    if o.is_ne() {
                        return o;
                    }
                }
                Ordering::Equal
            })
        }
        // Lazy sets are never canonical; they compare as the interpreter's derived order does.
        Tag::Lazy => {
            let ((ka, x), (kb, y)) = (store.get(a), store.get(b));
            (ka as u8).cmp(&(kb as u8)).then_with(|| cmp_all(store, x, y))
        }
    }
}

fn cmp_all(store: &Store, x: &[Word], y: &[Word]) -> Ordering {
    for (a, b) in x.iter().zip(y) {
        let o = cmp(store, *a, *b);
        if o.is_ne() {
            return o;
        }
    }
    x.len().cmp(&y.len())
}
