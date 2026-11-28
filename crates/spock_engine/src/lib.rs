//! Spock's fast engine (RFD0004): every value is an integer, a state is a few words, and every
//! worker shares one lock-free set of the states seen so far.

pub mod hash;
pub mod seen;
