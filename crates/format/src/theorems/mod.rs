//! The theorems of Cedar's Lean rule library, by full name. A certificate
//! citing a name not listed here is invalid: it cites something that does
//! not exist. The list is generated from `lean/Cedar/Rules` by
//! `just lean-theorems`, and a test keeps it current.

mod known;

pub use known::{KNOWN_THEOREMS, RULE_MODULES};

/// Whether `name` (such as `Cedar.Rules.exponentOne`) is a theorem in
/// Cedar's Lean rule library.
pub fn is_known_theorem(name: &str) -> bool {
    KNOWN_THEOREMS.binary_search(&name).is_ok()
}
