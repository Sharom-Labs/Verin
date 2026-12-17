//! OpenSymbolicRules (OSR) v1 in Cedar: reading rule files, the reference
//! rewriter the Conformance suites check, and the pinned rule data Cedar
//! ships. See docs/design/osr.md.
//!
//! Nothing here depends on Cedar's kernel: terms are plain data, so the
//! rules are compiled once per process and shared by every workspace.
//! Mapping terms to Cedar expressions belongs to the code that applies
//! them (Rubi integration in `cedar-integration`).

pub mod conformance;
pub mod data;
pub mod format;
pub mod model;
pub mod reference;
pub mod term;

pub use format::FormatError;
pub use model::{Domain, Rule, RuleSet, Status, Verification};
pub use term::{Symbol, Term};
