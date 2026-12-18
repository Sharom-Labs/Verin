//! OpenSymbolicRules (OSR) v1 in Verin: reading rule files, the reference
//! rewriter the Conformance suites check, and the pinned rule data Verin
//! ships. See docs/design/osr.md.
//!
//! Nothing here depends on Verin's kernel: terms are plain data, so the
//! rules are compiled once per process and shared by every workspace.
//! Mapping terms to Verin expressions belongs to the code that applies
//! them (Rubi integration in `verin-integration`).

pub mod conformance;
pub mod data;
pub mod format;
pub mod model;
pub mod reference;
pub mod term;

pub use format::FormatError;
pub use model::{Domain, Rule, RuleSet, Status, Verification};
pub use term::{Symbol, Term};
