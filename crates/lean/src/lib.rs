//! Certificates to Lean, the rule-to-theorem table, and the Lean server.
//!
//! Built so far: running Lean on generated theorems ([`check`]), through
//! Angreal's resident checker when it is found ([`resident`]) or in a fresh
//! Lean process, with the verdicts cached on disk ([`VerdictCache`]). Callers (the checking crate)
//! write each claim as a [`LeanClaim`]: a theorem statement and its proof.
//! A claim is accepted only when Lean exits 0 on a file holding it and
//! reports that its proof uses only Lean's standard axioms (`propext`,
//! `Classical.choice`, `Quot.sound`), as `Verin/Audit.lean` demands of the
//! rule library: no `sorry`, no extra axioms, no `native_decide`.

mod cache;
mod claims;
mod hash;
mod output;
mod project;
pub mod resident;
mod run;
pub mod translation;

pub use cache::VerdictCache;
pub use claims::{LeanClaim, Verdict};
pub use output::standard_axioms_only;
pub use project::{LeanProject, PROJECT_VARIABLE};
pub use resident::{ResidentChecker, stop_resident_checker};
pub use run::{Checked, check, check_fresh, check_resident};

/// Why Lean could not be run at all (individual claims are rejected with a
/// [`Verdict`] instead).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LeanError(pub String);

impl std::fmt::Display for LeanError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for LeanError {}
