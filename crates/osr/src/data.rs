//! The pinned rule data Cedar ships, in the compact form
//! (`format::compact`), written by `just osr-import` from a pinned OSR
//! file. Each file's header records where it came from: repository,
//! commit, path, the file's SHA-256, and the selection.

use std::collections::BTreeMap;
use std::sync::OnceLock;

use crate::format::compact;
use crate::model::RuleSet;

/// The Rubi integration rules of OpenSymbolicRules/Integration (`v1/`),
/// those certified over ℝ or ℂ, in the `default` profile's order.
pub const INTEGRATION: &str = include_str!("../data/integration/integration.osr.txt");

/// [`INTEGRATION`], read once per process.
pub fn integration() -> &'static (RuleSet, BTreeMap<String, String>) {
    static RULES: OnceLock<(RuleSet, BTreeMap<String, String>)> = OnceLock::new();
    RULES.get_or_init(|| {
        compact::read_ruleset(INTEGRATION).expect("the pinned integration rules are well formed")
    })
}
