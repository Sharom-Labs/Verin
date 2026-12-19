//! The pinned rule data Verin ships, in the compact form
//! (`format::compact`), written by `just osr-import` from a pinned OSR
//! file. Each file's header records where it came from: repository,
//! commit, path, the file's SHA-256, and the selection.
//!
//! Two ways in: [`integration`] reads the whole file (tests, tools), and
//! [`integration_entries`] is an index compiled in by the build script
//! (`scan`), whose entries read their rule on first use: an engine pays
//! for the rules an integrand could match, not for 3 MB of text.

use std::collections::BTreeMap;
use std::sync::OnceLock;

use crate::format::compact;
use crate::model::{Domain, Rule, RuleSet};

pub mod fractional;
pub mod scan;

/// The Rubi integration rules of OpenSymbolicRules/Integration (`v1/`),
/// those certified over ℝ or ℂ, in the `default` profile's order.
pub const INTEGRATION: &str = include_str!("../../data/integration/integration.osr.txt");

/// [`INTEGRATION`], read once per process.
pub fn integration() -> &'static (RuleSet, BTreeMap<String, String>) {
    static RULES: OnceLock<(RuleSet, BTreeMap<String, String>)> = OnceLock::new();
    RULES.get_or_init(|| {
        compact::read_ruleset(INTEGRATION).expect("the pinned integration rules are well formed")
    })
}

/// A rule of a pinned file, indexed without reading its terms.
pub struct Entry {
    pub id: &'static str,
    start: usize,
    end: usize,
    real: bool,
    complex: bool,
    /// Whether some rule variable may depend on the pattern's bound
    /// variable (has no independence constraint).
    pub open: bool,
    /// The symbols (`cd`, `name`) the pattern uses, each once.
    pub pattern_symbols: &'static [(&'static str, &'static str)],
    rule: OnceLock<Rule>,
}

impl Entry {
    /// Whether the rule is certified in `domain`.
    pub fn is_certified(&self, domain: Domain) -> bool {
        match domain {
            Domain::Real => self.real,
            Domain::Complex => self.complex,
            Domain::Boolean => false,
        }
    }

    /// The rule, read on first use.
    pub fn rule(&self) -> &Rule {
        self.rule.get_or_init(|| {
            compact::read_rule(&INTEGRATION[self.start..self.end])
                .expect("the pinned integration rules are well formed")
        })
    }
}

include!(concat!(env!("OUT_DIR"), "/integration_index.rs"));

/// [`INTEGRATION`]'s rules in the `default` profile's order.
pub fn integration_entries() -> &'static [Entry] {
    &INTEGRATION_ENTRIES
}

/// The position of a rule ID in [`integration_entries`], if present.
pub fn integration_position(id: &str) -> Option<usize> {
    INTEGRATION_BY_ID
        .binary_search_by(|&i| INTEGRATION_ENTRIES[i].id.cmp(id))
        .ok()
        .map(|i| INTEGRATION_BY_ID[i])
}

/// Positions of the certified rules in [`integration_entries`], in profile order.
pub fn integration_certified(domain: Domain) -> &'static [usize] {
    match domain {
        Domain::Real => &INTEGRATION_REAL,
        Domain::Complex => &INTEGRATION_COMPLEX,
        Domain::Boolean => &[],
    }
}

/// Certified rules pinned for the simplifier, with their original profiles.
pub fn trigonometry() -> &'static RuleSet {
    static RULES: OnceLock<RuleSet> = OnceLock::new();
    RULES.get_or_init(|| read_pack(include_str!("../../data/trigonometry/trigonometry.osr.txt")))
}

/// Certified rules pinned for the simplifier, with their original profiles.
pub fn algebra() -> &'static RuleSet {
    static RULES: OnceLock<RuleSet> = OnceLock::new();
    RULES.get_or_init(|| read_pack(include_str!("../../data/algebra/algebra.osr.txt")))
}

fn read_pack(data: &str) -> RuleSet {
    compact::read_ruleset(data)
        .expect("the pinned simplify rules are well formed")
        .0
}

/// An external theorem we can identify in the pinned simplify data. This
/// checks the name, not whether the theorem proves any particular claim.
pub fn is_simplify_theorem(name: &str) -> bool {
    let rules = if name.starts_with("OSR.Trigonometry.") {
        trigonometry()
    } else if name.starts_with("OSR.Algebra.") {
        algebra()
    } else {
        return false;
    };
    rules
        .rules
        .iter()
        .flat_map(|r| &r.verification)
        .any(|v| v.certified && v.theorem.as_deref() == Some(name))
}
