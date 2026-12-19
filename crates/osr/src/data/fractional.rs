//! Proofs under OSR's extension `fractional_powers/1`, which reads
//! `arith1#power(u, p)` at every exponent: `Real.rpow u p` where `u > 0` (or
//! `u ≠ 0` and `p` is an integer) and the principal `Complex.cpow u p` where
//! `u` is off the cut (or `u ≠ 0` and `p` is an integer). A closed integer
//! exponent keeps its v1 meaning, and every other symbol is read as in v1.
//! A rule's statement there is `CRule.HoldsF`: the v1 statement with these
//! values and this definedness.
//!
//! These are separate evidence for rules of the pinned integration data, not
//! changes to their v1 records. The pinned file, written by `just
//! osr-import --export`, keeps the certified proofs, one per line.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::sync::OnceLock;

use crate::model::Domain;

/// The extension's identifier in OSR's records.
pub const EXTENSION: &str = "fractional_powers/1";

const MAGIC: &str = "osr-extension 1";

/// The pinned certified proofs of the integration rules under the extension.
pub const INTEGRATION: &str =
    include_str!("../../data/integration/integration.fractional_powers.txt");

/// One certified proof: rule id, domain, Lean theorem.
pub type Proof = (String, Domain, String);

/// Writes `proofs` with `header` lines.
pub fn write(header: &BTreeMap<String, String>, proofs: &[Proof]) -> String {
    let mut out = format!("{MAGIC}\n");
    for (key, value) in header {
        let _ = writeln!(out, "{key} {value}");
    }
    out.push('\n');
    for (id, domain, theorem) in proofs {
        let _ = writeln!(out, "proof {id} {} {theorem}", domain.name());
    }
    out
}

/// Reads the proofs of a file written by [`write`].
pub fn read(text: &str) -> Result<Vec<Proof>, String> {
    let (header, body) = text.split_once("\n\n").ok_or("no header")?;
    if header.lines().next() != Some(MAGIC) {
        return Err(format!("{MAGIC:?} expected"));
    }
    body.lines()
        .map(|line| {
            let words: Vec<&str> = line.split(' ').collect();
            let ["proof", id, domain, theorem] = words.as_slice() else {
                return Err(format!("\"proof ID DOMAIN THEOREM\" expected: {line:?}"));
            };
            let domain =
                Domain::parse(domain).ok_or_else(|| format!("unknown domain: {line:?}"))?;
            Ok((id.to_string(), domain, theorem.to_string()))
        })
        .collect()
}

/// The pinned certified proofs in `domain`: (rule id, theorem).
pub fn integration(domain: Domain) -> &'static [(String, String)] {
    static PROOFS: OnceLock<[Vec<(String, String)>; 2]> = OnceLock::new();
    let [real, complex] = PROOFS.get_or_init(|| {
        let proofs = read(INTEGRATION).expect("the pinned extension proofs are well formed");
        [Domain::Real, Domain::Complex].map(|d| {
            proofs
                .iter()
                .filter(|(_, domain, _)| *domain == d)
                .map(|(id, _, theorem)| (id.clone(), theorem.clone()))
                .collect()
        })
    });
    match domain {
        Domain::Real => real,
        Domain::Complex => complex,
        Domain::Boolean => &[],
    }
}

/// The pinned certified proof of rule `id` in `domain`, if any.
pub fn integration_theorem(id: &str, domain: Domain) -> Option<&'static str> {
    integration(domain)
        .iter()
        .find(|(rule, _)| rule == id)
        .map(|(_, theorem)| theorem.as_str())
}
