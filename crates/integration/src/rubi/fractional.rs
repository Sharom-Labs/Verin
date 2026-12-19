//! Rules for non-integer exponents: the certified proofs of OSR's extension
//! `fractional_powers/1` (`verin_osr::data::fractional`), read from the
//! pinned records by rule id AND domain. A v1 theorem about the same rule is
//! silent on non-integers; never derive one name from the other.
//!
//! The extension reads `u^p` as `Real.rpow` where `u > 0` (or `u ≠ 0` and
//! `p` is an integer) and as the principal `Complex.cpow` where `u` is off
//! the cut (or `u ≠ 0` and `p` is an integer); a closed integer exponent
//! keeps its v1 meaning. `region` turns exactly that into guards.
use verin_osr::Domain;
use verin_osr::data::fractional;

pub(super) const LOG_PARTS: &str = "integration.rubi_3_1_2_r5_nondegenerate";

/// Verin's own provisional proof, **not part of OSR**: the p = 1 case of
/// the complex log recurrence (OSR proves none of its complex instances).
const VERIN_ONLY: &[(&str, Domain, &str)] = &[(
    LOG_PARTS,
    Domain::Complex,
    "Verin.Rules.Rubi.rubi312r5Nondeg_complex",
)];

/// Pinned rules the search leaves out in every domain: the integer-exponent
/// variants of the order-free 1.1.3.4 #27-#29 rules. For integer exponents
/// the order-free rules come first and need less; for other exponents the
/// variants' recurrences completed no sampled problem and could spend the
/// whole time budget (1.1.2.4 #405: 9 s, against 40 ms by another route).
pub(super) fn outside_search(id: &str) -> bool {
    id.ends_with("_integer_order_free")
}

/// (rule id, theorem) in arbitrary order; their positions in the pinned
/// profile are looked up before the integration table is built.
pub(super) fn proofs(domain: Domain) -> impl Iterator<Item = (&'static str, &'static str)> {
    fractional::integration(domain)
        .iter()
        .map(|(id, theorem)| (id.as_str(), theorem.as_str()))
        .chain(
            VERIN_ONLY
                .iter()
                .filter(move |&&(_, d, _)| d == domain)
                .map(|&(id, _, theorem)| (id, theorem)),
        )
}
