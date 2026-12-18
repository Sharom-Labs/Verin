//! Verin's provisional power adapter, **not part of OSR**. Keep this a
//! positive list keyed by pinned rule id AND domain. A v1 theorem about the
//! same pattern is silent on non-integers. Never strip a counterexample
//! suffix to derive a theorem name.
use verin_osr::Domain;

pub(super) const LOG_PARTS: &str = "integration.rubi_3_1_2_r5_nondegenerate";

/// A small positive list, in arbitrary order; its positions in the pinned
/// profile are looked up before the integration table is built.
const EXTENSIONS: &[(&str, Option<&str>, Option<&str>)] = &[
    (
        "integration.power",
        Some("Verin.Rules.Rubi.power_real"),
        Some("Verin.Rules.Rubi.power_complex"),
    ),
    (
        "integration.linear_power_nondegenerate",
        Some("Verin.Rules.Rubi.linearPowerNondeg_real"),
        Some("Verin.Rules.Rubi.linearPowerNondeg_complex"),
    ),
    (
        "integration.rubi_1_1_3_2_r83_nondegenerate",
        Some("Verin.Rules.Rubi.rubi1132r83Nondeg_real"),
        Some("Verin.Rules.Rubi.rubi1132r83Nondeg_complex"),
    ),
    (
        "integration.power_log_linear_nondegenerate",
        Some("Verin.Rules.Rubi.powerLogLinearNondeg_real"),
        None,
    ),
    (
        "integration.rubi_1_1_1_3_r26_nondegenerate",
        Some("Verin.Rules.Rubi.rubi1113r26Nondeg_real"),
        None,
    ),
    (
        "integration.rubi_1_1_1_3_r28_nondegenerate",
        Some("Verin.Rules.Rubi.rubi1113r28Nondeg_real"),
        None,
    ),
    (
        "integration.rubi_1_1_1_3_r25_nondegenerate",
        Some("Verin.Rules.Rubi.rubi1113r25Nondeg_real"),
        None,
    ),
    (
        "integration.rubi_1_1_3_5_r30_nondegenerate",
        Some("Verin.Rules.Rubi.rubi1135r30Nondeg_real"),
        None,
    ),
    (
        "integration.power_binomial_times_linear_nondegenerate",
        Some("Verin.Rules.Rubi.binomPowLinNondeg_real"),
        None,
    ),
    (
        "integration.split_linear_factor_binomial",
        Some("Verin.Rules.Rubi.splitBinomial_real"),
        None,
    ),
    (
        LOG_PARTS,
        None,
        Some("Verin.Rules.Rubi.rubi312r5Nondeg_complex"),
    ),
    (
        "integration.rubi_1_1_3_2_r6_nondegenerate",
        Some("Verin.Rules.Rubi.rubi1132r6Nondeg_real"),
        Some("Verin.Rules.Rubi.rubi1132r6Nondeg_complex"),
    ),
    (
        "integration.rubi_1_1_3_2_r3_nondegenerate",
        Some("Verin.Rules.Rubi.rubi1132r3Nondeg_real"),
        Some("Verin.Rules.Rubi.rubi1132r3Nondeg_complex"),
    ),
    (
        "integration.linear_linear_power",
        Some("Verin.Rules.Rubi.linLinPow_real"),
        Some("Verin.Rules.Rubi.linLinPow_complex"),
    ),
];

pub(super) fn proofs(domain: Domain) -> impl Iterator<Item = (&'static str, &'static str)> {
    EXTENSIONS.iter().filter_map(move |&(id, real, complex)| {
        let theorem = match domain {
            Domain::Real => real,
            Domain::Complex => complex,
            Domain::Boolean => None,
        }?;
        Some((id, theorem))
    })
}
