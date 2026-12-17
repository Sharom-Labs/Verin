//! Cedar's provisional power adapter, **not part of OSR**. Keep this a
//! positive list keyed by pinned rule id AND domain. A v1 theorem about the
//! same pattern is silent on non-integers. Never strip a counterexample
//! suffix to derive a theorem name.
use cedar_osr::Domain;

pub(super) const LOG_PARTS: &str = "integration.rubi_3_1_2_r5_nondegenerate";

pub(super) fn proof(id: &str, domain: Domain) -> Option<&'static str> {
    use Domain::{Complex, Real};
    Some(match (id, domain) {
        ("integration.power", Real) => "Cedar.Rules.Rubi.power_real",
        ("integration.power", Complex) => "Cedar.Rules.Rubi.power_complex",
        ("integration.linear_power_nondegenerate", Real) => {
            "Cedar.Rules.Rubi.linearPowerNondeg_real"
        }
        ("integration.linear_power_nondegenerate", Complex) => {
            "Cedar.Rules.Rubi.linearPowerNondeg_complex"
        }
        ("integration.rubi_1_1_3_2_r83_nondegenerate", Real) => {
            "Cedar.Rules.Rubi.rubi1132r83Nondeg_real"
        }
        ("integration.rubi_1_1_3_2_r83_nondegenerate", Complex) => {
            "Cedar.Rules.Rubi.rubi1132r83Nondeg_complex"
        }
        ("integration.power_log_linear_nondegenerate", Real) => {
            "Cedar.Rules.Rubi.powerLogLinearNondeg_real"
        }
        ("integration.rubi_1_1_1_3_r26_nondegenerate", Real) => {
            "Cedar.Rules.Rubi.rubi1113r26Nondeg_real"
        }
        ("integration.rubi_1_1_1_3_r28_nondegenerate", Real) => {
            "Cedar.Rules.Rubi.rubi1113r28Nondeg_real"
        }
        ("integration.rubi_1_1_1_3_r25_nondegenerate", Real) => {
            "Cedar.Rules.Rubi.rubi1113r25Nondeg_real"
        }
        ("integration.rubi_1_1_3_5_r30_nondegenerate", Real) => {
            "Cedar.Rules.Rubi.rubi1135r30Nondeg_real"
        }
        ("integration.power_binomial_times_linear_nondegenerate", Real) => {
            "Cedar.Rules.Rubi.binomPowLinNondeg_real"
        }
        ("integration.split_linear_factor_binomial", Real) => "Cedar.Rules.Rubi.splitBinomial_real",
        (LOG_PARTS, Complex) => "Cedar.Rules.Rubi.rubi312r5Nondeg_complex",
        ("integration.rubi_1_1_3_2_r6_nondegenerate", Real) => {
            "Cedar.Rules.Rubi.rubi1132r6Nondeg_real"
        }
        ("integration.rubi_1_1_3_2_r6_nondegenerate", Complex) => {
            "Cedar.Rules.Rubi.rubi1132r6Nondeg_complex"
        }
        ("integration.rubi_1_1_3_2_r3_nondegenerate", Real) => {
            "Cedar.Rules.Rubi.rubi1132r3Nondeg_real"
        }
        ("integration.rubi_1_1_3_2_r3_nondegenerate", Complex) => {
            "Cedar.Rules.Rubi.rubi1132r3Nondeg_complex"
        }
        ("integration.linear_linear_power", Real) => "Cedar.Rules.Rubi.linLinPow_real",
        ("integration.linear_linear_power", Complex) => "Cedar.Rules.Rubi.linLinPow_complex",
        _ => return None,
    })
}
