//! Cedar's real-power theorems are not OSR's integer-power theorems.
//! Select the exact published statement and check its premises separately.

use super::{Error, T, unsupported};

pub(super) struct Extension {
    pub citation: &'static str,
    before_point: &'static str,
    after_point: &'static str,
}

macro_rules! entries {
    ($id:expr, $(($rule:literal, $theorem:literal, $before:literal, $after:literal)),* $(,)?) => {
        match $id {
            $(concat!("integration.", $rule) => Some(&Extension {
                citation: concat!("Cedar.Rules.Rubi.", $theorem, "_real"),
                before_point: $before,
                after_point: $after,
            }),)*
            _ => None,
        }
    };
}

pub(super) fn extension(id: &str) -> Option<&'static Extension> {
    // P = a guard; R = a residual function and its derivative proof. The
    // ordering comes from the Lean declarations, not the rule variable order.
    entries!(
        id,
        ("power", "power", "", "mPP"),
        (
            "linear_power_nondegenerate",
            "linearPowerNondeg",
            "ab",
            "mPP"
        ),
        (
            "rubi_1_1_3_2_r83_nondegenerate",
            "rubi1132r83Nondeg",
            "abcdmnp",
            "PR"
        ),
        (
            "power_log_linear_nondegenerate",
            "powerLogLinearNondeg",
            "abcdmn",
            "PPPP"
        ),
        (
            "rubi_1_1_1_3_r26_nondegenerate",
            "rubi1113r26Nondeg",
            "abcdefmnp",
            "PPPPR"
        ),
        (
            "rubi_1_1_1_3_r28_nondegenerate",
            "rubi1113r28Nondeg",
            "abcdefmnp",
            "PPPPR"
        ),
        (
            "rubi_1_1_1_3_r25_nondegenerate",
            "rubi1113r25Nondeg",
            "abcdefmnp",
            "PPPPR"
        ),
        (
            "rubi_1_1_3_5_r30_nondegenerate",
            "rubi1135r30Nondeg",
            "abcdefnpqr",
            "PPPRR"
        ),
        (
            "power_binomial_times_linear_nondegenerate",
            "binomPowLinNondeg",
            "abcdemnp",
            "PPPPR"
        ),
        (
            "split_linear_factor_binomial",
            "splitBinomial",
            "abcdefnpq",
            "FRR"
        ),
        (
            "rubi_1_1_3_2_r6_nondegenerate",
            "rubi1132r6Nondeg",
            "abcmnp",
            "PPPPP"
        ),
        (
            "rubi_1_1_3_2_r3_nondegenerate",
            "rubi1132r3Nondeg",
            "abnp",
            "PPP"
        ),
        ("linear_linear_power", "linLinPow", "abcdmn", "PPPP"),
    )
}

pub(super) fn application(
    bindings: &[(&str, String)],
    extension: &Extension,
    proofs: &[(String, String)],
) -> Result<String, Error> {
    let mut args = Vec::new();
    let params = extension
        .before_point
        .chars()
        .chain(['X'])
        .chain(extension.after_point.chars());
    let mut children = proofs.iter();
    let mut functions = proofs.iter();
    let functions_first = extension.after_point.starts_with('F');
    for param in params {
        let argument = match param {
            'X' => T.into(),
            'P' => "(by cedar_osr_extension_guard)".into(),
            'F' => {
                args.extend(functions.by_ref().map(|(f, _)| f.clone()));
                continue;
            }
            'R' => {
                let Some((f, proof)) = children.next() else {
                    return Err(unsupported("missing residual in Cedar Rubi extension"));
                };
                if !functions_first {
                    let _ = functions.next();
                    args.push(f.clone());
                }
                format!("(by cedar_osr_residual {proof} on cedar_region)")
            }
            name => {
                let Some((_, value)) = bindings
                    .iter()
                    .find(|(p, _)| p.starts_with(name) && p.len() == 1)
                else {
                    return Err(unsupported("missing parameter in Cedar Rubi extension"));
                };
                value.clone()
            }
        };
        args.push(argument);
    }
    if children.next().is_some() {
        return Err(unsupported("unexpected residual in Cedar Rubi extension"));
    }
    Ok(format!("{} {}", extension.citation, args.join(" ")))
}
