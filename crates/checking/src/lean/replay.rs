//! Lean replay: check certificates' claims with Lean, many in one Lean
//! process, verdicts cached on disk by content.

use verin_kernel::{Certificate, Ctx, Error, ErrorKind, EvidenceLevel};
use verin_lean::{Checked, LeanClaim, LeanError, LeanProject, Verdict, VerdictCache, check};

use super::solutions::LISTED;
use super::{Coverage, theorem};
use crate::checkers::check_certificate;

/// The result of [`lean_certify`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LeanCertification {
    /// Per certificate: `LeanCertified` when Lean accepted a theorem that
    /// implies its whole claim, otherwise the level Verin's own checker
    /// reached.
    pub levels: Vec<EvidenceLevel>,
    /// Per certificate, why it did not reach `LeanCertified` (no Lean form
    /// yet, or Lean's messages); `None` when it did.
    pub reasons: Vec<Option<String>>,
    /// Per certificate: Lean accepted a theorem that proves only the part of
    /// the claim its reason names, such as that every listed value of a
    /// solution set is a solution. This raises no level.
    pub partly: Vec<bool>,
    /// Claims answered from the verdict cache.
    pub cached: usize,
    /// Lean runs: fresh Lean processes started, or 1 when the resident
    /// checker checked any claim.
    pub lean_runs: usize,
}

/// Checks each certificate with Verin's checker, then its claim with Lean
/// in `project` (all claims in one batch), using `cache` for verdicts.
/// A `ClaimRefuted` from Verin's checker is raised as always; failing to run
/// Lean at all raises `InsufficientEvidence` with Lean's message.
pub fn lean_certify(
    ctx: &Ctx<'_>,
    certificates: &[Certificate],
    project: &LeanProject,
    cache: Option<&VerdictCache>,
) -> Result<LeanCertification, Error> {
    lean_certify_with(ctx, certificates, |claims| check(project, claims, cache))
}

/// [`lean_certify`] with `lean` checking the theorems in place of
/// [`verin_lean::check`] (another runner, or none in tests).
///
/// Lean's acceptance raises a certificate to `LeanCertified` only when
/// its theorem implies the whole claim: never for a certificate Verin's
/// checker failed, one whose claim is not the statement its payload
/// proves (no theorem is stated), or one whose theorem proves only part
/// of the claim (a solution set not proved complete).
pub fn lean_certify_with(
    ctx: &Ctx<'_>,
    certificates: &[Certificate],
    lean: impl FnOnce(&[LeanClaim]) -> Result<Checked, LeanError>,
) -> Result<LeanCertification, Error> {
    let mut levels = Vec::with_capacity(certificates.len());
    let mut reasons = Vec::with_capacity(certificates.len());
    let mut claims: Vec<LeanClaim> = Vec::new();
    let mut slots = Vec::new();
    let mut narrow = Vec::new();
    for (index, certificate) in certificates.iter().enumerate() {
        let level = check_certificate(ctx, certificate)?;
        levels.push(level);
        if level == EvidenceLevel::Failed {
            reasons.push(Some("Verin's checker failed the certificate".into()));
            continue;
        }
        match theorem(ctx, certificate) {
            Ok((claim, Coverage::Whole)) => {
                claims.push(claim);
                slots.push(Some(index));
                reasons.push(None);
            }
            Ok((claim, Coverage::WithFallback(fallback, proves))) => {
                claims.push(claim);
                slots.push(Some(index));
                narrow.push((claims.len(), index, proves));
                claims.push(*fallback);
                slots.push(None);
                reasons.push(None);
            }
            Ok((claim, Coverage::Listed(why))) => {
                narrow.push((claims.len(), index, format!("{LISTED}: {why}")));
                claims.push(claim);
                slots.push(None);
                reasons.push(Some(why));
            }
            Ok((_, Coverage::Partial(why))) => reasons.push(Some(why)),
            Err(error) => reasons.push(Some(error.message)),
        }
    }
    if claims.is_empty() {
        return Ok(LeanCertification {
            partly: vec![false; levels.len()],
            levels,
            reasons,
            cached: 0,
            lean_runs: 0,
        });
    }
    let checked = lean(&claims).map_err(|error| {
        Error::new(
            ErrorKind::InsufficientEvidence,
            format!("Lean could not be run: {error}"),
        )
    })?;
    if checked.verdicts.len() != claims.len() {
        return Err(Error::new(
            ErrorKind::InsufficientEvidence,
            "Lean returned a verdict count different from the claims sent",
        ));
    }
    for (slot, verdict) in slots.into_iter().zip(&checked.verdicts) {
        let Some(index) = slot else { continue };
        match verdict {
            Verdict::Accepted if !covers_claim(ctx, &certificates[index], levels[index]) => {
                reasons[index] = Some(
                    "Lean proved only part of the claim, and Verin's checker did not prove the rest"
                        .into(),
                );
            }
            Verdict::Accepted => levels[index] = EvidenceLevel::LeanCertified,
            Verdict::Rejected(reason) => {
                reasons[index] = Some(format!("Lean rejected the claim:\n{reason}"));
            }
        }
    }
    let mut partly = vec![false; levels.len()];
    for (slot, index, proves) in narrow {
        if levels[index] != EvidenceLevel::LeanCertified
            && checked.verdicts[slot] == Verdict::Accepted
        {
            partly[index] = true;
            reasons[index] = Some(format!("Lean proved only {proves}"));
        } else if let Verdict::Rejected(reason) = &checked.verdicts[slot]
            && levels[index] != EvidenceLevel::LeanCertified
            && let Some(why) = &mut reasons[index]
        {
            why.push_str(&format!(
                "; Lean has also no proof that every listed value is a solution:\n{reason}"
            ));
        }
    }
    Ok(LeanCertification {
        levels,
        reasons,
        partly,
        cached: checked.cached,
        lean_runs: checked.lean_runs,
    })
}

/// Whether Lean's statement for `certificate`, with Verin's own `level`,
/// covers its whole claim. For a gcd the statement is divisibility and a
/// Bézout identity, not the normalization; for a factorization it is the
/// identity, not the factors' irreducibility.
/// Those parts are exact computations Verin's checker makes, so Lean's
/// verdict counts only when that checker proved the claim (R2 and R3 in
/// docs/design/checker-extraction.md).
fn covers_claim(ctx: &Ctx<'_>, certificate: &Certificate, level: EvidenceLevel) -> bool {
    let partial = [
        crate::certificate::GCD_COFACTORS,
        crate::certificate::FACTORIZATION,
    ]
    .iter()
    .any(|&kind| ctx.registry().certificate_kind(kind) == Some(certificate.kind));
    !partial || level == EvidenceLevel::VerinProved
}
