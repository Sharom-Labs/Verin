//! Lean replay: check certificates' claims with Lean, many in one Lean
//! process, verdicts cached on disk by content.

use cedar_kernel::{Certificate, Ctx, Error, ErrorKind, EvidenceLevel};
use cedar_lean::{LeanClaim, LeanProject, Verdict, VerdictCache, check};

use super::lean_claim;
use crate::checkers::check_certificate;

/// The result of [`lean_certify`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LeanCertification {
    /// Per certificate: `LeanCertified` when Lean accepted its claim,
    /// otherwise the level Cedar's own checker reached.
    pub levels: Vec<EvidenceLevel>,
    /// Per certificate, why it did not reach `LeanCertified` (no Lean form
    /// yet, or Lean's messages); `None` when it did.
    pub reasons: Vec<Option<String>>,
    /// Claims answered from the verdict cache.
    pub cached: usize,
    /// Lean processes started.
    pub lean_runs: usize,
}

/// Checks each certificate with Cedar's checker, then its claim with Lean
/// in `project` (all claims in one batch), using `cache` for verdicts.
/// A `ClaimRefuted` from Cedar's checker is raised as always; failing to run
/// Lean at all raises `InsufficientEvidence` with Lean's message.
pub fn lean_certify(
    ctx: &Ctx<'_>,
    certificates: &[Certificate],
    project: &LeanProject,
    cache: Option<&VerdictCache>,
) -> Result<LeanCertification, Error> {
    let mut levels = Vec::with_capacity(certificates.len());
    let mut reasons = Vec::with_capacity(certificates.len());
    let mut claims: Vec<LeanClaim> = Vec::new();
    let mut slots = Vec::new();
    for (index, certificate) in certificates.iter().enumerate() {
        levels.push(check_certificate(ctx, certificate)?);
        match lean_claim(ctx, certificate) {
            Ok(claim) => {
                claims.push(claim);
                slots.push(index);
                reasons.push(None);
            }
            Err(error) => reasons.push(Some(error.message)),
        }
    }
    if claims.is_empty() {
        return Ok(LeanCertification {
            levels,
            reasons,
            cached: 0,
            lean_runs: 0,
        });
    }
    let checked = check(project, &claims, cache).map_err(|error| {
        Error::new(
            ErrorKind::InsufficientEvidence,
            format!("Lean could not be run: {error}"),
        )
    })?;
    for (&index, verdict) in slots.iter().zip(checked.verdicts) {
        match verdict {
            Verdict::Accepted if !covers_claim(ctx, &certificates[index], levels[index]) => {
                reasons[index] = Some(
                    "Lean proved only part of the claim, and Cedar's checker did not prove the rest"
                        .into(),
                );
            }
            Verdict::Accepted => levels[index] = EvidenceLevel::LeanCertified,
            Verdict::Rejected(reason) => {
                reasons[index] = Some(format!("Lean rejected the claim: {reason}"));
            }
        }
    }
    Ok(LeanCertification {
        levels,
        reasons,
        cached: checked.cached,
        lean_runs: checked.lean_runs,
    })
}

/// Whether Lean's statement for `certificate`, with Cedar's own `level`,
/// covers its whole claim. For a gcd the statement is divisibility and a
/// Bézout identity, not the normalization; for a factorization it is the
/// identity, not the factors' irreducibility; a `cancel`'s gcd likewise.
/// Those parts are exact computations Cedar's checker makes, so Lean's
/// verdict counts only when that checker proved the claim (R2 and R3 in
/// docs/design/checker-extraction.md).
fn covers_claim(ctx: &Ctx<'_>, certificate: &Certificate, level: EvidenceLevel) -> bool {
    let partial = [
        crate::certificate::GCD_COFACTORS,
        crate::certificate::FACTORIZATION,
    ]
    .iter()
    .any(|&kind| ctx.registry().certificate_kind(kind) == Some(certificate.kind));
    !partial || level == EvidenceLevel::CedarProved
}
