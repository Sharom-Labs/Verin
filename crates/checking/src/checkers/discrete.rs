//! Replay hypergeometric certificates by checking the recorded rational
//! shift identity and its endpoint claims. The witness search does not run,
//! but the producer and replay share the interpretation of the claim.

use verin_kernel::{Certificate, Ctx, Error, EvidenceLevel};

use super::Checks;

pub(super) const CHECKS: Checks = Checks {
    verified: false,
    operations: &[],
    certificates: &[
        ("gosper_sum", Some(gosper)),
        ("wz_sum", Some(wz)),
        ("creative_telescoping", Some(creative)),
    ],
};

fn gosper(ctx: &Ctx<'_>, c: &Certificate) -> Result<EvidenceLevel, Error> {
    check(ctx, "gosper_sum", c)
}

fn wz(ctx: &Ctx<'_>, c: &Certificate) -> Result<EvidenceLevel, Error> {
    check(ctx, "wz_sum", c)
}

fn creative(ctx: &Ctx<'_>, c: &Certificate) -> Result<EvidenceLevel, Error> {
    check(ctx, "creative_telescoping", c)
}

fn check(ctx: &Ctx<'_>, kind: &str, certificate: &Certificate) -> Result<EvidenceLevel, Error> {
    Ok(
        if verin_discrete::replay_sum_certificate(ctx, kind, &certificate.payload)? {
            // A successful shared replay is not an independent proof.
            EvidenceLevel::Inconclusive
        } else {
            EvidenceLevel::Failed
        },
    )
}
