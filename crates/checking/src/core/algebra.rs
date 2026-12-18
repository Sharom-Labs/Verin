//! Algebra certificate checks on the Stage 3 polynomial interface.

use cedar_arithmetic::ArithmeticError;
use cedar_execution::Run;

use super::reading::ReadingAlgebra;

type Checked<T> = Result<T, ArithmeticError>;

/// Equality of formal polynomials (not agreement at a point).
pub(crate) trait CertificateAlgebra<P>: ReadingAlgebra<P> {
    fn equal(&self, a: &P, b: &P) -> bool;
}

/// Read the greatest candidate degree from the projected monomials.
pub(crate) fn degree(orders: &[u64]) -> u64 {
    let mut d = 0u64;
    let mut i = 0usize;
    while i < orders.len() {
        if orders[i] > d {
            d = orders[i];
        }
        i += 1;
    }
    d
}

/// A formal upper bound alone is insufficient for degree (R1). The
/// adapter's nonzero witness must be for a coefficient right at that bound.
pub(crate) fn degree_certificate(orders: &[u64], witness: Option<u64>, claimed: u64) -> bool {
    if let Some(witness) = witness {
        witness == claimed && degree(orders) == claimed
    } else {
        false
    }
}

pub(crate) struct Cofactors<'a, P> {
    pub a: &'a P,
    pub b: &'a P,
    pub gcd: &'a P,
    pub a_cofactor: &'a P,
    pub b_cofactor: &'a P,
}

/// If Bézout coefficients are omitted this checks only divisibility;
/// coprimality and normalization are separate obligations.
pub(crate) fn gcd_cofactors<P, A: CertificateAlgebra<P>>(
    algebra: &A,
    claim: Cofactors<'_, P>,
    bezout: Option<(&P, &P)>,
    run: &Run,
) -> Checked<Option<bool>> {
    let Some(a) = algebra.product(claim.gcd, claim.a_cofactor, run)? else {
        return Ok(None);
    };
    let Some(b) = algebra.product(claim.gcd, claim.b_cofactor, run)? else {
        return Ok(None);
    };
    if !(algebra.equal(&a, claim.a) && algebra.equal(&b, claim.b)) {
        return Ok(Some(false));
    }
    if let Some((s, t)) = bezout {
        let Some(sa) = algebra.product(s, claim.a, run)? else {
            return Ok(None);
        };
        let Some(tb) = algebra.product(t, claim.b, run)? else {
            return Ok(None);
        };
        Ok(Some(algebra.equal(&algebra.sum(&sa, &tb, run)?, claim.gcd)))
    } else {
        Ok(Some(true))
    }
}

pub(crate) struct Pseudo<'a, P> {
    pub dividend: &'a P,
    pub divisor: &'a P,
    pub leading: &'a P,
    pub remainder: &'a P,
    pub quotient: &'a P,
    pub dividend_degree: u64,
    pub divisor_degree: u64,
    /// Formal upper bound, or `None` for zero; cancellation can lower it.
    pub remainder_degree: Option<u64>,
}

/// Verify the certificate rather than rerunning pseudo-division. The
/// caller must establish both input degrees and the leading coefficient.
pub(crate) fn pseudo_division<P, A: CertificateAlgebra<P>>(
    algebra: &A,
    claim: Pseudo<'_, P>,
    run: &Run,
) -> Checked<Option<bool>> {
    if let Some(r) = claim.remainder_degree
        && r >= claim.divisor_degree
    {
        return Ok(None);
    }
    if claim.dividend_degree < claim.divisor_degree || claim.dividend_degree > 16777216 {
        return Ok(None);
    }
    let exponent = claim.dividend_degree - claim.divisor_degree + 1;
    let Some(scale) = algebra.natural_power(claim.leading, exponent, run)? else {
        return Ok(None);
    };
    let Some(left) = algebra.product(&scale, claim.dividend, run)? else {
        return Ok(None);
    };
    let Some(qb) = algebra.product(claim.quotient, claim.divisor, run)? else {
        return Ok(None);
    };
    Ok(Some(
        algebra.equal(&left, &algebra.sum(&qb, claim.remainder, run)?),
    ))
}

/// When the dividend has smaller degree, the pseudo-remainder is the
/// dividend itself, and its pseudo-quotient is zero.
pub(crate) fn short_pseudo<P, A: CertificateAlgebra<P>>(
    algebra: &A,
    dividend: &P,
    remainder: &P,
    quotient: &P,
) -> bool {
    algebra.equal(dividend, remainder) && algebra.zero_polynomial(quotient)
}
