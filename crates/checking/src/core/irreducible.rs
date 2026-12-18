//! Arithmetic replay for rational irreducibility certificates.

/// Check that the discriminant is negative or strictly between two
/// consecutive integer squares. The square-root search is not trusted.
#[allow(clippy::manual_range_contains)] // Keep the extracted scalar comparisons explicit.
pub(crate) fn quadratic(a: i64, b: i64, c: i64, k: i64) -> bool {
    if a == 0
        || a < -1_000_000_000
        || a > 1_000_000_000
        || b < -1_000_000_000
        || b > 1_000_000_000
        || c < -1_000_000_000
        || c > 1_000_000_000
    {
        return false;
    }
    let delta = b * b - 4 * a * c;
    if delta < 0 {
        return true;
    }
    if k < 0 || k > 3_000_000_000 {
        return false;
    }
    k * k < delta && delta < (k + 1) * (k + 1)
}

/// Choose the unique representative in the half-open interval (-m/2, m/2].
pub(crate) fn centered_coefficient(
    x: &cedar_arithmetic::Integer,
    m: &cedar_arithmetic::Integer,
    run: &cedar_execution::Run,
) -> Result<cedar_arithmetic::Integer, cedar_arithmetic::ArithmeticError> {
    let (_, r) = x.divide_floor(m, run)?;
    Ok(if r.add(&r) > *m { r.subtract(m) } else { r })
}

/// Replay a modular Bézout identity independently of the multiplier search.
pub(crate) fn modular_bezout(
    p: &cedar_polynomials::ModularPolynomial,
    q: &cedar_polynomials::ModularPolynomial,
    a: &cedar_polynomials::ModularPolynomial,
    b: &cedar_polynomials::ModularPolynomial,
    run: &cedar_execution::Run,
) -> Result<bool, cedar_polynomials::PolynomialError> {
    let u = p.multiply(a, run)?;
    let v = q.multiply(b, run)?;
    let sum = u.add(&v)?;
    let coefficients = sum.coefficients();
    Ok(coefficients.len() == 1 && coefficients[0] == 1)
}
