//! Arithmetic replay for rational irreducibility certificates.

pub(crate) mod bound;
pub(crate) mod capacity;
pub(crate) mod field;
pub(crate) mod frobenius;
pub(crate) mod image;
pub(crate) mod lifted;
pub(crate) mod prime;
pub(crate) mod traversal;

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

/// Coefficient comparison, with no dependence on the reduction algorithm.
fn modular_equal(
    p: &cedar_polynomials::ModularPolynomial,
    q: &cedar_polynomials::ModularPolynomial,
) -> bool {
    let p = p.coefficients();
    let q = q.coefficients();
    if p.len() != q.len() {
        return false;
    }
    let mut i = 0;
    while i < p.len() {
        if p[i] != q[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// Check a remainder proposed by modular division: `a*b = f*q + r`.
pub(crate) fn modular_reduction(
    a: &cedar_polynomials::ModularPolynomial,
    b: &cedar_polynomials::ModularPolynomial,
    f: &cedar_polynomials::ModularPolynomial,
    q: &cedar_polynomials::ModularPolynomial,
    r: &cedar_polynomials::ModularPolynomial,
    run: &cedar_execution::Run,
) -> Result<bool, cedar_polynomials::PolynomialError> {
    let product = a.multiply(b, run)?;
    let multiple = f.multiply(q, run)?;
    let sum = multiple.add(r)?;
    Ok(modular_equal(&product, &sum))
}

/// Check the exact integer shift to an even quartic and return its two
/// nonleading coefficients. The caller may propose any shift.
#[allow(clippy::manual_range_contains)] // Keep the extracted scalar comparisons explicit.
pub(crate) fn quartic_shift(a: i64, b: i64, c: i64, d: i64, r: i64) -> Option<(i64, i64)> {
    if a < -1_000_000_000
        || a > 1_000_000_000
        || b < -1_000_000_000
        || b > 1_000_000_000
        || c < -1_000_000_000
        || c > 1_000_000_000
        || r < -1000
        || r > 1000
        || d != -4 * r
    {
        return None;
    }
    let rr = r * r;
    if a + 2 * b * r != 8 * rr * r {
        return None;
    }
    Some((b - 6 * rr, c + a * r + b * rr - 3 * rr * rr))
}

/// Check the proposed square root before using the two repeated-constant cases.
#[allow(clippy::manual_range_contains)] // Keep the extracted scalar comparisons explicit.
pub(crate) fn quartic_square_sides(b: i64, c: i64, s: i64) -> Option<(i64, i64)> {
    if b < -1_000_000_000 || b > 1_000_000_000 || s < 0 || s > 1_000_000_000 || s * s != c {
        return None;
    }
    Some((b - 2 * s, b + 2 * s))
}
