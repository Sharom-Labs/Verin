//! Fold a positive-ray logarithmic moment under t -> 1/t before reflection.
use super::*;
use verin_polynomials::RationalPolynomial;

/// If the requested logarithm is invariant or anti-invariant under
/// inversion, return R(t) ± R(1/t)/t², whose integral against the original
/// weight is twice the requested moment. Verify convergence *before*
/// folding: cancellation after a substitution cannot justify a principal
/// value at a surviving pole of the original integrand.
pub(super) fn fold(
    k: &RationalField<'_, '_>,
    [a, d]: [&Q; 2],
    [u, v]: [&Q; 2],
    absolute: bool,
) -> Result<Option<Pair<Rational>>, Error> {
    let reverse =
        |f: &Q, degree: usize| Q::new(k, (0..=degree).rev().map(|i| f.coefficient(k, i)).collect());
    let argument_degree = u.degree_or_zero().max(v.degree_or_zero());
    let (ur, vr) = (reverse(u, argument_degree), reverse(v, argument_degree));
    let equal =
        |l: Q, r: Q| -> Result<bool, Error> { Ok(l == r || absolute && l == p::negate(k, &r)?) };
    let regular = |p: &Q| -> Result<bool, Error> {
        let (_, integer) = RationalPolynomial::new(p.coefficients().to_vec())
            .content_and_primitive_part(k.ctx.run())
            .map_err(crate::polynomial_error)?;
        Ok(integer
            .real_root_count(Some(&Rational::ZERO), None, k.ctx.run())
            .map_err(crate::polynomial_error)?
            == Some(0))
    };
    let inverse_sign = if equal(p::multiply(k, &ur, v)?, p::multiply(k, u, &vr)?)? {
        1
    } else if equal(p::multiply(k, &ur, u)?, p::multiply(k, v, &vr)?)?
        && (absolute
            || u.leading_coefficient(k).signum() == v.leading_coefficient(k).signum()
                && regular(u)?
                && regular(v)?)
    {
        // On the negative principal branch, Log(1/z) differs from -Log(z)
        // by 2πi. For principal logarithms the test above proves positivity
        // on the entire open ray; absolute logarithms need no sign test.
        -1
    } else {
        return Ok(None);
    };
    let degree = d.degree_or_zero();
    if degree < a.degree_or_zero() + 2 || !regular(d)? {
        return Ok(None);
    }
    // Degree gap >= 2 gives absolute convergence even with logarithmic
    // growth and makes t^(deg(d)-2) a(1/t) a polynomial. Regularity of
    // R leaves at most the locally integrable log at every finite point.
    let ar = reverse(a, degree - 2);
    let dr = reverse(d, degree);
    let num = p::multiply(k, a, &dr)?;
    let other = p::multiply(k, &ar, d)?;
    let num = if inverse_sign > 0 {
        p::add(k, &num, &other)?
    } else {
        p::subtract(k, &num, &other)?
    };
    let (a, d) = rational::lowest_terms(k, &num, &p::multiply(k, d, &dr)?)?;
    Ok((d.degree_or_zero() <= 24).then_some((a, d)))
}
