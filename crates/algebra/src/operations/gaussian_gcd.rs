//! `gcd` when an argument contains `I`: over the Gaussian rationals.
//! With `a = A / d_a`, `b = B / d_b` (`A`, `B` over the Gaussian integers,
//! `d` positive integers) and `L = lcm(d_a, d_b)`, the result is
//! `gcd(A * L / d_a, B * L / d_b) / L`: the gcd of the Gaussian contents
//! times the gcd of the primitive parts, its leading coefficient with a
//! positive real part and a nonnegative imaginary part.

use verin_kernel::{Ctx, Error, Expr, Integer};
use verin_polynomials::{
    MonomialOrder, MultivariateGaussianPolynomial as GaussianPolynomial,
    MultivariateIntegerPolynomial,
};

use crate::convert::{Generators, to_expression, to_polynomial};
use crate::error::from_polynomial;
use crate::ring::{from_gaussian, to_gaussian};

pub(crate) fn gaussian_gcd(
    ctx: &Ctx<'_>,
    generators: &Generators,
    index: usize,
    left: Expr,
    right: Expr,
) -> Result<(Expr, Option<Vec<Expr>>), Error> {
    let run = ctx.run();
    let a = to_polynomial(ctx, generators, left)?;
    let b = to_polynomial(ctx, generators, right)?;
    let (left_denominator, left_gaussian) = to_gaussian(ctx, &a, index)?;
    let (right_denominator, right_gaussian) = to_gaussian(ctx, &b, index)?;
    let common = left_denominator.gcd(&right_denominator, run)?;
    let lcm = left_denominator
        .divide_floor(&common, run)?
        .0
        .multiply(&right_denominator, run)?;
    let scale = |gaussian: &GaussianPolynomial, denominator: &Integer| {
        let factor = lcm.divide_floor(denominator, run)?.0;
        let count = gaussian.variable_count();
        let constant = GaussianPolynomial::new(
            MultivariateIntegerPolynomial::constant(count, MonomialOrder::Lexicographic, factor),
            MultivariateIntegerPolynomial::zero(count, MonomialOrder::Lexicographic),
        )
        .map_err(from_polynomial)?;
        gaussian.multiply(&constant, run).map_err(from_polynomial)
    };
    let left_scaled = scale(&left_gaussian, &left_denominator)?;
    let right_scaled = scale(&right_gaussian, &right_denominator)?;
    let (gcd, left_cofactor, right_cofactor) = left_scaled
        .gcd(&right_scaled, run)
        .map_err(from_polynomial)?;
    let result = to_expression(ctx, generators, &from_gaussian(ctx, &gcd, index, &lcm)?)?;
    if !ctx.recording() || gcd.is_zero() {
        return Ok((result, None));
    }
    let mut payload = vec![left, right, result];
    for cofactor in [&left_cofactor, &right_cofactor] {
        let polynomial = from_gaussian(ctx, cofactor, index, &Integer::ONE)?;
        payload.push(to_expression(ctx, generators, &polynomial)?);
    }
    Ok((result, Some(payload)))
}
