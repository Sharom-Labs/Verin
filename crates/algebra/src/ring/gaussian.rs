//! The imaginary unit among the generators: `I = (-1)**(1/2)` read as a
//! generator `t` is reduced by `t**2 = -1`, and polynomials with `I` go
//! to and from the core's Gaussian-integer polynomials.

use cedar_kernel::{BuiltinFunction, Ctx, Error, Expr, Integer, NodeView, Rational};
use cedar_polynomials::{
    Monomial, MonomialOrder, MultivariateGaussianPolynomial as GaussianPolynomial,
    MultivariateRationalPolynomial as RationalPolynomial,
};

use super::{IntegerPolynomial, primitive::exact_quotient};
use crate::convert::Generators;
use crate::error::from_polynomial;

/// The index of the generator that is `I`, if one is.
pub(crate) fn imaginary_unit(
    ctx: &Ctx<'_>,
    generators: &Generators,
) -> Result<Option<usize>, Error> {
    for (index, &generator) in generators.expressions.iter().enumerate() {
        if is_imaginary_unit(ctx, generator)? {
            return Ok(Some(index));
        }
    }
    Ok(None)
}

fn is_imaginary_unit(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    let NodeView::Call {
        function,
        arguments: &[base, exponent],
    } = ctx.view(e)?
    else {
        return Ok(false);
    };
    if function != BuiltinFunction::Power.id() {
        return Ok(false);
    }
    let minus_one = matches!(ctx.view(base)?, NodeView::Integer(n) if n.to_i64() == Some(-1));
    let half = matches!(ctx.view(exponent)?, NodeView::Rational(q)
        if q.numerator().to_i64() == Some(1) && q.denominator().to_i64() == Some(2));
    Ok(minus_one && half)
}

/// `polynomial` with `t = x_index` reduced by `t**2 = -1`: each `t**e`
/// becomes `±t**(e mod 2)`.
pub(crate) fn reduce(
    ctx: &Ctx<'_>,
    polynomial: &RationalPolynomial,
    index: usize,
) -> Result<RationalPolynomial, Error> {
    let mut terms = Vec::with_capacity(polynomial.terms().len());
    for (monomial, coefficient) in polynomial.terms() {
        let mut exponents = monomial.exponents().to_vec();
        let power = exponents[index];
        exponents[index] = power % 2;
        let value = if power % 4 >= 2 {
            coefficient.negate()
        } else {
            coefficient.clone()
        };
        terms.push((Monomial::new(exponents), value));
    }
    RationalPolynomial::new(
        polynomial.variable_count(),
        polynomial.order(),
        terms,
        ctx.run(),
    )
    .map_err(from_polynomial)
}

/// `(d, g)` with `polynomial = g / d`, `d` the positive lcm of the
/// denominators and `g` over the Gaussian integers in the other
/// generators (`t = x_index` absent).
pub(crate) fn to_gaussian(
    ctx: &Ctx<'_>,
    polynomial: &RationalPolynomial,
    index: usize,
) -> Result<(Integer, GaussianPolynomial), Error> {
    let run = ctx.run();
    let reduced = reduce(ctx, polynomial, index)?;
    let mut common = Integer::ONE;
    for (_, coefficient) in reduced.terms() {
        let denominator = coefficient.denominator();
        let gcd = common.gcd(denominator, run)?;
        common = common.multiply(&exact_quotient(ctx, denominator, &gcd)?, run)?;
    }
    let mut real = Vec::new();
    let mut imaginary = Vec::new();
    for (monomial, coefficient) in reduced.terms() {
        let scale = exact_quotient(ctx, &common, coefficient.denominator())?;
        let value = coefficient.numerator().multiply(&scale, run)?;
        let mut exponents = monomial.exponents().to_vec();
        let part = if exponents[index] == 1 {
            &mut imaginary
        } else {
            &mut real
        };
        exponents[index] = 0;
        part.push((Monomial::new(exponents), value));
    }
    let count = polynomial.variable_count();
    let build = |terms| {
        IntegerPolynomial::new(count, MonomialOrder::Lexicographic, terms).map_err(from_polynomial)
    };
    let gaussian =
        GaussianPolynomial::new(build(real)?, build(imaginary)?).map_err(from_polynomial)?;
    Ok((common, gaussian))
}

/// `gaussian / denominator` with `i` as `t = x_index`.
pub(crate) fn from_gaussian(
    ctx: &Ctx<'_>,
    gaussian: &GaussianPolynomial,
    index: usize,
    denominator: &Integer,
) -> Result<RationalPolynomial, Error> {
    let run = ctx.run();
    let mut terms = Vec::new();
    for (part, power) in [(gaussian.real(), 0), (gaussian.imaginary(), 1)] {
        for (monomial, coefficient) in part.terms() {
            let mut exponents = monomial.exponents().to_vec();
            exponents[index] = power;
            let value = Rational::new(coefficient.clone(), denominator.clone(), run)?;
            terms.push((Monomial::new(exponents), value));
        }
    }
    RationalPolynomial::new(
        gaussian.variable_count(),
        MonomialOrder::Lexicographic,
        terms,
        run,
    )
    .map_err(from_polynomial)
}
