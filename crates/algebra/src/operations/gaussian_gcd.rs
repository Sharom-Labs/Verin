//! `gcd` when an argument contains `I`: over the Gaussian rationals.
//! With `a = A / d_a`, `b = B / d_b` (`A`, `B` over the Gaussian integers,
//! `d` positive integers) and `L = lcm(d_a, d_b)`, the result is
//! `gcd(A * L / d_a, B * L / d_b) / L`: the gcd of the Gaussian contents
//! times the gcd of the primitive parts, its leading coefficient with a
//! positive real part and a nonnegative imaginary part.

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, Integer, NodeView};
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
    if !ctx.recording()
        && let Some(result) = shared_factor(ctx, generators, index, left, right)?
    {
        return Ok((result, None));
    }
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

/// Keep a shared factor without expanding the inputs if the two remaining
/// factors are coprime. A common leading integer, flattened by multiplication,
/// also belongs to the result.
#[inline(never)]
fn shared_factor(
    ctx: &Ctx<'_>,
    generators: &Generators,
    index: usize,
    left: Expr,
    right: Expr,
) -> Result<Option<Expr>, Error> {
    let (Some(a), Some(b)) = (product(ctx, left)?, product(ctx, right)?) else {
        return Ok(None);
    };
    let (a, b, scale) = match (a, b) {
        ([a, b], [c, d]) => ([*a, *b], [*c, *d], None),
        ([n, a, b], [m, c, d]) if n == m && matches!(ctx.view(*n)?, NodeView::Integer(_)) => {
            ([*a, *b], [*c, *d], Some(*n))
        }
        _ => return Ok(None),
    };
    let (common, left, right) = match (a, b) {
        ([a, b], [c, d]) if a == c => (a, b, d),
        ([a, b], [c, d]) if a == d => (a, b, c),
        ([a, b], [c, d]) if b == c => (b, a, d),
        ([a, b], [c, d]) if b == d => (b, a, c),
        _ => return Ok(None),
    };
    if left == right {
        return Ok(None);
    }
    let read = |e| to_gaussian(ctx, &to_polynomial(ctx, generators, e)?, index);
    let (left_denominator, left) = read(left)?;
    let (right_denominator, right) = read(right)?;
    if left_denominator != Integer::ONE
        || right_denominator != Integer::ONE
        || !coprime_cofactors(&left, &right)
    {
        return Ok(None);
    }
    let common = if let Some(scale) = scale {
        ctx.multiply(scale, common)?
    } else {
        common
    };
    let (denominator, common) = read(common)?;
    let result = from_gaussian(ctx, &common.normalized(), index, &denominator)?;
    Ok(Some(to_expression(ctx, generators, &result)?))
}

fn product<'a>(ctx: &Ctx<'a>, e: Expr) -> Result<Option<&'a [Expr]>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if function == BuiltinFunction::Multiply.id() => Some(arguments),
        _ => None,
    })
}

/// If both cofactors have the form `u*t + r` with the same Gaussian unit
/// `u` and different `t`-free parts `r`, their difference is nonzero and
/// independent of `t`. A common divisor must then be independent of `t`
/// and must divide its coefficient `u`, so it is a unit.
fn coprime_cofactors(left: &GaussianPolynomial, right: &GaussianPolynomial) -> bool {
    if left == right {
        return false;
    }
    let parts = [
        left.real(),
        left.imaginary(),
        right.real(),
        right.imaginary(),
    ];
    for (left_part, right_part) in [(0, 2), (1, 3)] {
        for (monomial, coefficient) in parts[left_part].terms() {
            if !matches!(coefficient.to_i64(), Some(-1 | 1)) {
                continue;
            }
            let mut support = monomial
                .exponents()
                .iter()
                .enumerate()
                .filter(|&(_, e)| *e != 0);
            let Some((variable, &1)) = support.next() else {
                continue;
            };
            if support.next().is_some() {
                continue;
            }
            if parts.iter().enumerate().all(|(part, polynomial)| {
                let mut dependent = polynomial
                    .terms()
                    .iter()
                    .filter(|(m, _)| m.exponents()[variable] != 0);
                if (part == left_part || part == right_part)
                    && !dependent
                        .next()
                        .is_some_and(|(m, c)| m == monomial && c == coefficient)
                {
                    return false;
                }
                dependent.next().is_none()
            }) {
                return true;
            }
        }
    }
    false
}
