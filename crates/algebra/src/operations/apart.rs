//! Partial fractions in Q(x), preserving the original rational domain.

mod split;

use verin_kernel::{Ctx, Error, Expr, Integer, NodeView, Rational, Value};
use verin_polynomials::{IntegerPolynomial, RationalPolynomial as Poly};

use super::{split_guards, with_guards};
use crate::convert::{Generators, Mode, product, sum, to_expression, to_fraction};
use crate::error::{from_polynomial, invalid_arguments, not_polynomial};
use crate::guards::removed_definedness;
use crate::ring::{as_univariate, from_univariate, only_variable, rational_sparse};

pub(crate) fn operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let [Value::Expr(input), Value::Expr(variable)] = arguments else {
        return Err(invalid_arguments(
            "apart",
            "a rational function and a variable",
        ));
    };
    if !matches!(ctx.view(*variable)?, NodeView::Symbol(_)) {
        return Err(invalid_arguments(
            "apart",
            "a rational function and a symbol",
        ));
    }
    let input = ctx.force(*input)?;
    let (e, mut guards) = split_guards(ctx, input)?;
    if ctx.may_be_infinite(e)? {
        return Err(not_polynomial("apart", "an input may be infinite"));
    }
    let result = if let Some((value, added)) = split::proper(ctx, e, *variable)? {
        guards.extend(added);
        with_guards(ctx, value, &guards)?
    } else {
        let g = Generators::of(ctx, &[e], Mode::Fraction)?;
        let reduced = super::cancel::reduce(ctx, &to_fraction(ctx, &g, e)?)?;
        let nonconstant = !crate::ring::is_constant(&reduced.numerator)
            || !crate::ring::is_constant(&reduced.denominator);
        let value = if nonconstant {
            let index = only_variable(&[&reduced.numerator, &reduced.denominator])
                .filter(|&i| g.expressions[i] == *variable)
                .ok_or_else(|| {
                    not_polynomial(
                        "apart",
                        "the function is not rational in the given variable over Q",
                    )
                })?;
            let numerator = as_univariate(&reduced.numerator, index)?;
            let denominator = as_univariate(&reduced.denominator, index)?;
            decompose(ctx, &g, index, &numerator, &denominator, &reduced.scale)?
        } else {
            super::cancel::quotient_expression(
                ctx,
                &g,
                &reduced.scale,
                &reduced.numerator,
                &reduced.denominator,
            )?
        };
        let mut poles = reduced.nonzero;
        poles.push(reduced.common);
        guards.extend(removed_definedness(ctx, &g, &poles, &reduced.denominator)?);
        guards.extend(verin_core_functions::generator_guards(
            ctx,
            &g.expressions,
            &[value],
        )?);
        with_guards(ctx, value, &guards)?
    };
    if ctx.recording() {
        use verin_kernel::BuiltinFunction;
        crate::certificates::record_step(
            ctx,
            "apart",
            vec![Value::Expr(input), Value::Expr(*variable)],
            Value::Expr(result),
            ctx.claim_call(BuiltinFunction::Equal, &[input, result])?,
            "expansion",
            vec![input, result],
        )?;
    }
    Ok(Value::Expr(result))
}

fn remainder(ctx: &Ctx<'_>, a: &Poly, b: &Poly) -> Result<Poly, Error> {
    Ok(a.divide_with_remainder(b, ctx.run())
        .map_err(from_polynomial)?
        .1)
}

/// Invert `a` in Q[x]/(b) by tracking just its Bézout coefficient.
fn inverse_mod(ctx: &Ctx<'_>, a: Poly, b: &Poly) -> Result<Poly, Error> {
    let run = ctx.run();
    let (mut a, mut b) = (a, b.clone());
    let (mut s, mut t) = (Poly::constant(Rational::ONE), Poly::zero());
    while !b.is_zero() {
        ctx.check()?;
        let (q, r) = a.divide_with_remainder(&b, run).map_err(from_polynomial)?;
        let next = s.subtract(&q.multiply(&t, run)?, run)?;
        (a, b) = (b, r);
        (s, t) = (t, next);
    }
    if a.degree() != Some(0) {
        return Err(crate::error::internal(
            "a partial fraction's cofactor must be coprime to its denominator",
        ));
    }
    Ok(s.scale(&a.leading_coefficient().reciprocal()?, run)?)
}

fn decompose(
    ctx: &Ctx<'_>,
    g: &Generators,
    index: usize,
    numerator: &IntegerPolynomial,
    denominator: &IntegerPolynomial,
    scale: &Rational,
) -> Result<Expr, Error> {
    let run = ctx.run();
    let p = Poly::from_integer_polynomial(numerator);
    let q = Poly::from_integer_polynomial(denominator);
    let (polynomial, rest) = p.divide_with_remainder(&q, run).map_err(from_polynomial)?;
    let build = |p: &Poly| to_expression(ctx, g, &rational_sparse(p, g.count(), index, ctx)?);
    let mut terms = vec![build(&polynomial.scale(scale, run)?)?];
    if rest.is_zero() {
        return Ok(terms[0]);
    }
    let factors = denominator.factor(run).map_err(from_polynomial)?.factors;
    let dq = denominator.derivative(run)?;
    let integer_residues = numerator.degree() < denominator.degree();
    let rational_dq = Poly::from_integer_polynomial(&dq);
    let mut term = |scalar: &Poly, base: Expr, power: usize| -> Result<(), Error> {
        if !scalar.is_zero() {
            let coefficient = build(&scalar.scale(scale, run)?)?;
            let power = ctx.integer(Integer::from_u64(power as u64).negate())?;
            terms.push(product(ctx, &[coefficient, ctx.power(base, power)?])?);
        }
        Ok(())
    };
    for (factor, multiplicity) in factors {
        ctx.check()?;
        let base = to_expression(
            ctx,
            g,
            &crate::ring::to_rational(ctx, &from_univariate(g.count(), index, &factor))?,
        )?;
        if factor.degree() == Some(1) && multiplicity == 1 {
            let leading = factor.leading_coefficient();
            let root = Rational::new(factor.coefficient(0).negate(), leading.clone(), run)?;
            // At a simple pole r, A/(a(x-r)) has residue A/a.
            let (p_at, dq_at) = if integer_residues && root.denominator() == &Integer::ONE {
                (
                    Rational::from_integer(numerator.evaluate(root.numerator(), run)?),
                    Rational::from_integer(dq.evaluate(root.numerator(), run)?),
                )
            } else {
                (
                    rest.evaluate(&root, run)?,
                    rational_dq.evaluate(&root, run)?,
                )
            };
            let a = p_at
                .multiply(&Rational::from_integer(leading), run)?
                .divide(&dq_at, run)?;
            term(&Poly::constant(a), base, 1)?;
            continue;
        }
        let exponent = u32::try_from(multiplicity).map_err(|_| {
            crate::error::internal("factor multiplicity exceeds polynomial degree range")
        })?;
        let power = factor.power(exponent, run)?;
        let cofactor = denominator
            .divide_exact(&power, run)
            .map_err(from_polynomial)?;
        let power = Poly::from_integer_polynomial(&power);
        let cofactor = remainder(ctx, &Poly::from_integer_polynomial(&cofactor), &power)?;
        let inverse = inverse_mod(ctx, cofactor, &power)?;
        let mut expansion = remainder(
            ctx,
            &remainder(ctx, &rest, &power)?.multiply(&inverse, run)?,
            &power,
        )?;
        let factor = Poly::from_integer_polynomial(&factor);
        for k in (1..=multiplicity).rev() {
            let (quotient, digit) = expansion
                .divide_with_remainder(&factor, run)
                .map_err(from_polynomial)?;
            term(&digit, base, k)?;
            expansion = quotient;
        }
    }
    sum(ctx, &terms)
}
