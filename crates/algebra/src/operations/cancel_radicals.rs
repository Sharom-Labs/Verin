//! A bounded zero test in the algebraic coordinates of a fraction.
//!
//! The free polynomial GCD treats a radical of a sum and the sum itself
//! as unrelated. For zero testing only, reduce its numerator using the
//! exact monic relations t^k = base. Leave the original denominator and
//! every original nonzero obligation alone.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, NodeView, Rational};
use verin_polynomials::MultivariateRationalPolynomial as Poly;

use crate::convert::{Fraction, Generators, Mode, to_fraction};
use crate::error::from_polynomial;

const MAX_TERMS: usize = 512;
const MAX_ROOTS: usize = 8;

fn modest_radical_base(ctx: &Ctx<'_>, e: Expr, remaining: &mut usize) -> Result<bool, Error> {
    if *remaining == 0 {
        return Ok(false);
    }
    *remaining -= 1;
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(e)?
    else {
        return Ok(true);
    };
    if function == B::Multiply.id() || function == B::Add.id() {
        for &a in arguments {
            if !modest_radical_base(ctx, a, remaining)? {
                return Ok(false);
            }
        }
    } else if function == B::Power.id() {
        let [base, exponent] = arguments else {
            return Ok(false);
        };
        match ctx.view(*exponent)? {
            NodeView::Integer(n) if n.to_i64().is_some_and(|value| (1..=4).contains(&value)) => {
                return modest_radical_base(ctx, *base, remaining);
            }
            NodeView::Rational(q) if !q.numerator().is_negative() => (),
            _ => return Ok(false),
        }
    }
    Ok(true)
}

pub(super) fn zero(
    ctx: &Ctx<'_>,
    e: Expr,
    generators: &Generators,
    fraction: &Fraction,
) -> Result<bool, Error> {
    if fraction.numerator.is_zero() || fraction.numerator.terms().len() > MAX_TERMS {
        return Ok(false);
    }
    let mut sources = vec![e];
    for (index, base, reciprocal, order) in generators.root_generators() {
        if reciprocal
            || !(2..=8).contains(&order)
            || !fraction
                .numerator
                .terms()
                .iter()
                .any(|(m, _)| m.exponents()[index] >= order)
        {
            continue;
        }
        if let NodeView::Call {
            function,
            arguments,
        } = ctx.view(base)?
            && function == B::Add.id()
            && arguments.len() <= 8
            && modest_radical_base(ctx, base, &mut 48)?
        {
            sources.push(base);
            if sources.len() > MAX_ROOTS + 1 {
                return Ok(false);
            }
        }
    }
    if sources.len() == 1 {
        return Ok(false);
    }
    // Expose the ordinary generators inside the radicands. This is a
    // separate coordinate system, so the caller's pole guards are built
    // from its original reading, not from this test's new variables.
    let g = Generators::of(ctx, &sources, Mode::Fraction)?;
    let mut numerator = to_fraction(ctx, &g, e)?.numerator;
    let mut relations = Vec::new();
    for (index, base, reciprocal, order) in g.root_generators() {
        ctx.check()?;
        if reciprocal || !(2..=8).contains(&order) || !sources[1..].contains(&base) {
            continue;
        }
        let rhs = to_fraction(ctx, &g, base)?;
        if rhs.nonzero.is_empty()
            && rhs.denominator.terms().len() == 1
            && rhs.denominator.terms()[0].0.total_degree() == 0
            && rhs.denominator.terms()[0].1 == Rational::ONE
            && rhs.numerator.terms().len() <= 16
            && rhs
                .numerator
                .terms()
                .iter()
                .all(|(m, _)| m.exponents()[index] == 0)
        {
            relations.push((index, order, rhs.numerator));
        }
    }
    relations.sort_unstable_by_key(|&(index, _, _)| index);
    // Replace one block of powers per pass. This bounded loop declines
    // if combinations of algebraic relations would require a large basis.
    for _ in 0..MAX_ROOTS * 4 {
        ctx.check()?;
        if numerator.is_zero() {
            return Ok(true);
        }
        let Some((index, order, rhs)) = relations.iter().find(|(i, k, _)| {
            numerator
                .terms()
                .iter()
                .any(|(m, _)| m.exponents()[*i] >= *k)
        }) else {
            return Ok(false);
        };
        let mut terms = Vec::new();
        for (m, c) in numerator.terms() {
            let exponent = m.exponents()[*index];
            if exponent < *order {
                terms.push((m.clone(), c.clone()));
                continue;
            }
            let rest = m.with_exponent(*index, exponent - order);
            for (q, r) in rhs.terms() {
                terms.push((
                    rest.multiply(q).map_err(from_polynomial)?,
                    c.multiply(r, ctx.run())?,
                ));
            }
            if terms.len() > MAX_TERMS {
                return Ok(false);
            }
        }
        numerator = Poly::new(
            numerator.variable_count(),
            numerator.order(),
            terms,
            ctx.run(),
        )
        .map_err(from_polynomial)?;
    }
    Ok(numerator.is_zero())
}
