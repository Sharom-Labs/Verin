//! Proper fractions whose rational linear denominator factors are given.
//! Avoid expanding and refactoring a denominator that is already split.

mod repeated;

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, Integer, NodeView, Rational};

use crate::convert::{Generators, Mode, product, sum, to_polynomial};
use crate::ring::rational_dense;

/// Residues at simple poles, truncated local quotients at repeated ones,
/// and guards for any roots removed entirely by cancellation.
pub(super) fn proper(
    ctx: &Ctx<'_>,
    e: Expr,
    variable: Expr,
) -> Result<Option<(Expr, Vec<Expr>)>, Error> {
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(e)?
    else {
        return Ok(None);
    };
    if function != B::Multiply.id() || arguments.len() < 4 {
        return Ok(None);
    }
    let mut denominator = Vec::new();
    let mut numerator = Vec::new();
    let mut degree = 0;
    for &term in arguments {
        ctx.check()?;
        if let NodeView::Call {
            function,
            arguments: [base, index],
        } = ctx.view(term)?
            && function == B::Power.id()
            && let NodeView::Integer(n) = ctx.view(*index)?
            && n.is_negative()
        {
            let Some(order) = n
                .to_i64()
                .and_then(|n| n.checked_neg())
                .filter(|&n| n <= 32)
            else {
                return Ok(None);
            };
            degree += order as usize;
            denominator.push((*base, order as u32));
        } else {
            numerator.push(term);
        }
    }
    if denominator.len() < 4 {
        return Ok(None);
    }
    let numerator = product(ctx, &numerator)?;
    let g = Generators::of(ctx, &[numerator, variable], Mode::Polynomial)?;
    if g.expressions.as_slice() != [variable] {
        return Ok(None);
    }
    let p = rational_dense(&to_polynomial(ctx, &g, numerator)?, 0)?;
    if p.degree().is_some_and(|n| n >= degree) {
        return Ok(None);
    }
    let run = ctx.run();
    let mut scale = Rational::ONE;
    let mut roots = Vec::with_capacity(denominator.len());
    let mut orders = Vec::with_capacity(denominator.len());
    for (e, order) in denominator {
        let g = Generators::of(ctx, &[e], Mode::Polynomial)?;
        if g.expressions.as_slice() != [variable] {
            return Ok(None);
        }
        let affine = to_polynomial(ctx, &g, e)?;
        if affine.total_degree() != Some(1) {
            return Ok(None);
        }
        let linear = rational_dense(&affine, 0)?;
        let leading = linear.leading_coefficient();
        roots.push(linear.coefficient(0).negate().divide(&leading, run)?);
        orders.push(order);
        for _ in 0..order {
            scale = scale.multiply(&leading, run)?;
        }
    }
    if degree != roots.len() {
        return repeated::proper(ctx, &p, variable, &scale, &roots, &orders);
    }
    // A non-monic q contributes its leading coefficient to each q'(r).
    let mut reciprocals = Vec::with_capacity(roots.len());
    if let Some((step_scale, weights)) = progression_weights(ctx, &roots)? {
        let leading = scale.multiply(&step_scale, run)?;
        for weight in weights {
            reciprocals.push(
                leading
                    .multiply(&Rational::from_integer(weight), run)?
                    .reciprocal()?,
            );
        }
    } else if roots.iter().all(|r| r.denominator() == &Integer::ONE) {
        let integers = roots.iter().map(Rational::numerator).collect::<Vec<_>>();
        let mut weights = vec![Integer::ONE; integers.len()];
        for (i, r) in integers.iter().enumerate() {
            ctx.check()?;
            for j in i + 1..integers.len() {
                let diff = r.subtract(integers[j]);
                if diff.is_zero() {
                    return repeated::proper(ctx, &p, variable, &scale, &roots, &orders);
                }
                weights[i] = weights[i].multiply(&diff, run)?;
                weights[j] = weights[j].multiply(&diff.negate(), run)?;
            }
        }
        for weight in weights {
            reciprocals.push(
                scale
                    .multiply(&Rational::from_integer(weight), run)?
                    .reciprocal()?,
            );
        }
    } else {
        let mut weights = vec![scale.clone(); roots.len()];
        for (i, r) in roots.iter().enumerate() {
            for j in i + 1..roots.len() {
                let diff = r.subtract(&roots[j], run)?;
                if diff.is_zero() {
                    return repeated::proper(ctx, &p, variable, &scale, &roots, &orders);
                }
                weights[i] = weights[i].multiply(&diff, run)?;
                weights[j] = weights[j].multiply(&diff.negate(), run)?;
            }
        }
        for weight in weights {
            reciprocals.push(weight.reciprocal()?);
        }
    }
    let mut terms = Vec::with_capacity(roots.len());
    let mut guards = Vec::new();
    let minus_one = ctx.integer(Integer::from_i64(-1))?;
    for (root, weight) in roots.into_iter().zip(reciprocals) {
        let residue = p.evaluate(&root, run)?.multiply(&weight, run)?;
        let pole = ctx.rational(root)?;
        if residue.is_zero() {
            guards.push(ctx.construct_builtin(B::NotEqual, &[variable, pole])?);
        } else {
            let denominator = ctx.add(variable, ctx.multiply(minus_one, pole)?)?;
            terms.push(ctx.multiply(ctx.rational(residue)?, ctx.power(denominator, minus_one)?)?);
        }
    }
    Ok(Some((sum(ctx, &terms)?, guards)))
}

/// For sorted roots r_i = a + i*h, the monic denominator derivative at
/// root i is h^m * (-1)^(m-i) * i! * (m-i)!, where m is the last index.
/// Consecutive derivatives differ by the exact ratio -(i+1)/(m-i).
/// Return the common scale separately: the recurrence only updates the
/// integer factorial part, even when the spacing is a nonintegral rational.
fn progression_weights(
    ctx: &Ctx<'_>,
    roots: &[Rational],
) -> Result<Option<(Rational, Vec<Integer>)>, Error> {
    if roots.len() < 2 {
        return Ok(None);
    }
    let last = roots.len() - 1;
    let Ok(exponent) = i64::try_from(last) else {
        return Ok(None);
    };
    let mut order: Vec<_> = (0..roots.len()).collect();
    order.sort_unstable_by_key(|&i| &roots[i]);
    let run = ctx.run();
    let step = roots[order[1]].subtract(&roots[order[0]], run)?;
    if step.is_zero() {
        return Ok(None);
    }
    for pair in order.windows(2) {
        ctx.check()?;
        if roots[pair[1]].subtract(&roots[pair[0]], run)? != step {
            return Ok(None);
        }
    }
    let step_scale = step.power(exponent, run)?;
    let mut weight = Integer::ONE;
    for k in 2..=last {
        ctx.check()?;
        weight = weight.multiply(&Integer::from_u64(k as u64), run)?;
    }
    if !last.is_multiple_of(2) {
        weight = weight.negate();
    }
    let mut weights = vec![Integer::ZERO; roots.len()];
    for (i, &index) in order[..last].iter().enumerate() {
        ctx.check()?;
        let (next, rest) = weight
            .multiply(&Integer::from_u64((i + 1) as u64), run)?
            .divide_floor(&Integer::from_u64((last - i) as u64), run)?;
        if !rest.is_zero() {
            return Ok(None);
        }
        weights[index] = weight;
        weight = next.negate();
    }
    weights[order[last]] = weight;
    Ok(Some((step_scale, weights)))
}
