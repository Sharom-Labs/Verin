//! Quadratic surds. Only closed, exact rational coefficients are read;
//! selection never guesses a sign or substitutes the other square-root branch.

pub(crate) mod compact;
mod field;
mod laurent_square;

use verin_kernel::{
    BuiltinFunction as B, Ctx, Error, Expr, FunctionId, Integer, NodeView, Rational,
};

use super::Tools;
use crate::rewrite::{
    Rewrite, arguments_of, factor_slice, integer, power_parts, product, sign, small_integer, sum,
};

/// A closed expression with denestable roots need not be simplified one
/// denominator at a time: evaluate it in the common exact field.
pub(super) fn closed(tools: &mut Tools<'_, '_>, node: Expr) -> Result<Option<Rewrite>, Error> {
    let Some(output) = field::closed::normalize(tools.ctx, node)? else {
        return Ok(None);
    };
    tools.best(node, vec![Rewrite::new(output, &[])])
}

pub(crate) fn grouped_fractions(ctx: &Ctx<'_>, input: Expr) -> Result<Vec<Expr>, Error> {
    // Most sums never contain a large non-integral coefficient. Detect
    // that case before reading the field or allocating candidates.
    let Some(terms) = arguments_of(ctx, input, B::Add.id())? else {
        return Ok(Vec::new());
    };
    if !(4..=16).contains(&terms.len()) {
        return Ok(Vec::new());
    }
    for &e in terms {
        for &c in factor_slice(ctx, &e)? {
            if matches!(ctx.view(c)?, NodeView::Rational(q) if q.denominator().bit_length() > 64) {
                return field::grouped::candidates(ctx, input, true);
            }
        }
    }
    Ok(Vec::new())
}

pub(super) fn applies(tools: &Tools<'_, '_>, _: FunctionId, args: &[Expr]) -> Result<bool, Error> {
    let [_, exponent] = args else {
        return Ok(false);
    };
    Ok(matches!(tools.ctx.view(*exponent)?, NodeView::Rational(q)
        if q.numerator().to_i64().is_some_and(|n| n.unsigned_abs() == 1) && q.denominator().to_i64() == Some(2)))
}

/// `sqrt(a + b sqrt(c))` with positive `a,c`, and an exact square
/// discriminant `d² = a² − b²c`. The two radicands `(a ± d)/2` are
/// nonnegative; when `b < 0` subtract the *smaller* root.
pub(super) fn denest(
    tools: &mut Tools<'_, '_>,
    node: Expr,
    _root: bool,
) -> Result<Option<Rewrite>, Error> {
    let ctx = tools.ctx;
    let Some(&[base, exponent]) = arguments_of(ctx, node, B::Power.id())? else {
        return Ok(None);
    };
    if matches!(ctx.view(exponent)?, NodeView::Rational(q) if q.signum() < 0) {
        let Some(terms) = arguments_of(ctx, base, B::Add.id())? else {
            return Ok(None);
        };
        let Some(output) = field::nested::recover(ctx, terms, crate::rewrite::half(ctx)?)? else {
            return Ok(None);
        };
        if !verin_checking::checkers::roots::minimal::area(ctx, output, 48)?
            .is_some_and(|b| b.real_lower.signum() > 0)
        {
            return Ok(None);
        }
        return tools.best(
            node,
            vec![Rewrite::new(ctx.power(output, integer(ctx, -1)?)?, &[])],
        );
    }
    if let Some(terms) = arguments_of(ctx, base, B::Add.id())?
        && let Some(output) = field::sparse_square::recover(ctx, terms, exponent)?
        && let Some(rewrite) = tools.best(node, vec![Rewrite::new(output, &[])])?
    {
        return Ok(Some(rewrite));
    }
    if let Some(terms) = arguments_of(ctx, base, B::Add.id())?
        && let Some(output) = field::mixed_square::recover(ctx, node, terms, exponent)?
        && let Some(rewrite) = tools.best(node, vec![Rewrite::new(output, &[])])?
    {
        return Ok(Some(rewrite));
    }
    if let Some(terms) = arguments_of(ctx, base, B::Add.id())?
        && let Some(output) = field::nested::recover(ctx, terms, exponent)?
        && let Some(rewrite) = tools.best(node, vec![Rewrite::new(output, &[])])?
    {
        return Ok(Some(rewrite));
    }
    if !tools.exploring
        && let Some(output) = laurent_square::recover(tools, base, exponent)?
        && let Some(rewrite) = tools.best(node, vec![Rewrite::new(output, &[])])?
        && verin_checking::exact_simplification(ctx, node, output)?
    {
        return Ok(Some(rewrite));
    }
    let simple = match surd(ctx, base)? {
        Some(form) => Some(form),
        None => match expand_radical_products(ctx, base, exponent)? {
            Some(expanded) => surd(ctx, expanded)?,
            None => None,
        },
    };
    let Some((a, b, c)) = simple else {
        return match arguments_of(ctx, base, B::Add.id())? {
            Some(terms @ [_, _, _, _]) => denest_three_radicals(tools, node, terms, exponent),
            Some(terms) => {
                if let Some(rewrite) = factor_positive_sum(tools, node, terms, exponent)? {
                    return Ok(Some(rewrite));
                }
                if terms.len() >= 8 {
                    let layouts = field::grouped::candidates(ctx, base, false)?
                        .into_iter()
                        .map(|e| Ok(Rewrite::new(ctx.power(e, exponent)?, &[])))
                        .collect::<Result<Vec<_>, Error>>()?;
                    return tools.best(node, layouts);
                }
                Ok(None)
            }
            None => Ok(None),
        };
    };
    if a <= 0 {
        return Ok(None);
    }
    let a = i128::from(a);
    let b2c = i128::from(b).pow(2).checked_mul(i128::from(c));
    let Some(delta) = b2c.and_then(|v| u128::try_from(a * a - v).ok()) else {
        return Ok(None);
    };
    let d = delta.isqrt();
    if d * d != delta {
        return Ok(None);
    }
    let (Ok(u), Ok(v)) = (i64::try_from(a + d as i128), i64::try_from(a - d as i128)) else {
        return Ok(None);
    };
    let root = |z| ctx.power(ctx.multiply(integer(ctx, z)?, exponent)?, exponent);
    let (u, v) = (root(u)?, root(v)?);
    let output = ctx.add(
        u,
        if b < 0 {
            ctx.multiply(integer(ctx, -1)?, v)?
        } else {
            v
        },
    )?;
    tools.best(
        node,
        vec![Rewrite::new(
            output,
            &["Verin.Rules.simplifyRadicalPositiveSquare"],
        )],
    )
}

/// Limit distributivity inside roots to a small sum of products of
/// closed surds. Do not expand a generic symbolic radicand to look for a
/// denesting candidate.
fn expand_radical_products(ctx: &Ctx<'_>, base: Expr, half: Expr) -> Result<Option<Expr>, Error> {
    let Some(terms) = arguments_of(ctx, base, B::Add.id())? else {
        return Ok(None);
    };
    if terms.len() > 8 {
        return Ok(None);
    }
    let mut had_sum = false;
    let mut expanded = Vec::new();
    for &term in terms {
        let factors = factor_slice(ctx, &term)?;
        if factors.len() > 6 {
            return Ok(None);
        }
        let mut choices = Vec::new();
        for factor in factors {
            let parts = match ctx.view(*factor)? {
                NodeView::Call {
                    function,
                    arguments,
                } if function == B::Add.id() => {
                    had_sum = true;
                    arguments
                }
                _ => std::slice::from_ref(factor),
            };
            if parts.len() > 4 {
                return Ok(None);
            }
            for &part in parts {
                let factors = factor_slice(ctx, &part)?;
                if factors.len() > 2 {
                    return Ok(None);
                }
                for &f in factors {
                    if crate::rewrite::is_number(ctx, f)? {
                        continue;
                    }
                    let (radicand, exp) = power_parts(ctx, f)?;
                    if exp != Some(half)
                        || !crate::rewrite::is_number(ctx, radicand)?
                        || !sign(ctx, radicand)?.positive
                    {
                        return Ok(None);
                    }
                }
            }
            choices.push(parts);
        }
        if !choices.iter().any(|parts| parts.len() > 1) {
            expanded.push(term);
            continue;
        }
        let mut term = vec![integer(ctx, 1)?];
        for parts in choices {
            if term.len().saturating_mul(parts.len()) > 16 {
                return Ok(None);
            }
            let mut next = Vec::new();
            for &x in &term {
                for &y in parts {
                    next.push(ctx.multiply(x, y)?);
                }
            }
            term = next;
        }
        expanded.extend(term);
        if expanded.len() > 24 {
            return Ok(None);
        }
    }
    if had_sum {
        Ok(Some(sum(ctx, &expanded)?))
    } else {
        Ok(None)
    }
}

/// Look for `(sqrt(A) + sqrt(B))²` in a rational constant plus three
/// positive simple radicals. If `p+q` is the cross term and `t` is the
/// radical in `B`, comparing `(p+q)² = 4 A B` gives `A = pq/(2t)` and
/// `4A(constant-A) = p²+q²`. Try all three choices for `t`.
fn denest_three_radicals(
    tools: &mut Tools<'_, '_>,
    node: Expr,
    terms: &[Expr],
    half: Expr,
) -> Result<Option<Rewrite>, Error> {
    let ctx = tools.ctx;
    let two = integer(ctx, 2)?;
    let mut constant = None;
    let mut radicals = Vec::with_capacity(3);
    let rational = |e| -> Result<bool, Error> {
        Ok(matches!(
            ctx.view(e)?,
            NodeView::Integer(_) | NodeView::Rational(_)
        ))
    };
    for &term in terms {
        if !sign(ctx, term)?.positive {
            return Ok(None);
        }
        if rational(term)? {
            if constant.replace(term).is_some() {
                return Ok(None);
            }
        } else {
            let (coefficient, root) = match *factor_slice(ctx, &term)? {
                [root] => (integer(ctx, 1)?, root),
                [a, b] if rational(a)? => (a, b),
                [a, b] if rational(b)? => (b, a),
                _ => return Ok(None),
            };
            let (radicand, exp) = power_parts(ctx, root)?;
            if exp != Some(half) || !rational(radicand)? || !sign(ctx, radicand)?.positive {
                return Ok(None);
            }
            let squared = ctx.multiply(ctx.power(coefficient, two)?, radicand)?;
            radicals.push((term, squared));
        }
    }
    let (Some(constant), &[_, _, _]) = (constant, radicals.as_slice()) else {
        return Ok(None);
    };
    let minus_one = integer(ctx, -1)?;
    let four = integer(ctx, 4)?;
    let mut candidates = Vec::new();
    let mut factorable = false;
    for (i, &(t, tt)) in radicals.iter().enumerate() {
        let (_, pp) = radicals[(i + 1) % 3];
        let (_, qq) = radicals[(i + 2) % 3];
        let denominator = ctx.multiply(four, tt)?;
        let squares = ctx.multiply(pp, qq)?;
        let a = ctx.power(
            ctx.multiply(squares, ctx.power(denominator, minus_one)?)?,
            half,
        )?;
        if !rational(a)? || !sign(ctx, a)?.positive {
            continue;
        }
        let b0 = ctx.add(constant, ctx.multiply(minus_one, a)?)?;
        // A two-by-two product requires constant*t = p*q, i.e.
        // constant = 2A. Reuse the denesting arithmetic for the test.
        factorable |= b0 == a;
        if product(ctx, &[four, a, b0])? != ctx.add(pp, qq)? {
            continue;
        }
        // b0 is positive by the verified equality, and t is positive
        // by construction. The cross term is the positive square root.
        let b = ctx.add(b0, t)?;
        let output = ctx.add(ctx.power(a, half)?, ctx.power(b, half)?)?;
        candidates.push(Rewrite::new(
            output,
            &["Verin.Rules.simplifyRadicalPositiveSquare"],
        ));
    }
    if let Some(rewrite) = tools.best(node, candidates)? {
        return Ok(Some(rewrite));
    }
    if factorable {
        return factor_pairs(tools, node, terms, constant, half);
    }
    Ok(None)
}

/// Find a binomial factor of a positive sum of rational surds. For each
/// candidate ratio, pair terms in the ratio 1:r, then factor (1+r) out
/// of all the pairs. The support limit keeps this a cheap simplification
/// pass, not an unbounded factor search.
fn factor_positive_sum(
    tools: &mut Tools<'_, '_>,
    node: Expr,
    terms: &[Expr],
    half: Expr,
) -> Result<Option<Rewrite>, Error> {
    let ctx = tools.ctx;
    if !(6..=16).contains(&terms.len()) || !terms.len().is_multiple_of(2) {
        return Ok(None);
    }
    let mut pivot = None;
    for &term in terms {
        if !sign(ctx, term)?.positive {
            return Ok(None);
        }
        let [first, rest @ ..] = factor_slice(ctx, &term)? else {
            return Ok(None);
        };
        let (coefficient, radical) = match ctx.view(*first)? {
            NodeView::Integer(_) | NodeView::Rational(_) => (Some(*first), rest),
            _ => (None, std::slice::from_ref(first)),
        };
        match radical {
            [] if coefficient.is_some() && pivot.is_none() => pivot = coefficient,
            [root] => {
                let (radicand, exponent) = power_parts(ctx, *root)?;
                if exponent != Some(half)
                    || !matches!(
                        ctx.view(radicand)?,
                        NodeView::Integer(_) | NodeView::Rational(_)
                    )
                    || !sign(ctx, radicand)?.positive
                {
                    return Ok(None);
                }
            }
            _ => return Ok(None),
        }
    }
    let Some(pivot) = pivot else { return Ok(None) };
    factor_pairs(tools, node, terms, pivot, half)
}

fn factor_pairs(
    tools: &mut Tools<'_, '_>,
    node: Expr,
    terms: &[Expr],
    pivot: Expr,
    half: Expr,
) -> Result<Option<Rewrite>, Error> {
    let ctx = tools.ctx;
    let minus = integer(ctx, -1)?;
    let one = integer(ctx, 1)?;
    let inverse = ctx.power(pivot, minus)?;
    let mut candidates = Vec::new();
    for (i, &term) in terms.iter().enumerate() {
        super::checkpoint(ctx, i)?;
        if term == pivot {
            continue;
        }
        let ratio = ctx.multiply(term, inverse)?;
        let mut unused = terms.to_vec();
        let mut lower = Vec::with_capacity(terms.len() / 2);
        while let Some(x) = unused.pop() {
            let high = ctx.multiply(x, ratio)?;
            if let Some(j) = unused.iter().position(|&t| t == high) {
                unused.swap_remove(j);
                lower.push(x);
            } else {
                // Division of simple positive surds can be done by taking
                // the positive root of the quotient of their squares.
                let two = integer(ctx, 2)?;
                let inverse_square = ctx.power(ctx.power(ratio, two)?, minus)?;
                let low = ctx.power(ctx.multiply(ctx.power(x, two)?, inverse_square)?, half)?;
                let Some(j) = unused.iter().position(|&t| t == low) else {
                    break;
                };
                unused.swap_remove(j);
                lower.push(low);
            }
        }
        if lower.len() * 2 != terms.len() {
            continue;
        }
        let first = factor_slice(ctx, &ratio)?[0];
        let scale = if let NodeView::Rational(q) = ctx.view(first)? {
            ctx.integer(q.denominator().clone())?
        } else {
            one
        };
        let inverse_scale = ctx.power(scale, minus)?;
        let left = ctx.add(scale, ctx.multiply(scale, ratio)?)?;
        let right = sum(
            ctx,
            &lower
                .iter()
                .map(|&x| ctx.multiply(x, inverse_scale))
                .collect::<Result<Vec<_>, _>>()?,
        )?;
        let output = ctx.power(ctx.multiply(left, right)?, half)?;
        candidates.push(Rewrite::new(
            output,
            &["Verin.Rules.simplifyRadicalFactorPairs"],
        ));
    }
    tools.best(node, candidates)
}

pub(super) fn reciprocal(
    tools: &Tools<'_, '_>,
    _: FunctionId,
    args: &[Expr],
) -> Result<bool, Error> {
    let [_, exponent] = args else {
        return Ok(false);
    };
    Ok(small_integer(tools.ctx, *exponent)? == Some(-1))
}

/// Divide by the nonzero rational norm of a closed quadratic surd.
pub(super) fn rationalize(
    tools: &mut Tools<'_, '_>,
    node: Expr,
    _root: bool,
) -> Result<Option<Rewrite>, Error> {
    let ctx = tools.ctx;
    let Some(&[base, _]) = arguments_of(ctx, node, B::Power.id())? else {
        return Ok(None);
    };
    let Some((a, b, c)) = surd(ctx, base)? else {
        let Some(output) = field::reciprocal(ctx, base)? else {
            return Ok(None);
        };
        return tools.best(node, vec![Rewrite::new(output, &[])]);
    };
    let a = i128::from(a);
    let b = i128::from(b);
    let Some(norm) = b
        .pow(2)
        .checked_mul(i128::from(c))
        .map(|v| a * a - v)
        .filter(|&n| n != 0)
    else {
        return Ok(None);
    };
    let fraction = |n| {
        ctx.rational(Rational::new(
            Integer::from_i128(n),
            Integer::from_i128(norm),
            ctx.run(),
        )?)
    };
    let radical = ctx.power(integer(ctx, c)?, crate::rewrite::half(ctx)?)?;
    let output = ctx.add(fraction(a)?, ctx.multiply(fraction(-b)?, radical)?)?;
    tools.best(
        node,
        vec![Rewrite::new(
            output,
            &["Verin.Rules.simplifyRadicalInverse"],
        )],
    )
}

/// Read the canonical sum's rational part and signed radical.
fn surd(ctx: &Ctx<'_>, e: Expr) -> Result<Option<(i64, i64, i64)>, Error> {
    let Some(&[left, right]) = arguments_of(ctx, e, B::Add.id())? else {
        return Ok(None);
    };
    let (a, radical) = if let Some(a) = small_integer(ctx, left)? {
        (a, right)
    } else if let Some(a) = small_integer(ctx, right)? {
        (a, left)
    } else {
        return Ok(None);
    };
    let (b, root) = if let Some(&[factor, root]) = arguments_of(ctx, radical, B::Multiply.id())? {
        let Some(b) = small_integer(ctx, factor)? else {
            return Ok(None);
        };
        (b, root)
    } else {
        (1, radical)
    };
    let Some(&[c, half]) = arguments_of(ctx, root, B::Power.id())? else {
        return Ok(None);
    };
    if !matches!(ctx.view(half)?, NodeView::Rational(q)
        if q.numerator().to_i64() == Some(1) && q.denominator().to_i64() == Some(2))
    {
        return Ok(None);
    }
    Ok(small_integer(ctx, c)?.filter(|&c| c > 0).map(|c| (a, b, c)))
}
