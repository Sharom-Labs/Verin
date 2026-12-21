//! Bounded intermediate moves of the Fu strategy. Growing forms are only
//! intermediates: the outer cost still decides whether to accept a result.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, FactBits, NodeView, Value};

use super::{Tools, trig};
use crate::rewrite::{
    Rewrite, argument_of, arguments_of, factor_slice, integer, power_parts, product, small_integer,
    sum, terms,
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Wave {
    Sin,
    Cos,
    Tan,
}

impl Wave {
    fn call(self, ctx: &Ctx<'_>, u: Expr) -> Result<Expr, Error> {
        ctx.construct_builtin(
            match self {
                Self::Sin => B::Sin,
                Self::Cos => B::Cos,
                Self::Tan => B::Tan,
            },
            &[u],
        )
    }
}

fn wave(ctx: &Ctx<'_>, e: Expr) -> Result<Option<(Wave, Expr)>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments: &[u],
        } if function == B::Sin.id() => Some((Wave::Sin, u)),
        NodeView::Call {
            function,
            arguments: &[u],
        } if function == B::Cos.id() => Some((Wave::Cos, u)),
        NodeView::Call {
            function,
            arguments: &[u],
        } if function == B::Tan.id() => Some((Wave::Tan, u)),
        _ => None,
    })
}

fn scale(ctx: &Ctx<'_>, x: Expr, n: i64) -> Result<Expr, Error> {
    ctx.multiply(integer(ctx, n)?, x)
}

fn half(ctx: &Ctx<'_>, x: Expr) -> Result<Expr, Error> {
    ctx.multiply(ctx.power(integer(ctx, 2)?, integer(ctx, -1)?)?, x)
}

fn minus(ctx: &Ctx<'_>, x: Expr, y: Expr) -> Result<Expr, Error> {
    ctx.add(x, scale(ctx, y, -1)?)
}

fn divide(ctx: &Ctx<'_>, x: Expr, y: Expr) -> Result<Expr, Error> {
    ctx.multiply(x, ctx.power(y, integer(ctx, -1)?)?)
}

fn nonzero(ctx: &Ctx<'_>, x: Expr) -> Result<bool, Error> {
    Ok(ctx
        .facts(x)?
        .bits
        .contains(FactBits::NONZERO | FactBits::POSITIVE | FactBits::NEGATIVE))
}

/// TR8, TR13 and TRmorrie. Preserve denominator obstructions: tangent's
/// product is rewritten through cosines, never through a new tangent pole.
fn pair(ctx: &Ctx<'_>, f: Wave, a: Expr, g: Wave, b: Expr) -> Result<Option<Expr>, Error> {
    if (f == Wave::Tan) != (g == Wave::Tan) {
        return Ok(None);
    }
    let add = ctx.add(a, b)?;
    let sub = minus(ctx, a, b)?;
    Ok(Some(match (f, g) {
        (Wave::Cos, Wave::Cos) => half(
            ctx,
            ctx.add(Wave::Cos.call(ctx, add)?, Wave::Cos.call(ctx, sub)?)?,
        )?,
        (Wave::Sin, Wave::Sin) => half(
            ctx,
            minus(ctx, Wave::Cos.call(ctx, sub)?, Wave::Cos.call(ctx, add)?)?,
        )?,
        (Wave::Sin, Wave::Cos) => half(
            ctx,
            ctx.add(Wave::Sin.call(ctx, add)?, Wave::Sin.call(ctx, sub)?)?,
        )?,
        (Wave::Cos, Wave::Sin) => return pair(ctx, g, b, f, a),
        (Wave::Tan, Wave::Tan) => {
            let den = ctx.multiply(Wave::Cos.call(ctx, a)?, Wave::Cos.call(ctx, b)?)?;
            minus(
                ctx,
                integer(ctx, 1)?,
                divide(ctx, Wave::Cos.call(ctx, add)?, den)?,
            )?
        }
        _ => return Ok(None),
    }))
}

pub(super) fn multiply_to_sum(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    let factors = factor_slice(ctx, &e)?;
    if factors.len() > 16 {
        return Ok(e);
    }
    // A power of two supplies a pair even after canonical construction
    // combines the equal factors.
    for (k, &factor) in factors.iter().enumerate() {
        let (base, exponent) = power_parts(ctx, factor)?;
        if let Some(exponent) = exponent
            && let Some(n @ 2..=4) = small_integer(ctx, exponent)?
            && let Some((kind, angle)) = wave(ctx, base)?
            && kind != Wave::Tan
            && let Some(replacement) = pair(ctx, kind, angle, kind, angle)?
        {
            let mut factors = factors.to_vec();
            factors[k] = replacement;
            if n > 2 {
                factors.push(ctx.power(base, integer(ctx, n - 2)?)?);
            }
            return product(ctx, &factors);
        }
    }
    let mut first = None;
    for (j, &right) in factors.iter().enumerate() {
        let Some((g, b)) = wave(ctx, right)? else {
            continue;
        };
        if let Some((i, f, a)) = first {
            if let Some(replacement) = pair(ctx, f, a, g, b)? {
                let mut factors = factors.to_vec();
                factors[i] = replacement;
                factors.remove(j);
                return product(ctx, &factors);
            }
        } else {
            first = Some((j, g, b));
        }
    }
    Ok(e)
}

/// TR9. Equal or opposite coefficients are enough for the pair formula;
/// leave heterogeneous terms for the next matching pass.
pub(super) fn sum_to_product(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    fn read(ctx: &Ctx<'_>, e: Expr) -> Result<Option<(Wave, Expr, Expr)>, Error> {
        let parts = factor_slice(ctx, &e)?;
        for (i, &part) in parts.iter().enumerate() {
            if let Some((kind, angle)) = wave(ctx, part)?
                && kind != Wave::Tan
            {
                let mut parts = parts.to_vec();
                parts.remove(i);
                return Ok(Some((kind, angle, product(ctx, &parts)?)));
            }
        }
        Ok(None)
    }
    let Some(list) = arguments_of(ctx, e, B::Add.id())? else {
        return Ok(e);
    };
    if !(2..=16).contains(&list.len()) {
        return Ok(e);
    }
    for (i, &l) in list.iter().enumerate() {
        let Some((f, a, weight)) = read(ctx, l)? else {
            continue;
        };
        for (j, &r) in list.iter().enumerate().skip(i + 1) {
            let Some((g, b, w)) = read(ctx, r)? else {
                continue;
            };
            if f != g {
                continue;
            }
            let equal = w == weight;
            if !equal && w != scale(ctx, weight, -1)? {
                continue;
            }
            let mid = half(ctx, ctx.add(a, b)?)?;
            let gap = half(ctx, minus(ctx, a, b)?)?;
            let (head, tail, sign) = match (f, equal) {
                (Wave::Sin, true) => (Wave::Sin, Wave::Cos, 2),
                (Wave::Sin, false) => (Wave::Cos, Wave::Sin, 2),
                (Wave::Cos, true) => (Wave::Cos, Wave::Cos, 2),
                (Wave::Cos, false) => (Wave::Sin, Wave::Sin, -2),
                (Wave::Tan, _) => unreachable!(),
            };
            let fused = product(
                ctx,
                &[
                    scale(ctx, weight, sign)?,
                    head.call(ctx, mid)?,
                    tail.call(ctx, gap)?,
                ],
            )?;
            let mut out = list.to_vec();
            out[i] = fused;
            out.remove(j);
            return sum(ctx, &out);
        }
    }
    Ok(e)
}

/// TR10–12. A two-term angle or a double angle, avoiding artificial poles.
pub(super) fn expand_angle(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    let Some((kind, u)) = wave(ctx, e)? else {
        return Ok(e);
    };
    let (a, b) = match arguments_of(ctx, u, B::Add.id())? {
        Some(&[a, b]) => (a, b),
        _ => {
            let factors = factor_slice(ctx, &u)?;
            let Some(position) = factors.iter().position(
                |&f| matches!(ctx.view(f), Ok(NodeView::Integer(n)) if n.to_i64() == Some(2)),
            ) else {
                return Ok(e);
            };
            let mut factors = factors.to_vec();
            factors.remove(position);
            let a = product(ctx, &factors)?;
            (a, a)
        }
    };
    if kind == Wave::Tan {
        if !nonzero(ctx, Wave::Cos.call(ctx, a)?)? || !nonzero(ctx, Wave::Cos.call(ctx, b)?)? {
            return Ok(e);
        }
        let a = Wave::Tan.call(ctx, a)?;
        let b = Wave::Tan.call(ctx, b)?;
        return divide(
            ctx,
            ctx.add(a, b)?,
            minus(ctx, integer(ctx, 1)?, ctx.multiply(a, b)?)?,
        );
    }
    let (sa, ca) = (Wave::Sin.call(ctx, a)?, Wave::Cos.call(ctx, a)?);
    let (sb, cb) = if a == b {
        (sa, ca)
    } else {
        (Wave::Sin.call(ctx, b)?, Wave::Cos.call(ctx, b)?)
    };
    if kind == Wave::Sin {
        ctx.add(ctx.multiply(sa, cb)?, ctx.multiply(ca, sb)?)
    } else {
        minus(ctx, ctx.multiply(ca, cb)?, ctx.multiply(sa, sb)?)
    }
}

/// Apply a Fu move throughout a bounded arithmetic tree, leaving other
/// heads opaque. TR1, TR3 and TR4 already happen in ordinary construction.
fn map_waves(
    ctx: &Ctx<'_>,
    e: Expr,
    left: &mut usize,
    transform: fn(&Ctx<'_>, Expr) -> Result<Expr, Error>,
) -> Result<Expr, Error> {
    if *left == 0 {
        return Ok(e);
    }
    *left -= 1;
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(e)?
    else {
        return Ok(e);
    };
    let rebuilt = if [B::Add, B::Multiply, B::Power]
        .iter()
        .any(|b| function == b.id())
    {
        let a = arguments
            .iter()
            .map(|&x| map_waves(ctx, x, left, transform))
            .collect::<Result<Vec<_>, _>>()?;
        if a == arguments {
            e
        } else {
            ctx.construct(function, &a)?
        }
    } else {
        e
    };
    transform(ctx, rebuilt)
}

/// TR2. Both forms retain the same cosine obstruction.
fn tangent_ratio(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    let Some(u) = argument_of(ctx, e, B::Tan.id())? else {
        return Ok(e);
    };
    divide(ctx, Wave::Sin.call(ctx, u)?, Wave::Cos.call(ctx, u)?)
}

/// TR5/TR6: a nonnegative literal exponent through four; keep the
/// unpaired wave in the odd case. No fractional-power branch is changed.
fn switch_square(ctx: &Ctx<'_>, e: Expr, from: Wave, to: Wave) -> Result<Expr, Error> {
    let (base, Some(exponent)) = power_parts(ctx, e)? else {
        return Ok(e);
    };
    let Some(n @ 2..=4) = small_integer(ctx, exponent)? else {
        return Ok(e);
    };
    let Some((kind, angle)) = wave(ctx, base)? else {
        return Ok(e);
    };
    if kind != from {
        return Ok(e);
    }
    let square = ctx.power(to.call(ctx, angle)?, integer(ctx, 2)?)?;
    let replacement = ctx.power(minus(ctx, integer(ctx, 1)?, square)?, integer(ctx, n / 2)?)?;
    if n % 2 == 0 {
        Ok(replacement)
    } else {
        ctx.multiply(base, replacement)
    }
}

fn switch_sine_square(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    switch_square(ctx, e, Wave::Sin, Wave::Cos)
}

fn switch_cosine_square(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    switch_square(ctx, e, Wave::Cos, Wave::Sin)
}

/// The reduced denominator of a literal rational multiple of π.
fn pi_denominator(ctx: &Ctx<'_>, angle: Expr, pi: Expr) -> Result<Option<i64>, Error> {
    if angle == pi {
        return Ok(Some(1));
    }
    let Some(parts) = arguments_of(ctx, angle, B::Multiply.id())? else {
        return Ok(None);
    };
    let [a, b] = parts else { return Ok(None) };
    let number = if *a == pi {
        *b
    } else if *b == pi {
        *a
    } else {
        return Ok(None);
    };
    Ok(match ctx.view(number)? {
        NodeView::Integer(_) => Some(1),
        NodeView::Rational(q) => q.denominator().to_i64(),
        _ => None,
    })
}

fn pi(ctx: &Ctx<'_>) -> Result<Option<Expr>, Error> {
    ctx.registry()
        .function("pi")
        .map(|id| ctx.construct(id, &[]))
        .transpose()
}

/// The three-sine addition identity divided by the original cosines:
/// `tan(a)+tan(b)-tan(c)*tan(a)*tan(b) = -tan(c)` for `c=-(a+b)`.
/// Only take this form for exact rational turns with all three cosines
/// nonzero: on symbolic angles it would fill the original tangent poles.
pub(super) fn tangent_sum(ctx: &Ctx<'_>, list: &[Expr]) -> Result<Option<Expr>, Error> {
    if !(3..=8).contains(&list.len()) {
        return Ok(None);
    }
    let mut tangents = list.iter().enumerate().filter_map(|(i, &term)| {
        argument_of(ctx, term, B::Tan.id())
            .transpose()
            .map(|result| result.map(|angle| (i, term, angle)))
    });
    let Some((i, ta, a)) = tangents.next().transpose()? else {
        return Ok(None);
    };
    let Some((j, tb, b)) = tangents.next().transpose()? else {
        return Ok(None);
    };
    if tangents.next().transpose()?.is_some() {
        return Ok(None);
    }
    let Some(pi) = pi(ctx)? else { return Ok(None) };
    let c = scale(ctx, ctx.add(a, b)?, -1)?;
    for angle in [a, b, c] {
        if pi_denominator(ctx, angle, pi)?.is_none_or(|n| n == 2) {
            return Ok(None);
        }
    }
    let replacement = scale(ctx, Wave::Tan.call(ctx, c)?, -1)?;
    let cubic = product(ctx, &[replacement, ta, tb])?;
    let Some(k) = list.iter().position(|&term| term == cubic) else {
        return Ok(None);
    };
    let mut out: Vec<_> = list
        .iter()
        .enumerate()
        .filter_map(|(index, &term)| (index != i && index != j && index != k).then_some(term))
        .collect();
    out.push(replacement);
    Ok(Some(sum(ctx, &out)?))
}

fn morrie(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    let parts = factor_slice(ctx, &e)?;
    if !(2..=16).contains(&parts.len()) {
        return Ok(e);
    }
    let angles = parts
        .iter()
        .map(|&part| argument_of(ctx, part, B::Cos.id()))
        .collect::<Result<Vec<_>, _>>()?;
    let mut best = None;
    let mut best_width = 1;
    for (i, &angle) in angles.iter().enumerate() {
        let Some(angle) = angle else { continue };
        let mut chosen = 1u16 << i;
        let mut next = scale(ctx, angle, 2)?;
        while let Some(j) = angles
            .iter()
            .enumerate()
            .position(|(j, &other)| chosen & (1 << j) == 0 && other == Some(next))
        {
            chosen |= 1 << j;
            next = scale(ctx, next, 2)?;
        }
        let width = chosen.count_ones();
        if width <= best_width {
            continue;
        }
        let denominator = Wave::Sin.call(ctx, angle)?;
        let sine_factor = parts
            .iter()
            .enumerate()
            .position(|(j, &part)| chosen & (1 << j) == 0 && part == denominator);
        let factor = integer(ctx, 1i64 << width)?;
        let value = if let Some(j) = sine_factor {
            chosen |= 1 << j;
            divide(ctx, Wave::Sin.call(ctx, next)?, factor)?
        } else {
            let pi = pi(ctx)?;
            let turn = if let Some(pi) = pi {
                pi_denominator(ctx, angle, pi)?
            } else {
                None
            };
            // A nonzero rational number cannot be an integer multiple of
            // π, and pπ/q (in lowest terms) is a zero exactly when q=1.
            let literal = match ctx.view(angle)? {
                NodeView::Integer(z) => !z.is_zero(),
                NodeView::Rational(q) => !q.is_zero(),
                _ => false,
            };
            if !literal && !turn.is_some_and(|q| q > 1) && !nonzero(ctx, denominator)? {
                continue;
            }
            let numerator = Wave::Sin.call(ctx, next)?;
            let reflected = if let Some(pi) = pi.filter(|_| turn.is_some()) {
                Wave::Sin.call(ctx, minus(ctx, pi, next)?)? == denominator
            } else {
                false
            };
            if numerator == denominator || reflected {
                ctx.power(factor, integer(ctx, -1)?)?
            } else {
                divide(ctx, numerator, ctx.multiply(denominator, factor)?)?
            }
        };
        let mut terms: Vec<_> = parts
            .iter()
            .enumerate()
            .filter_map(|(j, &x)| (chosen & (1 << j) == 0).then_some(x))
            .collect();
        terms.push(value);
        best = Some(product(ctx, &terms)?);
        best_width = width;
    }
    Ok(best.unwrap_or(e))
}

fn expanded(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    let count = |name| ctx.operation(name);
    let Some(expand) = count("expand") else {
        return Ok(e);
    };
    match ctx.call(expand, &[Value::Expr(e)])? {
        Value::Expr(result) => ctx.force(result),
        _ => Ok(e),
    }
}

pub(super) fn propose(
    tools: &mut Tools<'_, '_>,
    e: Expr,
    candidates: &mut Vec<Rewrite>,
) -> Result<(), Error> {
    let ctx = tools.ctx;
    // Bounded chains may use TR0's normalization, but never pass a large
    // transient tree to expansion or algebraic factor/cancel.
    if super::super::measure::size(ctx, e)? > 48 {
        return Ok(());
    }
    if let Some(parts) = arguments_of(ctx, e, B::Multiply.id())?
        && parts.len() <= 16
        && let Some(morrie) = {
            let value = morrie(ctx, e)?;
            (value != e && tools.size(value)? < tools.size(e)?).then_some(value)
        }
    {
        candidates.push(Rewrite::new(morrie, &[]));
        return Ok(());
    }
    let parts = terms(ctx, e)?;
    let products = parts
        .iter()
        .map(|&term| multiply_to_sum(ctx, term))
        .collect::<Result<Vec<_>, _>>()?;
    let mut alternatives = Vec::new();
    if products != parts {
        alternatives.push(sum(ctx, &products)?);
    }
    let angular = map_waves(ctx, e, &mut 64, expand_angle)?;
    if angular != e {
        alternatives.push(angular);
    }
    let quotients = map_waves(ctx, e, &mut 64, tangent_ratio)?;
    if quotients != e {
        alternatives.push(quotients);
    }
    if parts.len() > 1 {
        for switch in [switch_sine_square, switch_cosine_square] {
            let reduced = map_waves(ctx, e, &mut 64, switch)?;
            if reduced != e {
                alternatives.push(reduced);
            }
        }
    }
    let contracted = sum_to_product(ctx, e)?;
    if contracted != e {
        alternatives.push(contracted);
    }
    for alternative in alternatives {
        ctx.check()?;
        candidates.push(Rewrite::new(alternative, &[]));
        if super::super::measure::size(ctx, alternative)? > 64 {
            continue;
        }
        let normal = expanded(ctx, alternative)?;
        if let Some(matched) = trig::squares(tools, normal, false)? {
            candidates.push(Rewrite::new(matched.output, &[]));
        }
        if let Some(algebraic) = super::rational::rational(tools, normal, true)? {
            candidates.push(algebraic);
        }
        if normal != alternative {
            candidates.push(Rewrite::new(normal, &[]));
        }
    }
    Ok(())
}
