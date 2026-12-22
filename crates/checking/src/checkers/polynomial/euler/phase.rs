//! Exact sine and cosine translations by integral multiples of π/6.

use verin_arithmetic::{Integer, Rational};
use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, NodeView};

use super::{Coordinates, Gaussian, Input, Linear, Term, Wave};

pub(super) fn is_pi(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(
        matches!(ctx.view(e)?, NodeView::Call { function, arguments: [] }
        if super::super::super::has_name(ctx, function, "pi")),
    )
}

fn sixth_turns(ctx: &Ctx<'_>, e: Expr) -> Result<Option<i64>, Error> {
    if is_pi(ctx, e)? {
        return Ok(Some(6));
    }
    let NodeView::Call {
        function,
        arguments: [a, b],
    } = ctx.view(e)?
    else {
        return Ok(None);
    };
    if function != B::Multiply.id() {
        return Ok(None);
    }
    let coefficient = if is_pi(ctx, *a)? {
        *b
    } else if is_pi(ctx, *b)? {
        *a
    } else {
        return Ok(None);
    };
    Ok(match ctx.view(coefficient)? {
        NodeView::Integer(n) => n.to_i64().map(|n| n.rem_euclid(2) * 6),
        NodeView::Rational(q) => q
            .numerator()
            .to_i64()
            .zip(q.denominator().to_i64())
            .filter(|&(_, d)| (1..=6).contains(&d) && 6 % d == 0)
            .map(|(n, d)| n.rem_euclid(2 * d) * (6 / d)),
        _ => None,
    })
}

pub(super) fn translate(
    coords: &mut Coordinates,
    ctx: &Ctx<'_>,
    wave: &Wave,
    angle: Expr,
    depth: usize,
) -> Result<Option<Term>, Error> {
    if !matches!(wave, Wave::Sin | Wave::Cos) {
        return Ok(None);
    }
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(angle)?
    else {
        return Ok(None);
    };
    if function != B::Add.id() || !(2..=8).contains(&arguments.len()) {
        return Ok(None);
    }
    let mut shift = None;
    for (i, &arg) in arguments.iter().enumerate() {
        if let Some(turns) = sixth_turns(ctx, arg)? {
            shift = Some((i, turns));
            break;
        }
    }
    let Some((index, turns)) = shift else {
        return Ok(None);
    };
    let mut base = None;
    for (i, &arg) in arguments.iter().enumerate() {
        if i != index {
            let Some(part) = coords.linear(ctx, arg, depth + 1, true)? else {
                return Ok(None);
            };
            base = Some(match base {
                Some(previous) => Linear::Sum(Box::new(previous), Box::new(part)),
                None => part,
            });
        }
    }
    let Some(base) = base else {
        return Ok(None);
    };
    if !coords.propose(&base, 1) {
        return Ok(None);
    }
    let (Some(sin), Some(cos)) = (sine(coords, ctx, turns)?, sine(coords, ctx, turns + 3)?) else {
        return Ok(None);
    };
    let mul = |coefficient, wave, angle| {
        Box::new(Term::Multiply(
            Box::new(coefficient),
            Box::new(Term::Wave(wave, angle)),
        ))
    };
    coords.waves = true;
    Ok(Some(if matches!(wave, Wave::Sin) {
        Term::Add(mul(cos, Wave::Sin, base.clone()), mul(sin, Wave::Cos, base))
    } else {
        let negative = Term::Multiply(
            Box::new(Term::Constant(Gaussian::from_i64(-1))),
            Box::new(sin),
        );
        Term::Add(
            mul(cos, Wave::Cos, base.clone()),
            mul(negative, Wave::Sin, base),
        )
    }))
}

fn sine(coords: &mut Coordinates, ctx: &Ctx<'_>, turns: i64) -> Result<Option<Term>, Error> {
    let index = turns.rem_euclid(12);
    let sign = if index < 6 { 1 } else { -1 };
    let coefficient = |n, d| -> Result<Term, Error> {
        Ok(Term::Constant(Gaussian::real(Rational::from_i128_ratio(
            n, d,
        )?)))
    };
    Ok(Some(match index % 6 {
        0 => coefficient(0, 1)?,
        1 | 5 => coefficient(sign, 2)?,
        3 => coefficient(sign, 1)?,
        _ => {
            let root = ctx.power(
                ctx.integer(Integer::from_i64(3))?,
                ctx.rational(Rational::from_i128_ratio(1, 2)?)?,
            )?;
            let Some(root) = coords.lower(ctx, Input::Expr(root), 0)? else {
                return Ok(None);
            };
            Term::Multiply(Box::new(coefficient(sign, 2)?), Box::new(root))
        }
    }))
}
