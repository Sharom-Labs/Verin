//! An exponential of a rational phase can be identically one even when the
//! phase is not written as an integer multiple of 2πi. Divide exactly in
//! the rational polynomial reading, and retain every original inversion.

use verin_kernel::{
    BuiltinFunction as B, Ctx, Error, ErrorKind, Expr, Integer, NodeView, StandardDomain,
};

use super::reading::{self, Atoms};

fn is_pi(ctx: &Ctx<'_>, expr: Expr) -> Result<bool, Error> {
    Ok(
        matches!(ctx.view(expr)?, NodeView::Call { function, arguments: [] }
        if super::super::has_name(ctx, function, "pi")),
    )
}

fn scan(
    ctx: &Ctx<'_>,
    phase: Expr,
    poles: &mut Vec<Expr>,
    remaining: &mut u8,
) -> Result<bool, Error> {
    let Some(left) = remaining.checked_sub(1) else {
        return Ok(false);
    };
    *remaining = left;
    match ctx.view(phase)? {
        NodeView::Integer(_) | NodeView::Rational(_) => Ok(true),
        NodeView::Symbol(_) => Ok(ctx
            .facts(phase)?
            .domain
            .standard
            .contains(StandardDomain::NATURALS | StandardDomain::INTEGERS)),
        NodeView::Call {
            function,
            arguments,
        } if function == B::Power.id() => {
            if reading::is_imaginary_unit(ctx, arguments)? {
                return Ok(true);
            }
            let [base, _] = arguments else {
                return Ok(false);
            };
            let Some(n) = reading::integer_exponent(ctx, arguments)?
                .filter(|n| *n != 0 && n.unsigned_abs() <= 4)
            else {
                return Ok(false);
            };
            if n < 0 && !poles.contains(base) {
                poles.push(*base);
            }
            scan(ctx, *base, poles, remaining)
        }
        NodeView::Call {
            function,
            arguments,
        } if function == B::Add.id() || function == B::Multiply.id() => {
            for &arg in arguments {
                if !scan(ctx, arg, poles, remaining)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        _ => is_pi(ctx, phase),
    }
}

fn periodic(ctx: &Ctx<'_>, phase: Expr) -> Result<Option<Expr>, Error> {
    let mut poles = Vec::new();
    if !scan(ctx, phase, &mut poles, &mut 40)? || poles.is_empty() {
        return Ok(None);
    }
    let atoms = Atoms::of(ctx, &[phase])?;
    if atoms.list.len() > 6 {
        return Ok(None);
    }
    let mut pi = None;
    for (i, &atom) in atoms.list.iter().enumerate() {
        if is_pi(ctx, atom)? {
            pi = Some(i);
            break;
        }
    }
    let Some(pi) = pi else { return Ok(None) };
    let Some(fraction) = atoms.read(ctx, phase)? else {
        return Ok(None);
    };
    if fraction.numerator.terms().count() + fraction.denominator.terms().count() > 32 {
        return Ok(None);
    }
    let Some((quotient, remainder)) = fraction.denominator.divide(&fraction.numerator, ctx)? else {
        return Ok(None);
    };
    if !remainder.is_zero()
        || !quotient.terms().all(|(exponents, coefficient)| {
            exponents[pi] == 1
                && coefficient.real.is_zero()
                && coefficient.imaginary.is_integer()
                && coefficient
                    .imaginary
                    .numerator()
                    .to_i64()
                    .is_some_and(|n| n % 2 == 0)
        })
    {
        return Ok(None);
    }
    let zero = ctx.integer(Integer::ZERO)?;
    let guards = poles
        .into_iter()
        .map(|base| ctx.construct_builtin(B::NotEqual, &[base, zero]))
        .collect::<Result<Vec<_>, _>>()?;
    ctx.guarded(ctx.integer(Integer::ONE)?, &guards).map(Some)
}

fn lower(ctx: &Ctx<'_>, input: Expr, remaining: &mut u8) -> Result<Expr, Error> {
    let Some(left) = remaining.checked_sub(1) else {
        return Ok(input);
    };
    *remaining = left;
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(input)?
    else {
        return Ok(input);
    };
    if function == B::Exp.id()
        && let [phase] = arguments
    {
        return Ok(periodic(ctx, *phase)?.unwrap_or(input));
    }
    let arguments = if function == B::Add.id() || function == B::Multiply.id() {
        arguments
    } else if function == B::Power.id() {
        // Construction below needs strict scalar operations. Do not alter
        // symbolic powers or introduce a branch choice in their exponents.
        if !reading::integer_exponent(ctx, arguments)?.is_some_and(|n| n != 0) {
            return Ok(input);
        }
        arguments
    } else {
        return Ok(input);
    };
    let updated = arguments
        .iter()
        .map(|&part| lower(ctx, part, remaining))
        .collect::<Result<Vec<_>, _>>()?;
    if updated == arguments {
        Ok(input)
    } else {
        ctx.construct(function, &updated)
    }
}

fn candidate(ctx: &Ctx<'_>, input: Expr) -> Result<Option<Expr>, Error> {
    match lower(ctx, input, &mut 48) {
        Ok(output) if output != input => Ok(Some(output)),
        Ok(_) => Ok(None),
        Err(e) if matches!(e.kind, ErrorKind::Undefined { .. }) => Ok(None),
        Err(e) => Err(e),
    }
}

pub(in crate::checkers) fn constant_identity(
    ctx: &Ctx<'_>,
    input: Expr,
    output: Expr,
) -> Result<bool, Error> {
    let value = match ctx.view(output)? {
        NodeView::Guarded { value, .. } => value,
        _ => output,
    };
    if !matches!(ctx.view(value)?, NodeView::Integer(n) if matches!(n.to_i64(), Some(0 | 1))) {
        return Ok(false);
    }
    let Some(reduced) = candidate(ctx, input)? else {
        return Ok(false);
    };
    Ok(reduced == output
        || super::exact_identity(ctx, reduced, output)?
        || same_constant_domain(ctx, reduced, output)?)
}

/// A constant on both sides can still have a nonzero condition with two
/// spellings of the same exponential. Match all other guards exactly.
fn same_constant_domain(ctx: &Ctx<'_>, left: Expr, right: Expr) -> Result<bool, Error> {
    let (l, lg) = super::split(ctx, left)?;
    let (r, rg) = super::split(ctx, right)?;
    if l != r || lg.len() != rg.len() || lg.len() > 8 {
        return Ok(false);
    }
    let mut left_only = lg.iter().copied().filter(|g| !rg.contains(g));
    let mut right_only = rg.iter().copied().filter(|g| !lg.contains(g));
    let (Some(l), Some(r), None, None) = (
        left_only.next(),
        right_only.next(),
        left_only.next(),
        right_only.next(),
    ) else {
        return Ok(false);
    };
    let (Some((a, b)), Some((c, d))) = (super::not_equal(ctx, l)?, super::not_equal(ctx, r)?)
    else {
        return Ok(false);
    };
    for e in [a, b, c, d] {
        if !ctx.facts(e)?.is_finite_scalar() {
            return Ok(false);
        }
    }
    let minus_one = ctx.integer(Integer::from_i64(-1))?;
    let negate = |e| ctx.multiply(minus_one, e);
    // Compare the partial differences up to sign, not just their
    // numerators: asking either relation must require the same domain.
    let mut waves = Vec::new();
    let mut remaining = 32;
    let mut canonical = |e| shared_exponentials(ctx, e, &mut waves, &mut remaining);
    let attempt = (|| -> Result<bool, Error> {
        let (Some(a), Some(b), Some(c), Some(d)) =
            (canonical(a)?, canonical(b)?, canonical(c)?, canonical(d)?)
        else {
            return Ok(false);
        };
        let left = ctx.add(a, negate(b)?)?;
        let right = ctx.add(c, negate(d)?)?;
        Ok(left == right
            || left == negate(right)?
            || super::exact_identity(ctx, left, right)?
            || super::exact_identity(ctx, left, negate(right)?)?)
    })();
    match attempt {
        Err(e) if matches!(e.kind, ErrorKind::Undefined { .. }) => Ok(false),
        other => other,
    }
}

/// Share exponential atoms only after independently proving that their
/// phases are the same partial rational function. Never cross a branch
/// or interpret a user-defined operation as strict arithmetic.
fn shared_exponentials(
    ctx: &Ctx<'_>,
    e: Expr,
    waves: &mut Vec<(Expr, Expr)>,
    remaining: &mut u8,
) -> Result<Option<Expr>, Error> {
    let Some(left) = remaining.checked_sub(1) else {
        return Ok(None);
    };
    *remaining = left;
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(e)?
    else {
        return Ok(Some(e));
    };
    if function == B::Exp.id()
        && let [phase] = arguments
    {
        for &(atom, prior) in waves.iter() {
            if e == atom || super::exact_identity(ctx, *phase, prior)? {
                return Ok(Some(atom));
            }
        }
        if waves.len() == 4 {
            return Ok(None);
        }
        waves.push((e, *phase));
        return Ok(Some(e));
    }
    if function != B::Add.id() && function != B::Multiply.id() {
        return Ok(Some(e));
    }
    let mut rebuilt = Vec::new();
    for &part in arguments {
        let Some(part) = shared_exponentials(ctx, part, waves, remaining)? else {
            return Ok(None);
        };
        rebuilt.push(part);
    }
    if rebuilt == arguments {
        Ok(Some(e))
    } else {
        ctx.construct(function, &rebuilt).map(Some)
    }
}
