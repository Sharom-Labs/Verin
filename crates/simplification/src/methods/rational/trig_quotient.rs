//! Arithmetic normalization with a circular coordinate eliminated. A sine
//! and its cosine are otherwise independent to the rational reader.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, IdMap, NodeView};

use super::operation;
use crate::methods::Tools;
use crate::rewrite::{Rewrite, factors, integer, power_parts, product, small_integer};

pub(super) fn normalize(
    tools: &mut Tools<'_, '_>,
    input: Expr,
    division: bool,
) -> Result<Option<Rewrite>, Error> {
    let ctx = tools.ctx;
    let mut waves = Vec::new();
    let mut left = 512;
    let coupled = if let Some(terms) = crate::rewrite::arguments_of(ctx, input, B::Add.id())? {
        // If no wave occurs in a fraction, combining denominators only to
        // rewrite a separate trigonometric summand duplicates local work.
        let mut coupled = false;
        for &term in terms {
            if scan(ctx, term, false, &mut waves, &mut left)? && division && !coupled {
                coupled = super::divides(ctx, term, &mut 0)?;
            }
        }
        coupled
    } else {
        scan(ctx, input, false, &mut waves, &mut left)? && division
    };
    let tangent = waves.iter().any(|&(_, bits)| bits & TANGENT != 0);
    if !tangent && !coupled {
        return Ok(None);
    }
    let mut angles = Vec::new();
    for (angle, bits) in waves {
        let square_pair = SINE | COSINE | REPEATED;
        if (bits & square_pair == square_pair || bits & TANGENT != 0)
            && ctx.facts(angle)?.is_finite_scalar()
        {
            angles.push(angle);
            if angles.len() == 3 {
                break;
            }
        }
    }
    if angles.is_empty() {
        return Ok(None);
    }
    let mut prepared = input;
    if tangent {
        let mut substitutes = IdMap::default();
        for &angle in &angles {
            let tan = ctx.construct_builtin(B::Tan, &[angle])?;
            let sin = ctx.construct_builtin(B::Sin, &[angle])?;
            let cos = ctx.construct_builtin(B::Cos, &[angle])?;
            substitutes.insert(tan, ctx.multiply(sin, ctx.power(cos, integer(ctx, -1)?)?)?);
        }
        prepared = substitute(ctx, input, &substitutes, false, &mut IdMap::default())?;
    }
    // Identify equal radicands before forming the common denominator, so
    // differently written roots can use the same denominator factor.
    prepared = normalize_radicands(tools, prepared, &mut IdMap::default())?;
    let combined = operation(tools, "together", prepared)?;
    let (value, conditions) = match ctx.view(combined)? {
        NodeView::Guarded { value, conditions } => (value, conditions),
        _ => (combined, &[][..]),
    };
    let (mut top, mut bottom) = (Vec::new(), Vec::new());
    for (i, factor) in factors(ctx, value)?.into_iter().enumerate() {
        super::super::checkpoint(ctx, i)?;
        let (_, exponent) = power_parts(ctx, factor)?;
        if exponent
            .is_some_and(|n| matches!(ctx.view(n), Ok(NodeView::Integer(n)) if n.is_negative()))
        {
            bottom.push(factor);
        } else {
            top.push(factor);
        }
    }
    let numerator = product(ctx, &top)?;
    if expansion_bound(ctx, numerator, &mut 2048)? > WIDTH {
        return Ok(None);
    }
    let expanded = operation(tools, "expand", numerator)?;
    let mut substitutes = IdMap::default();
    for angle in angles {
        let sine = ctx.construct_builtin(B::Sin, &[angle])?;
        let cosine = ctx.construct_builtin(B::Cos, &[angle])?;
        let square = ctx.power(cosine, integer(ctx, 2)?)?;
        let complement = ctx.add(integer(ctx, 1)?, ctx.multiply(integer(ctx, -1)?, square)?)?;
        substitutes.insert(sine, complement);
    }
    let rewritten = substitute(ctx, expanded, &substitutes, true, &mut IdMap::default())?;
    let mut changed = rewritten != expanded;
    for factor in &mut bottom {
        let next = substitute(ctx, *factor, &substitutes, true, &mut IdMap::default())?;
        changed |= next != *factor;
        *factor = next;
    }
    if !changed && !tangent {
        return Ok(None);
    }
    if expansion_bound(ctx, rewritten, &mut 4096)? > WIDTH {
        return Ok(None);
    }
    for &factor in &bottom {
        if expansion_bound(ctx, factor, &mut 2048)? > WIDTH {
            return Ok(None);
        }
    }
    let numerator = operation(tools, "expand", rewritten)?;
    // Cancelling very wide sparse polynomials can cost more than the
    // distribution itself. Only send a compact normal form to the GCD.
    if crate::rewrite::arguments_of(ctx, numerator, B::Add.id())?
        .is_some_and(|terms| terms.len() > 256)
    {
        return Ok(None);
    }
    bottom.push(numerator);
    let quotient = ctx.guarded(product(ctx, &bottom)?, conditions)?;
    let mut theorems = vec!["Verin.Rules.simplifySinSquare"];
    if tangent {
        theorems.push("Verin.Rules.simplifyTan");
    }
    Ok(Some(Rewrite::new(
        operation(tools, "cancel", quotient)?,
        &theorems,
    )))
}

fn normalize_radicands(
    tools: &Tools<'_, '_>,
    e: Expr,
    memo: &mut IdMap<Expr, Expr>,
) -> Result<Expr, Error> {
    if let Some(&out) = memo.get(&e) {
        return Ok(out);
    }
    let ctx = tools.ctx;
    super::super::checkpoint(ctx, memo.len())?;
    let out = match ctx.view(e)? {
        NodeView::Guarded { value, conditions } => {
            ctx.guarded(normalize_radicands(tools, value, memo)?, conditions)?
        }
        NodeView::Call {
            function,
            arguments,
        } if function == B::Add.id() || function == B::Multiply.id() => {
            let children = arguments
                .iter()
                .map(|&child| normalize_radicands(tools, child, memo))
                .collect::<Result<Vec<_>, _>>()?;
            ctx.construct(function, &children)?
        }
        NodeView::Call {
            function,
            arguments: [base, exponent],
        } if function == B::Power.id() => {
            let mut b = normalize_radicands(tools, *base, memo)?;
            if matches!(ctx.view(*exponent)?, NodeView::Rational(_))
                && expansion_bound(ctx, b, &mut 128)? <= 64
            {
                b = operation(tools, "expand", b)?;
            }
            ctx.power(b, *exponent)?
        }
        _ => e,
    };
    memo.insert(e, out);
    Ok(out)
}

const SINE: u8 = 1;
const COSINE: u8 = 2;
const TANGENT: u8 = 4;
const REPEATED: u8 = 8;

/// Find circular calls without entering opaque calls or symbolic exponents.
fn scan(
    ctx: &Ctx<'_>,
    e: Expr,
    repeated: bool,
    waves: &mut Vec<(Expr, u8)>,
    left: &mut usize,
) -> Result<bool, Error> {
    if *left == 0 {
        return Ok(false);
    }
    *left -= 1;
    super::super::checkpoint(ctx, *left)?;
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(e)?
    else {
        return Ok(false);
    };
    if let [arg] = arguments
        && ([B::Sin, B::Cos, B::Tan].iter().any(|b| function == b.id()))
        && matches!(ctx.view(*arg)?, NodeView::Symbol(_))
    {
        let bit = if function == B::Sin.id() {
            SINE
        } else if function == B::Cos.id() {
            COSINE
        } else {
            TANGENT
        };
        // A single sine and cosine to the first power cannot expose a square.
        if let Some((_, bits)) = waves.iter_mut().find(|(a, _)| a == arg) {
            let may_square = repeated || *bits & bit != 0;
            *bits |= bit | if may_square { REPEATED } else { 0 };
        } else {
            waves.push((*arg, bit | if repeated { REPEATED } else { 0 }));
        }
        return Ok(true);
    }
    if function == B::Power.id() {
        return scan(
            ctx,
            arguments[0],
            repeated || small_integer(ctx, arguments[1])?.is_some_and(|n| n.unsigned_abs() >= 2),
            waves,
            left,
        );
    }
    let mut found = false;
    if function == B::Add.id() || function == B::Multiply.id() {
        for &child in arguments {
            found |= scan(ctx, child, repeated, waves, left)?;
        }
    }
    Ok(found)
}

const WIDTH: usize = 16_384;

// A wide power or distributed product can dwarf its DAG size. This is an
// eligibility bound, not an alternate time limit on unbudgeted calls.
fn expansion_bound(ctx: &Ctx<'_>, e: Expr, left: &mut usize) -> Result<usize, Error> {
    if *left == 0 {
        return Ok(WIDTH + 1);
    }
    *left -= 1;
    super::super::checkpoint(ctx, *left)?;
    Ok(match ctx.view(e)? {
        NodeView::Guarded { value, .. } => expansion_bound(ctx, value, left)?,
        NodeView::Call {
            function,
            arguments,
        } if function == B::Add.id() || function == B::Multiply.id() => {
            let add = function == B::Add.id();
            let mut n = usize::from(!add);
            for &arg in arguments {
                let width = expansion_bound(ctx, arg, left)?;
                n = if add {
                    n.saturating_add(width)
                } else {
                    n.saturating_mul(width)
                };
                if n > WIDTH {
                    return Ok(WIDTH + 1);
                }
            }
            n
        }
        NodeView::Call {
            function,
            arguments: [base, exponent],
        } if function == B::Power.id() => {
            let width = expansion_bound(ctx, *base, left)?;
            let exponent = small_integer(ctx, *exponent)?;
            let inside = width.saturating_pow(exponent.unwrap_or(1).unsigned_abs().min(16) as u32);
            if inside > WIDTH {
                return Ok(WIDTH + 1);
            }
            if exponent.is_some_and(|n| n >= 0) {
                inside
            } else {
                1
            }
        }
        _ => 1,
    })
}

fn substitute(
    ctx: &Ctx<'_>,
    e: Expr,
    replacements: &IdMap<Expr, Expr>,
    square: bool,
    memo: &mut IdMap<Expr, Expr>,
) -> Result<Expr, Error> {
    if let Some(&known) = memo.get(&e) {
        return Ok(known);
    }
    super::super::checkpoint(ctx, memo.len())?;
    if !square && let Some(&result) = replacements.get(&e) {
        return Ok(result);
    }
    let (base, exponent) = power_parts(ctx, e)?;
    let out = if square
        && let Some(&complement) = replacements.get(&base)
        && let Some(exponent) = exponent
        && let Some(n) = small_integer(ctx, exponent)?
        && n != 0
        && n % 2 == 0
    {
        ctx.power(complement, integer(ctx, n / 2)?)?
    } else {
        match ctx.view(e)? {
            NodeView::Guarded { value, conditions } => ctx.guarded(
                substitute(ctx, value, replacements, square, memo)?,
                conditions,
            )?,
            NodeView::Call {
                function,
                arguments,
            } if function == B::Add.id() || function == B::Multiply.id() => {
                let children = arguments
                    .iter()
                    .map(|&a| substitute(ctx, a, replacements, square, memo))
                    .collect::<Result<Vec<_>, _>>()?;
                ctx.construct(function, &children)?
            }
            NodeView::Call {
                function,
                arguments: [base, exponent],
            } if function == B::Power.id() => ctx.power(
                substitute(ctx, *base, replacements, square, memo)?,
                *exponent,
            )?,
            _ => e,
        }
    };
    memo.insert(e, out);
    Ok(out)
}
