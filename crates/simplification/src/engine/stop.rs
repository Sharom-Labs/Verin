//! Cheap, conservative extraction lower bounds for the default measure.

use std::borrow::Cow;

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, IdSet, NodeView};

/// A lower bound is only used in a closed scalar fragment with unrestricted
/// variables. It stops extraction when the incumbent already attains the
/// bound; it supplies no evidence for any rewrite.
pub(super) fn at_extraction_floor(
    ctx: &Ctx<'_>,
    input: Expr,
    best: Expr,
    cost: u64,
) -> Result<bool, Error> {
    let value = match ctx.view(best)? {
        NodeView::Guarded { value, conditions } if cost == 1 && simple_holes(ctx, conditions)? => {
            value
        }
        _ => best,
    };
    let optimal = match cost {
        1 => needs_an_operation(ctx, value)?,
        // Keep round diagnostics on unchanged inputs. When the passes
        // found the square, there is no need to search backwards out of it.
        2 => wave_needs_two(ctx, value)? || (input != best && square_needs_two(ctx, value)?),
        3 => mixed_wave_needs_three(ctx, value)?,
        _ => false,
    };
    if !optimal {
        return Ok(false);
    }
    let mut seen = IdSet::default();
    Ok(free_scalar_tree(ctx, best, &mut seen)? && free_scalar_tree(ctx, input, &mut seen)?)
}

/// A zero-operation scalar form in this fragment is a constant or a single
/// variable (possibly restricted by guards). None of the forms below is
/// a constant or a projection on an open subset of its scalar domain;
/// removing finitely many coordinate hyperplanes does not change that.
fn needs_an_operation(ctx: &Ctx<'_>, best: Expr) -> Result<bool, Error> {
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(best)?
    else {
        return Ok(false);
    };
    let is = |f: B| f.id() == function;
    let var = |e| -> Result<bool, Error> { Ok(matches!(ctx.view(e)?, NodeView::Symbol(_))) };
    let nontrivial = |constant, reject_one: bool| -> Result<bool, Error> {
        Ok(match ctx.view(constant)? {
            NodeView::Integer(n) => !n.is_zero() && (!reject_one || n.to_i64() != Some(1)),
            NodeView::Rational(q) => {
                !q.numerator().is_zero() && (!reject_one || q.numerator() != q.denominator())
            }
            _ => false,
        })
    };
    Ok(match *arguments {
        [x, y] if is(B::Add) || is(B::Multiply) => {
            if var(x)? && var(y)? {
                x != y
            } else {
                (var(x)? && nontrivial(y, is(B::Multiply))?)
                    || (var(y)? && nontrivial(x, is(B::Multiply))?)
            }
        }
        [x, y] if is(B::Power) => {
            var(x)?
                && matches!(ctx.view(y)?, NodeView::Integer(n) if n.to_i64().is_some_and(|n| n >= 2))
        }
        [x] if is(B::Sin) || is(B::Cos) || is(B::Exp) => var(x)?,
        _ => false,
    })
}

/// With two free variables, a one-operation form that depends on both
/// must be a sum, product or power of the two symbols. Along a line with
/// the second variable fixed at 1, these are affine or constant, not a
/// nonconstant circular wave. With one free variable,
/// a one-operation field form has at most one zero unless identically
/// zero, whereas a nonconstant circular wave has infinitely many zeros.
/// The elementary unary heads admitted by the moves either have at most
/// one zero, have poles, or are unit-frequency waves. Their zero sets
/// cannot match the shorter zero spacing of a wave of frequency |n| > 1.
fn wave_needs_two(ctx: &Ctx<'_>, best: Expr) -> Result<bool, Error> {
    let NodeView::Call {
        function,
        arguments: [angle],
    } = ctx.view(best)?
    else {
        return Ok(false);
    };
    if function != B::Sin.id() && function != B::Cos.id() {
        return Ok(false);
    }
    let NodeView::Call {
        function,
        arguments: [a, b],
    } = ctx.view(*angle)?
    else {
        return Ok(false);
    };
    let (a, b) = (ctx.view(*a)?, ctx.view(*b)?);
    Ok(if function == B::Add.id() {
        matches!((a, b), (NodeView::Symbol(x), NodeView::Symbol(y)) if x != y)
    } else if function == B::Multiply.id() {
        matches!((a, b), (NodeView::Integer(n), NodeView::Symbol(_)) | (NodeView::Symbol(_), NodeView::Integer(n))
            if n.to_i64().is_some_and(|n| n.unsigned_abs() >= 2))
    } else {
        false
    })
}

/// A wave of `x+c*y` for distinct free variables and c != 0, 1 needs
/// at least three operations in this fragment. A two-operation form with
/// an outer unary head could only enclose `x+y`, `x*y`, `x^y` or `y^x`.
/// Each inner form is constant on a line where this wave varies (fix
/// `x+y`, set `y=0`, or set the base of the power to 1).
///
/// With a binary outer head there are at most three leaf occurrences,
/// so one variable occurs once. If it occurs as a bare argument, holding
/// the other fixed leaves a linear form or power of two atoms. If it is
/// in a unary subcall, the other variable is a bare argument instead.
/// Otherwise, fixing the twice-occurring variable leaves two nested
/// arithmetic operations with constants. Along the positive real axis
/// these are either nonvanishing away from finitely many points or have
/// a derivative with no zeros (an affine form, power or exponential
/// plus a constant). None is a nonconstant circular wave. A three-term
/// sum or product of leaves is likewise not a wave.
fn mixed_wave_needs_three(ctx: &Ctx<'_>, best: Expr) -> Result<bool, Error> {
    let NodeView::Call {
        function,
        arguments: [angle],
    } = ctx.view(best)?
    else {
        return Ok(false);
    };
    if function != B::Sin.id() && function != B::Cos.id() {
        return Ok(false);
    }
    let NodeView::Call {
        function,
        arguments: [a, b],
    } = ctx.view(*angle)?
    else {
        return Ok(false);
    };
    if function != B::Add.id() {
        return Ok(false);
    }
    let (a, b) = match (ctx.view(*a)?, ctx.view(*b)?) {
        (NodeView::Symbol(x), expr) | (expr, NodeView::Symbol(x)) => (x, expr),
        _ => return Ok(false),
    };
    let NodeView::Call {
        function,
        arguments: [c, y],
    } = b
    else {
        return Ok(false);
    };
    if function != B::Multiply.id() {
        return Ok(false);
    }
    let (c, y) = match (ctx.view(*c)?, ctx.view(*y)?) {
        (expr, NodeView::Symbol(y)) | (NodeView::Symbol(y), expr) => (expr, y),
        _ => return Ok(false),
    };
    Ok(a != y
        && match c {
            NodeView::Integer(n) => !n.is_zero() && n.to_i64() != Some(1),
            NodeView::Rational(q) => !q.numerator().is_zero() && q.numerator() != q.denominator(),
            _ => false,
        })
}

/// The affine square has a double zero away from the origin; a circular
/// square has infinitely many double zeros. A one-operation linear form
/// has only a simple zero; powers of atoms may have a multiple zero only
/// at the origin. The elementary unary heads have no multiple zeros away
/// from the origin, so they cannot express either square in one operation.
fn square_needs_two(ctx: &Ctx<'_>, best: Expr) -> Result<bool, Error> {
    let NodeView::Call {
        function,
        arguments: [base, exponent],
    } = ctx.view(best)?
    else {
        return Ok(false);
    };
    if function != B::Power.id()
        || !matches!(ctx.view(*exponent)?, NodeView::Integer(n) if n.to_i64() == Some(2))
    {
        return Ok(false);
    }
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(*base)?
    else {
        return Ok(false);
    };
    Ok(match *arguments {
        [x] if function == B::Sin.id() || function == B::Cos.id() => {
            matches!(ctx.view(x)?, NodeView::Symbol(_))
        }
        [a, b] if function == B::Add.id() => {
            let (a, b) = (ctx.view(a)?, ctx.view(b)?);
            (matches!(a, NodeView::Symbol(_)) && nonzero_literal(b))
                || (matches!(b, NodeView::Symbol(_)) && nonzero_literal(a))
        }
        _ => false,
    })
}

fn nonzero_literal(value: NodeView<'_>) -> bool {
    match value {
        NodeView::Integer(n) => !n.is_zero(),
        NodeView::Rational(q) => !q.numerator().is_zero(),
        _ => false,
    }
}

/// These guards only remove hyperplanes; they cannot make one free variable
/// a function of another. Do not take a shortcut for other guards.
fn simple_holes(ctx: &Ctx<'_>, conditions: &[Expr]) -> Result<bool, Error> {
    for &condition in conditions {
        let NodeView::Call {
            function,
            arguments: [left, right],
        } = ctx.view(condition)?
        else {
            return Ok(false);
        };
        if function != B::NotEqual.id() {
            return Ok(false);
        }
        let (a, b) = (ctx.view(*left)?, ctx.view(*right)?);
        if !matches!(
            (a, b),
            (
                NodeView::Symbol(_),
                NodeView::Integer(_) | NodeView::Rational(_)
            ) | (
                NodeView::Integer(_) | NodeView::Rational(_),
                NodeView::Symbol(_)
            )
        ) {
            return Ok(false);
        }
    }
    Ok(true)
}

fn free_scalar_tree(ctx: &Ctx<'_>, e: Expr, seen: &mut IdSet<Expr>) -> Result<bool, Error> {
    if !seen.insert(e) {
        return Ok(true);
    }
    ctx.check()?;
    if matches!(ctx.facts(e)?, Cow::Owned(_)) {
        return Ok(false);
    }
    Ok(match ctx.view(e)? {
        NodeView::Integer(_) | NodeView::Rational(_) => true,
        NodeView::Symbol(id) => ctx.symbol_definition(id)?.domain.is_none(),
        NodeView::Call {
            function,
            arguments,
        } if [B::Add, B::Multiply, B::Power, B::Sin, B::Cos, B::Exp]
            .iter()
            .any(|f| f.id() == function) =>
        {
            for &arg in arguments {
                if !free_scalar_tree(ctx, arg, seen)? {
                    return Ok(false);
                }
            }
            true
        }
        NodeView::Guarded { value, conditions } if simple_holes(ctx, conditions)? => {
            if !free_scalar_tree(ctx, value, seen)? {
                return Ok(false);
            }
            for &condition in conditions {
                let NodeView::Call { arguments, .. } = ctx.view(condition)? else {
                    return Ok(false);
                };
                for &arg in arguments {
                    if !free_scalar_tree(ctx, arg, seen)? {
                        return Ok(false);
                    }
                }
            }
            true
        }
        // In particular do not infer independence from user-defined sets,
        // more general guards, a binder, or an opaque scalar-valued function.
        _ => false,
    })
}
