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

/// These one-operation forms cannot be projections or constants on their
/// declared domains. `abs(x)` is not a projection when x ranges over both
/// real half-lines. A power of two distinct independent variables depends
/// on both on the open positive-real slice. This test is deliberately
/// limited to the standard sets, and not made on a guarded value.
pub(super) fn at_declared_scalar_floor(ctx: &Ctx<'_>, best: Expr) -> Result<bool, Error> {
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(best)?
    else {
        return Ok(false);
    };
    let domain = |value| -> Result<Option<Option<&str>>, Error> {
        let NodeView::Symbol(id) = ctx.view(value)? else {
            return Ok(None);
        };
        let Some(domain) = ctx.symbol_definition(id)?.domain else {
            return Ok(Some(None));
        };
        let NodeView::Call {
            function,
            arguments: [],
        } = ctx.view(domain)?
        else {
            return Ok(None);
        };
        Ok(ctx
            .registry()
            .function_descriptor(function)
            .map(|descriptor| Some(descriptor.name.as_str())))
    };
    Ok(match arguments {
        [x] if function == B::Magnitude.id() => {
            domain(*x)? == Some(Some("Reals")) && free_of_assumption(ctx, *x)?
        }
        [x, y] if function == B::Power.id() && x != y => {
            let open = |e| -> Result<bool, Error> {
                Ok(matches!(
                    domain(e)?,
                    Some(None | Some("Complexes" | "Reals" | "PositiveReals"))
                ) && free_of_assumption(ctx, e)?)
            };
            open(*x)? && open(*y)?
        }
        _ => false,
    })
}

fn free_of_assumption(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(!matches!(ctx.facts(e)?, Cow::Owned(_)))
}

/// A sum/product whose leaves are distinct free symbols depends on each
/// of them: the two sides of every operation have disjoint variables.
/// Local moves on a plain polynomial stay in scalar arithmetic,
/// where an expression of cost k has at most k+1 leaves. Thus a read-once
/// result with k+1 independent symbols cannot shrink further.
pub(super) fn at_read_once_floor(
    ctx: &Ctx<'_>,
    input: Expr,
    best: Expr,
    cost: u64,
) -> Result<bool, Error> {
    if !(2..=8).contains(&cost) {
        return Ok(false);
    }
    let mut symbols = IdSet::default();
    if !read_once(ctx, best, &mut symbols)? || symbols.len() as u64 != cost + 1 {
        return Ok(false);
    }
    Ok(input == best || polynomial_tree(ctx, input, &mut IdSet::default())?)
}

fn free_symbol(ctx: &Ctx<'_>, e: Expr, id: verin_kernel::SymbolId) -> Result<bool, Error> {
    Ok(ctx.symbol_definition(id)?.domain.is_none() && !matches!(ctx.facts(e)?, Cow::Owned(_)))
}

fn read_once(ctx: &Ctx<'_>, e: Expr, symbols: &mut IdSet<Expr>) -> Result<bool, Error> {
    ctx.check()?;
    Ok(match ctx.view(e)? {
        NodeView::Symbol(id) => symbols.insert(e) && free_symbol(ctx, e, id)?,
        NodeView::Call {
            function,
            arguments,
        } if function == B::Add.id() || function == B::Multiply.id() => {
            for &arg in arguments {
                if !read_once(ctx, arg, symbols)? {
                    return Ok(false);
                }
            }
            true
        }
        _ => false,
    })
}

fn polynomial_tree(ctx: &Ctx<'_>, e: Expr, seen: &mut IdSet<Expr>) -> Result<bool, Error> {
    if !seen.insert(e) {
        return Ok(true);
    }
    ctx.check()?;
    Ok(match ctx.view(e)? {
        NodeView::Symbol(id) => free_symbol(ctx, e, id)?,
        NodeView::Integer(_) | NodeView::Rational(_) => true,
        NodeView::Call {
            function,
            arguments,
        } if function == B::Add.id() || function == B::Multiply.id() => {
            for &arg in arguments {
                if !polynomial_tree(ctx, arg, seen)? {
                    return Ok(false);
                }
            }
            true
        }
        NodeView::Call {
            function,
            arguments: [base, power],
        } if function == B::Power.id() => {
            matches!(ctx.view(*power)?, NodeView::Integer(n) if !n.is_negative())
                && polynomial_tree(ctx, *base, seen)?
        }
        _ => false,
    })
}

/// The local Fu-only search is closed on polynomial expressions in waves
/// of rational multiples of a single symbol. Its moves add and scale the
/// angles, and use only ring operations on the wave values. They never
/// introduce a wave inside another angle, or a division by a wave.
///
/// In this fragment, with fewer than three operations, a non-unit frequency
/// wave uses the entire budget (one product in its angle and the wave).
/// It has unit amplitude. Otherwise the sole wave has frequency ±1,
/// possibly combined with a constant or raised to an integer power.
/// Even powers do not change sign; odd powers retain their fundamental
/// Fourier coefficient. Thus no such form is a pure higher harmonic.
/// The proper scaled higher harmonic at cost three is minimal.
pub(super) fn at_fu_wave_floor(ctx: &Ctx<'_>, input: Expr, best: Expr) -> Result<bool, Error> {
    let NodeView::Call {
        function,
        arguments: [a, b],
    } = ctx.view(best)?
    else {
        return Ok(false);
    };
    if function != B::Multiply.id() {
        return Ok(false);
    }
    let proper_fraction = |e| {
        Ok::<_, Error>(matches!(ctx.view(e)?, NodeView::Rational(q)
            if !q.numerator().is_zero() && q.numerator().abs() < *q.denominator()))
    };
    let wave = if proper_fraction(*a)? {
        *b
    } else if proper_fraction(*b)? {
        *a
    } else {
        return Ok(false);
    };
    let Some(angle) = circular_angle(ctx, wave)? else {
        return Ok(false);
    };
    let NodeView::Call {
        function,
        arguments: [a, b],
    } = ctx.view(angle)?
    else {
        return Ok(false);
    };
    if function != B::Multiply.id() {
        return Ok(false);
    }
    let x = match (ctx.view(*a)?, ctx.view(*b)?) {
        (NodeView::Integer(n), NodeView::Symbol(_))
            if n.to_i64().is_some_and(|n| n.unsigned_abs() > 2) =>
        {
            *b
        }
        (NodeView::Symbol(_), NodeView::Integer(n))
            if n.to_i64().is_some_and(|n| n.unsigned_abs() > 2) =>
        {
            *a
        }
        _ => return Ok(false),
    };
    let mut seen = IdSet::default();
    if !fu_wave_polynomial(ctx, input, x, &mut seen)? {
        return Ok(false);
    }
    seen.clear();
    Ok(free_scalar_tree(ctx, input, &mut seen)? && free_scalar_tree(ctx, best, &mut seen)?)
}

fn circular_angle(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Expr>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments: [angle],
        } if function == B::Sin.id() || function == B::Cos.id() => Some(*angle),
        _ => None,
    })
}

fn fu_wave_polynomial(
    ctx: &Ctx<'_>,
    e: Expr,
    x: Expr,
    seen: &mut IdSet<Expr>,
) -> Result<bool, Error> {
    if !seen.insert(e) {
        return Ok(true);
    }
    ctx.check()?;
    let literal = |e| {
        Ok::<_, Error>(matches!(
            ctx.view(e)?,
            NodeView::Integer(_) | NodeView::Rational(_)
        ))
    };
    if let Some(angle) = circular_angle(ctx, e)? {
        if angle == x {
            return Ok(true);
        }
        return Ok(match ctx.view(angle)? {
            NodeView::Call {
                function,
                arguments: [a, b],
            } if function == B::Multiply.id() => {
                (*a == x && literal(*b)?) || (*b == x && literal(*a)?)
            }
            _ => false,
        });
    }
    Ok(match ctx.view(e)? {
        NodeView::Integer(_) | NodeView::Rational(_) => true,
        NodeView::Call {
            function,
            arguments,
        } if function == B::Add.id() || function == B::Multiply.id() => {
            for &arg in arguments {
                if !fu_wave_polynomial(ctx, arg, x, seen)? {
                    return Ok(false);
                }
            }
            true
        }
        NodeView::Call {
            function,
            arguments: [base, power],
        } if function == B::Power.id() => {
            matches!(ctx.view(*power)?, NodeView::Integer(n) if !n.is_negative())
                && fu_wave_polynomial(ctx, *base, x, seen)?
        }
        _ => false,
    })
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
        [x] if is(B::Sin) || is(B::Cos) || is(B::Exp) || is(B::Tan) || is(B::Log) => var(x)?,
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
        } if [
            B::Add,
            B::Multiply,
            B::Power,
            B::Sin,
            B::Cos,
            B::Exp,
            B::Log,
            B::Tan,
        ]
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
