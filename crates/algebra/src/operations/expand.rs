//! `expand`: distribute products and nonnegative integer powers of sums.
//!
//! Every part that is not polynomial (function calls, other powers) is a
//! generator; its arguments are expanded first, so `sin(x*(x + 1))`
//! becomes `sin(x² + x)`. Negative powers stay units with expanded bases:
//! `(x + 1)**-2` is `1/(x² + 2x + 1)`. Held parts are never entered.
//! Guards are kept; construction adds any it needs (`x*(1/x + 1)` is
//! `x + 1  (x ≠ 0)`). A value containing an infinity, or a part that may
//! be infinite (a symbol in `ExtendedReals`), is left as it is.

use verin_kernel::{BuiltinFunction, Ctx, Error, ErrorKind, Expr, IdMap, NodeView, Value};

use super::{one_expression, split_guards, with_guards};
use crate::convert::{Generators, Mode, expanded};

pub(crate) fn expand_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let input = ctx.force(one_expression("expand", arguments)?)?;
    // The existing canonical form is already the answer. Test it before
    // looking up a scoped ring owner or allocating a polynomial reader.
    if !ctx.recording() && already_expanded(ctx, input)? {
        return Ok(Value::Expr(input));
    }
    let (value, guards) = split_guards(ctx, input)?;
    // Coefficient vectors are already expanded. Do not issue a polynomial
    // identity certificate over the rationals for a different ring.
    if crate::scoped::owner(ctx, value)?.is_some() {
        return Ok(Value::Expr(input));
    }
    let result = if input == value && !ctx.recording() {
        expand_after_scan(ctx, value, &mut IdMap::default())?
    } else {
        expand(ctx, value, &mut IdMap::default())?
    };
    let output = with_guards(ctx, result, &guards)?;
    if ctx.recording() {
        crate::certificates::record(
            ctx,
            "expand",
            &[input],
            output,
            "expansion",
            vec![input, output],
        )?;
    }
    Ok(Value::Expr(output))
}

/// The expansion of `e` (its guards stripped).
pub(crate) fn expand(ctx: &Ctx<'_>, e: Expr, memo: &mut IdMap<Expr, Expr>) -> Result<Expr, Error> {
    if already_expanded(ctx, e)? {
        return Ok(e);
    }
    expand_after_scan(ctx, e, memo)
}

fn expand_after_scan(ctx: &Ctx<'_>, e: Expr, memo: &mut IdMap<Expr, Expr>) -> Result<Expr, Error> {
    // Distributing over an infinity changes where the value is defined
    // (`(x + 1)·∞` is not `x·∞ + ∞` for -1 < x < 0): leave it as built.
    if ctx
        .facts(e)?
        .bits
        .contains(verin_kernel::FactBits::HAS_INFINITY)
    {
        return Ok(e);
    }
    if let Some(expanded) = small_affine_product(ctx, e)? {
        return Ok(expanded);
    }
    // Expanding inside generators may add guards (construction floats them
    // up); they go back on the result.
    let (prepared, mut guards) = split_guards(ctx, expand_generators(ctx, e, memo)?)?;
    let generators = match Generators::of(ctx, &[prepared], Mode::Polynomial) {
        Ok(generators) => generators,
        // A part that may be infinite (a symbol in `ExtendedReals`) is not
        // a polynomial generator, for the same reason: `x - x` is not 0 at
        // `x = ∞`. The value stays as built.
        Err(error) if error.kind == ErrorKind::NotPolynomial && ctx.may_be_infinite(e)? => {
            return Ok(e);
        }
        Err(error) => return Err(error),
    };
    let value = expanded(ctx, &generators, prepared)?;
    // If conversion preserved the entire expression it cannot have
    // erased a generator. Scanning every unchanged suffix for domain
    // loss makes expanding a composition quadratic.
    if value != prepared {
        guards.extend(verin_core_functions::generator_guards(
            ctx,
            &generators.expressions,
            &[value],
        )?);
    }
    with_guards(ctx, value, &guards)
}

/// Distribute two short affine factors (including an integer scale) directly,
/// without collecting or converting polynomial generators.
fn small_affine_product(ctx: &Ctx<'_>, value: Expr) -> Result<Option<Expr>, Error> {
    const MAX_TERMS: usize = 4;
    let NodeView::Call {
        function,
        arguments: [left, right],
    } = ctx.view(value)?
    else {
        return Ok(None);
    };
    if function != BuiltinFunction::Multiply.id() {
        return Ok(None);
    }
    let factors = [left, right];
    let mut sums = [&[][..]; 2];
    let mut distributing = false;
    for (factor, terms) in factors.into_iter().zip(&mut sums) {
        *terms = match ctx.view(*factor)? {
            NodeView::Call {
                function,
                arguments,
            } if function == BuiltinFunction::Add.id() && arguments.len() <= MAX_TERMS => {
                distributing = true;
                arguments
            }
            NodeView::Integer(n) if n.to_i64().is_some_and(|n| i32::try_from(n).is_ok()) => {
                std::slice::from_ref(factor)
            }
            _ => return Ok(None),
        };
    }
    if !distributing {
        return Ok(None);
    }
    if ctx.canonical_polynomial_calls().is_none() {
        return Ok(None);
    }
    for &term in sums.into_iter().flatten() {
        let admissible = match ctx.view(term)? {
            NodeView::Symbol(_) => ctx.facts(term)?.is_finite_scalar(),
            NodeView::Integer(n) => n.to_i64().is_some_and(|n| i32::try_from(n).is_ok()),
            _ => false,
        };
        if !admissible {
            return Ok(None);
        }
    }
    let mut terms = [value; MAX_TERMS * MAX_TERMS];
    let mut len = 0;
    for &a in sums[0] {
        for &b in sums[1] {
            terms[len] = ctx.construct_builtin(BuiltinFunction::Multiply, &[a, b])?;
            len += 1;
        }
    }
    // Ordinary construction combines like monomials, including products
    // in which the same symbol appears on both sides.
    ctx.construct_builtin(BuiltinFunction::Add, &terms[..len])
        .map(Some)
}

/// Canonical sums of monomials in finite scalar symbols need no round trip
/// when construction has already collected their coefficients. Restrict
/// this check to machine-word integer coefficients: larger coefficients or
/// fractions may have stayed apart under construction's arithmetic budget.
fn already_expanded(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    if let NodeView::Call {
        function,
        arguments,
    } = ctx.view(e)?
        && function == BuiltinFunction::Add.id()
    {
        for &term in arguments {
            ctx.check()?;
            if !monomial(ctx, term)? {
                return Ok(false);
            }
        }
        return Ok(true);
    }
    monomial(ctx, e)
}

fn monomial(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    let view = ctx.view(e)?;
    if let NodeView::Call {
        function,
        arguments: [first, remaining @ ..],
    } = view
        && function == BuiltinFunction::Multiply.id()
    {
        let first_view = ctx.view(*first)?;
        let valid = match first_view {
            NodeView::Integer(n) => n.to_i64().is_some(),
            _ => monomial_factor(ctx, *first, first_view)?,
        };
        if !valid {
            return Ok(false);
        }
        // Any number after the leading coefficient means construction did
        // not fold them; it is not a single canonical monomial.
        for &factor in remaining {
            ctx.check()?;
            if !monomial_factor(ctx, factor, ctx.view(factor)?)? {
                return Ok(false);
            }
        }
        return Ok(true);
    }
    Ok(match view {
        NodeView::Integer(n) => n.to_i64().is_some(),
        _ => monomial_factor(ctx, e, view)?,
    })
}

fn monomial_factor(ctx: &Ctx<'_>, e: Expr, view: NodeView<'_>) -> Result<bool, Error> {
    Ok(match view {
        NodeView::Symbol(_) => ctx.facts(e)?.is_finite_scalar(),
        NodeView::Call {
            function,
            arguments: [base, power],
        } if function == BuiltinFunction::Power.id() => {
            matches!(ctx.view(*base)?, NodeView::Symbol(_))
                && ctx.facts(*base)?.is_finite_scalar()
                && matches!(ctx.view(*power)?, NodeView::Integer(n)
                    if n.to_i64().is_some_and(|n| u32::try_from(n).is_ok()))
        }
        _ => false,
    })
}

/// `e` with the inside of every generator expanded.
fn expand_generators(ctx: &Ctx<'_>, e: Expr, memo: &mut IdMap<Expr, Expr>) -> Result<Expr, Error> {
    if let Some(&known) = memo.get(&e) {
        return Ok(known);
    }
    ctx.check()?;
    let result = match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if function == BuiltinFunction::Add.id()
            || function == BuiltinFunction::Multiply.id() =>
        {
            rebuild(ctx, e, function, arguments, expand_generators, memo)?
        }
        NodeView::Call {
            function,
            arguments: &[base, power],
        } if function == BuiltinFunction::Power.id() => {
            match crate::convert::exponent(ctx, power)? {
                crate::convert::Exponent::Natural(_) => {
                    let inner = expand_generators(ctx, base, memo)?;
                    if inner == base {
                        e
                    } else {
                        ctx.power(inner, power)?
                    }
                }
                crate::convert::Exponent::NegativeInteger(n) => {
                    // 1/b**n with b**n expanded: one unit `B**-1`.
                    let magnitude = i64::try_from(n)
                        .map_err(|_| crate::error::internal("exponent out of range"))?;
                    let positive = ctx.power(
                        base,
                        ctx.integer(verin_kernel::Integer::from_i64(magnitude))?,
                    )?;
                    let expanded = expand(ctx, positive, memo)?;
                    ctx.power(expanded, ctx.integer(verin_kernel::Integer::from_i64(-1))?)?
                }
                _ => {
                    let new_base = expand(ctx, base, memo)?;
                    let new_power = expand(ctx, power, memo)?;
                    if new_base == base && new_power == power {
                        e
                    } else {
                        ctx.power(new_base, new_power)?
                    }
                }
            }
        }
        NodeView::Call {
            function,
            arguments,
        } if !holds_arguments(function) && !arguments.is_empty() => {
            rebuild(ctx, e, function, arguments, expand, memo)?
        }
        _ => e,
    };
    memo.insert(e, result);
    Ok(result)
}

fn holds_arguments(function: verin_kernel::FunctionId) -> bool {
    [
        BuiltinFunction::Hold,
        BuiltinFunction::Tuple,
        BuiltinFunction::ForAll,
        BuiltinFunction::Exists,
    ]
    .iter()
    .any(|held| held.id() == function)
}

fn rebuild(
    ctx: &Ctx<'_>,
    e: Expr,
    function: verin_kernel::FunctionId,
    arguments: &[Expr],
    mut map: impl FnMut(&Ctx<'_>, Expr, &mut IdMap<Expr, Expr>) -> Result<Expr, Error>,
    memo: &mut IdMap<Expr, Expr>,
) -> Result<Expr, Error> {
    let mut changed = false;
    let mut mapped = Vec::with_capacity(arguments.len());
    for &argument in arguments {
        let new = map(ctx, argument, memo)?;
        changed |= new != argument;
        mapped.push(new);
    }
    if changed {
        ctx.construct(function, &mapped)
    } else {
        Ok(e)
    }
}
