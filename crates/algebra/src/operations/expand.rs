//! `expand`: distribute products and nonnegative integer powers of sums.
//!
//! Every part that is not polynomial (function calls, other powers) is a
//! generator; its arguments are expanded first, so `sin(x*(x + 1))`
//! becomes `sin(x² + x)`. Negative powers stay units with expanded bases:
//! `(x + 1)**-2` is `1/(x² + 2x + 1)`. Held parts are never entered.
//! Guards are kept; construction adds any it needs (`x*(1/x + 1)` is
//! `x + 1  (x ≠ 0)`).

use std::collections::HashMap;

use cedar_kernel::{BuiltinFunction, Ctx, Error, Expr, NodeView, Value};

use super::{guarded_operation, split_guards, with_guards};
use crate::convert::{Generators, Mode, to_expression, to_polynomial};

pub(crate) fn expand_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    guarded_operation(ctx, "expand", "expansion", arguments, |value| {
        Ok((expand(ctx, value, &mut HashMap::new())?, Vec::new()))
    })
}

/// The expansion of `e` (its guards stripped).
pub(crate) fn expand(
    ctx: &Ctx<'_>,
    e: Expr,
    memo: &mut HashMap<Expr, Expr>,
) -> Result<Expr, Error> {
    // Expanding inside generators may add guards (construction floats them
    // up); they go back on the result.
    let (prepared, guards) = split_guards(ctx, expand_generators(ctx, e, memo)?)?;
    let generators = Generators::of(ctx, &[prepared], Mode::Polynomial)?;
    let polynomial = to_polynomial(ctx, &generators, prepared)?;
    with_guards(ctx, to_expression(ctx, &generators, &polynomial)?, &guards)
}

/// `e` with the inside of every generator expanded.
fn expand_generators(
    ctx: &Ctx<'_>,
    e: Expr,
    memo: &mut HashMap<Expr, Expr>,
) -> Result<Expr, Error> {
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
            rebuild(
                ctx,
                e,
                function,
                arguments,
                |ctx, argument, memo| expand_generators(ctx, argument, memo),
                memo,
            )?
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
                        ctx.integer(cedar_kernel::Integer::from_i64(magnitude))?,
                    )?;
                    let expanded = expand(ctx, positive, memo)?;
                    ctx.power(expanded, ctx.integer(cedar_kernel::Integer::from_i64(-1))?)?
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
        } if !holds_arguments(function) && !arguments.is_empty() => rebuild(
            ctx,
            e,
            function,
            arguments,
            |ctx, argument, memo| expand(ctx, argument, memo),
            memo,
        )?,
        _ => e,
    };
    memo.insert(e, result);
    Ok(result)
}

fn holds_arguments(function: cedar_kernel::FunctionId) -> bool {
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
    function: cedar_kernel::FunctionId,
    arguments: &[Expr],
    mut map: impl FnMut(&Ctx<'_>, Expr, &mut HashMap<Expr, Expr>) -> Result<Expr, Error>,
    memo: &mut HashMap<Expr, Expr>,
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
