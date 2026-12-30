//! A call is undefined where an argument is undefined, so an automatic rule
//! that drops an argument must leave the argument's condition behind.

use std::collections::HashSet;

use verin::*;

use crate::support::*;

/// Whether `e` still says that `symbol` cannot be zero: a negative power of
/// it somewhere, or a condition on it.
fn accounts_for(ctx: &Ctx<'_>, e: Expr, symbol: Expr) -> Result<bool, Error> {
    let mut seen = HashSet::new();
    let mut pending = vec![e];
    while let Some(e) = pending.pop() {
        if !seen.insert(e) {
            continue;
        }
        match ctx.view(e)? {
            NodeView::Call {
                function,
                arguments,
            } => {
                if function == BuiltinFunction::Power.id()
                    && ctx.facts(arguments[1])?.bits.contains(FactBits::NEGATIVE)
                    && mentions(ctx, arguments[0], symbol)?
                {
                    return Ok(true);
                }
                pending.extend_from_slice(arguments);
            }
            NodeView::Apply { head, arguments } => {
                pending.push(head);
                pending.extend_from_slice(arguments);
            }
            NodeView::Guarded { value, conditions } => {
                for &condition in conditions {
                    if mentions(ctx, condition, symbol)? {
                        return Ok(true);
                    }
                }
                pending.push(value);
            }
            _ => {}
        }
    }
    Ok(false)
}

fn mentions(ctx: &Ctx<'_>, e: Expr, symbol: Expr) -> Result<bool, Error> {
    Ok(e == symbol
        || match ctx.view(e)? {
            NodeView::Call { arguments, .. } => {
                for &argument in arguments {
                    if mentions(ctx, argument, symbol)? {
                        return Ok(true);
                    }
                }
                false
            }
            _ => false,
        })
}

/// Every choice of `count` items of `pool`.
fn choices(pool: &[Expr], count: usize) -> Vec<Vec<Expr>> {
    (0..count).fold(vec![Vec::new()], |all, _| {
        all.iter()
            .flat_map(|chosen| {
                pool.iter()
                    .map(|&e| chosen.iter().copied().chain([e]).collect())
            })
            .collect()
    })
}

#[test]
fn special_values_keep_the_conditions_of_dropped_parameters() {
    with_ctx(|ctx| {
        let zero = integer(ctx, 0)?;
        let y = symbol(ctx, "y")?;
        let reciprocal = ctx.power(y, integer(ctx, -1)?)?;
        let nonzero = ctx.construct_builtin(BuiltinFunction::NotEqual, &[y, zero])?;
        let call = |name: &str, arguments: &[Expr]| {
            ctx.construct(ctx.registry().function(name).unwrap(), arguments)
        };
        // The constant polynomial at a point, and Li at zero of an order.
        assert_eq!(
            call("legendre", &[reciprocal, zero])?,
            ctx.guarded(integer(ctx, 1)?, &[nonzero])?
        );
        assert_eq!(
            call("polylog", &[zero, reciprocal])?,
            ctx.guarded(zero, &[nonzero])?
        );
        // The parameter of the variable that is zero.
        let tuple = |items: &[Expr]| ctx.construct_builtin(BuiltinFunction::Tuple, items);
        let (x, one) = (symbol(ctx, "x")?, integer(ctx, 1)?);
        let appell = |b| call("appell_f1", &[zero, x, one, tuple(&[b, one])?, one]);
        assert_eq!(appell(reciprocal)?, ctx.guarded(appell(one)?, &[nonzero])?);
        // A set is undefined where a member is.
        let empty = call("FiniteSet", &[])?;
        assert_eq!(
            call("intersection", &[call("FiniteSet", &[reciprocal])?, empty])?,
            ctx.guarded(empty, &[nonzero])?
        );
        // tan(y) is defined where cos(y) is not zero. No such condition is
        // known for gamma(y), so the call stays.
        let tangent = ctx.construct_builtin(BuiltinFunction::Tan, &[y])?;
        let cosine = ctx.construct_builtin(BuiltinFunction::Cos, &[y])?;
        let defined = ctx.construct_builtin(BuiltinFunction::NotEqual, &[cosine, zero])?;
        assert_eq!(
            call("legendre", &[tangent, zero])?,
            ctx.guarded(one, &[defined])?
        );
        let gamma = call("gamma_function", &[y])?;
        assert!(mentions(ctx, call("legendre", &[gamma, zero])?, gamma)?);
        // Nothing is dropped, so nothing is added.
        assert_eq!(call("legendre", &[y, zero])?, integer(ctx, 1)?);
        let sine = |e| ctx.construct_builtin(BuiltinFunction::Sin, &[e]);
        let odd = sine(ctx.multiply(integer(ctx, -1)?, tangent)?)?;
        assert_eq!(odd, ctx.multiply(integer(ctx, -1)?, sine(tangent)?)?);
        Ok(())
    });
}

#[test]
#[ignore = "slow: every registered function on every small argument list"]
fn a_dropped_argument_leaves_its_condition() {
    with_ctx(|ctx| {
        let registry = ctx.registry();
        let tuple = |items: &[Expr]| ctx.construct_builtin(BuiltinFunction::Tuple, items);
        let complex = symbol(ctx, "y")?;
        let real = ctx.symbol(
            "r",
            SymbolOptions {
                domain: Some(ctx.parse("Reals", Default::default())?),
                ..Default::default()
            },
        )?;
        let pool = [
            integer(ctx, 0)?,
            integer(ctx, 1)?,
            integer(ctx, -1)?,
            integer(ctx, 2)?,
            symbol(ctx, "x")?,
        ];
        let mut lost = Vec::new();
        for (function, descriptor) in registry.functions() {
            // A series is formal in its variable, also at a pole.
            if !descriptor.properties.strict() || descriptor.name == "series_from_parts" {
                continue;
            }
            let arities = descriptor.arity.map_or(1..=3, |n| n as usize..=n as usize);
            for arity in arities.filter(|n| *n > 0) {
                for others in choices(&pool, arity - 1) {
                    for (y, power) in [(complex, -1), (real, -1), (real, -2)] {
                        let undefined_at_zero = ctx.power(y, integer(ctx, power)?)?;
                        for position in 0..arity {
                            let mut arguments = others.clone();
                            arguments.insert(position, undefined_at_zero);
                            // The special functions with parameter lists.
                            let lists = arguments
                                .iter()
                                .enumerate()
                                .map(|(i, &e)| if i == 0 { Ok(e) } else { tuple(&[e]) })
                                .collect::<Result<Vec<_>, _>>()?;
                            for arguments in [arguments, lists] {
                                let Ok(result) = ctx.construct(function, &arguments) else {
                                    continue;
                                };
                                if !accounts_for(ctx, result, y)? {
                                    lost.push(format!(
                                        "{}: {} from {position} of {arity}",
                                        descriptor.name,
                                        ctx.to_text(result, Default::default())?
                                    ));
                                }
                            }
                        }
                    }
                }
            }
        }
        lost.sort();
        lost.dedup();
        assert!(lost.is_empty(), "{lost:#?}");
        Ok(())
    });
}
