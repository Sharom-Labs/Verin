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
            NodeView::Lambda { body, .. } => pending.push(body),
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

/// The functions the kernel does not compare, because a call can be defined
/// where an argument is not, and yet have a rule. Each says why the rule
/// loses no condition; the tests below construct them.
const EXEMPT_WITH_A_RULE: &[&str] = &[
    // Moves a guard into the condition that already states it.
    "ImageSet",
    // Presentation: checks that the names are symbols.
    "binder_names",
    // Only sorts its rows.
    "function_table",
    // Turns a written body into a bound one, which keeps its own guards.
    "integral",
    // Moves presentation names from the problem to the whole call.
    "no_limit",
    // Decides tests; see `a_decided_test_was_defined`.
    "piecewise",
    // As `integral`.
    "product",
    "sum",
    // Check three stored numbers, or the source, and keep the call.
    "verin.internal.approximation",
    "verin.internal.float",
];

#[test]
fn every_exempt_rule_is_accounted_for() {
    with_ctx(|ctx| {
        let mut exempt: Vec<&str> = ctx
            .registry()
            .functions()
            .filter(|(_, d)| d.construct.is_some() && !d.properties.strict())
            .map(|(_, d)| d.name.as_str())
            .collect();
        exempt.sort_unstable();
        assert_eq!(exempt, EXEMPT_WITH_A_RULE);
        Ok(())
    });
}

/// The first test of a piecewise value is always evaluated, so the value is
/// undefined where the test is, whatever the facts say about its truth. A
/// later test or value matters only when it is reached.
fn decided_tests_were_defined(
    domain: &str,
    power: i64,
    function: Option<BuiltinFunction>,
    relations: &[BuiltinFunction],
) {
    with_ctx(|ctx| {
        use BuiltinFunction as F;
        let (zero, one) = (integer(ctx, 0)?, integer(ctx, 1)?);
        let y = ctx.symbol(
            "y",
            SymbolOptions {
                domain: Some(ctx.parse(domain, Default::default())?),
                ..Default::default()
            },
        )?;
        let otherwise = ctx.construct_builtin(F::True, &[])?;
        let never = ctx.construct_builtin(F::False, &[])?;
        let undefined = ctx.power(y, integer(ctx, power)?)?;
        let left = match function {
            Some(function) => ctx.construct_builtin(function, &[undefined])?,
            None => undefined,
        };
        let mut tests = Vec::new();
        for &relation in relations {
            if relation == F::Element {
                let reals = ctx.parse("Reals", Default::default())?;
                tests.push(ctx.construct_builtin(relation, &[left, reals])?);
                continue;
            }
            for right in [zero, one, left] {
                tests.push(ctx.construct_builtin(relation, &[left, right])?);
            }
        }
        let mut lost = Vec::new();
        for test in tests {
            // A later constant decides the truth of the last three, but only
            // after the first operand was evaluated.
            let composed = [
                test,
                ctx.construct_builtin(F::Not, &[test])?,
                ctx.construct_builtin(F::And, &[test, never])?,
                ctx.construct_builtin(F::Or, &[test, otherwise])?,
                ctx.construct_builtin(F::Implies, &[test, otherwise])?,
            ];
            for test in composed {
                for (first, second) in [(zero, one), (one, one)] {
                    let arguments = [first, test, second, otherwise];
                    let result = ctx.construct_builtin(F::Piecewise, &arguments)?;
                    if !accounts_for(ctx, result, y)? {
                        lost.push(format!(
                            "{} from {}",
                            ctx.to_text(result, Default::default())?,
                            ctx.to_text(test, Default::default())?
                        ));
                    }
                }
            }
        }
        assert!(lost.is_empty(), "{lost:#?}");
        Ok(())
    });
}

const EQUALITIES: &[BuiltinFunction] = &[
    BuiltinFunction::Element,
    BuiltinFunction::Equal,
    BuiltinFunction::NotEqual,
];

const ORDERS: &[BuiltinFunction] = &[
    BuiltinFunction::Less,
    BuiltinFunction::LessOrEqual,
    BuiltinFunction::Greater,
    BuiltinFunction::GreaterOrEqual,
];

#[test]
fn a_decided_equation_was_defined() {
    decided_tests_were_defined("Complexes", -1, None, EQUALITIES);
}

#[test]
fn a_decided_inequality_was_defined() {
    decided_tests_were_defined("Reals", -2, None, ORDERS);
}

#[test]
fn a_decided_equation_of_an_exponential_was_defined() {
    decided_tests_were_defined("Reals", -1, Some(BuiltinFunction::Exp), EQUALITIES);
}

#[test]
#[ignore = "slow: every relation of every undefined part"]
fn every_decided_test_was_defined() {
    for domain in ["Complexes", "Reals"] {
        for power in [-1, -2] {
            for function in [None, Some(BuiltinFunction::Exp)] {
                for relations in [EQUALITIES, ORDERS] {
                    decided_tests_were_defined(domain, power, function, relations);
                }
            }
        }
    }
}

#[test]
fn a_binder_keeps_the_conditions_of_its_body_and_range() {
    with_ctx(|ctx| {
        let (y, k) = (symbol(ctx, "y")?, symbol(ctx, "k")?);
        let reciprocal = ctx.power(y, integer(ctx, -1)?)?;
        let one = integer(ctx, 1)?;
        let call = |name: &str, arguments: &[Expr]| {
            ctx.construct(ctx.registry().function(name).unwrap(), arguments)
        };
        let guarded = ctx.multiply(y, reciprocal)?;
        let range = call(
            "Interval",
            &[
                one,
                reciprocal,
                ctx.construct_builtin(BuiltinFunction::False, &[])?,
                ctx.construct_builtin(BuiltinFunction::False, &[])?,
            ],
        )?;
        let finite = call("FiniteSet", &[one, reciprocal])?;
        for (name, body, over) in [
            ("integral", guarded, None),
            ("integral", reciprocal, None),
            ("integral", guarded, Some(finite)),
            ("integral", one, Some(range)),
            ("sum", guarded, Some(finite)),
            ("sum", one, Some(finite)),
            ("product", guarded, Some(finite)),
            ("product", one, Some(finite)),
            ("ImageSet", guarded, None),
        ] {
            let mut arguments = vec![body, k];
            arguments.extend(over);
            // A range the operation refuses builds nothing.
            let Ok(result) = call(name, &arguments) else {
                continue;
            };
            assert!(
                accounts_for(ctx, result, y)?,
                "{name}: {}",
                ctx.to_text(result, Default::default())?
            );
        }
        Ok(())
    });
}

#[test]
fn an_argument_a_function_ignores_leaves_its_condition() {
    with_ctx(|ctx| {
        let (x, y) = (symbol(ctx, "x")?, symbol(ctx, "y")?);
        let zero = integer(ctx, 0)?;
        let inverse = ctx.power(y, integer(ctx, -1)?)?;
        let expected = ctx.guarded(
            zero,
            &[ctx.construct_builtin(BuiltinFunction::NotEqual, &[y, zero])?],
        )?;
        let constant = ctx.lambda(1, zero)?;
        assert_eq!(ctx.apply(constant, &[inverse])?, expected);
        assert_eq!(ctx.apply(constant, &[x])?, zero);
        // The body of z ↦ z - z has no z left.
        let slot = ctx.slot(0)?;
        let negated = ctx.multiply(integer(ctx, -1)?, slot)?;
        let difference = ctx.lambda(1, ctx.add(slot, negated)?)?;
        assert_eq!(ctx.apply(difference, &[inverse])?, expected);
        // Of two arguments, only the ignored one asks for a condition.
        let second = ctx.lambda(2, ctx.slot(1)?)?;
        assert_eq!(ctx.apply(second, &[x, inverse])?, inverse);
        let value = ctx.apply(second, &[inverse, x])?;
        assert!(accounts_for(ctx, value, y)?);
        Ok(())
    });
}

#[test]
fn a_sum_keeps_the_condition_of_a_point_its_body_ignores() {
    with_ctx(|ctx| {
        let (k, y) = (symbol(ctx, "k")?, symbol(ctx, "y")?);
        let (zero, two) = (integer(ctx, 0)?, integer(ctx, 2)?);
        let inverse = ctx.power(y, integer(ctx, -1)?)?;
        let finite_set = ctx.registry().function("FiniteSet").unwrap();
        let over = ctx.construct(finite_set, &[inverse])?;
        let nonzero = ctx.construct_builtin(BuiltinFunction::NotEqual, &[y, zero])?;
        let expected = ctx.guarded(two, &[nonzero])?;
        let sum = |body| ctx.force(ctx.sum(body, k, over, Default::default())?);
        assert_eq!(sum(two)?, expected);
        let product = ctx.product(two, k, over, Default::default())?;
        assert_eq!(ctx.force(product)?, expected);
        // The body itself says where this one is defined.
        assert_eq!(sum(k)?, inverse);
        Ok(())
    });
}
