use verin::*;

use crate::support::{integer, symbol, with_ctx};

fn line(ctx: &Ctx<'_>, e: Expr) -> Result<String, Error> {
    ctx.to_text(e, ToTextOptions::default())
}

fn code(ctx: &Ctx<'_>, e: Expr) -> Result<String, Error> {
    ctx.to_text(
        e,
        ToTextOptions {
            form: Some(ToTextForm::Code),
            ..Default::default()
        },
    )
}

/// `x/x` is `x * x**-1`.
fn divide(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Result<Expr, Error> {
    let minus_one = integer(ctx, -1)?;
    let reciprocal = ctx.power(b, minus_one)?;
    ctx.multiply(a, reciprocal)
}

#[test]
fn x_over_x_is_one_where_x_is_nonzero() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x")?;
        let quotient = divide(ctx, x, x)?;
        assert_eq!(line(ctx, quotient)?, "1  (x ≠ 0)");
        assert_eq!(code(ctx, quotient)?, "Integer(1).assume(x.not_equal_to(0))");
        Ok(())
    });
}

#[test]
fn hold_leaves_a_piece_uncombined() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x")?;
        let value = ctx.add(ctx.hold(x, HoldOptions::default())?, x)?;
        assert_ne!(value, ctx.add(x, x)?);
        assert_eq!(value, ctx.parse("hold(x) + x", ParseOptions::default())?);
        Ok(())
    });
}

#[test]
fn simplify_returns_its_input_for_now() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x")?;
        let sum = ctx.add(x, integer(ctx, 1)?)?;
        assert_eq!(ctx.simplify(sum, SimplifyOptions::default())?, sum);
        Ok(())
    });
}

#[test]
fn equal_to_builds_the_equal_condition() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x")?;
        let condition = ctx.equal_to(x, integer(ctx, 2)?, EqualToOptions::default())?;
        assert_eq!(line(ctx, condition)?, "x = 2");
        assert_eq!(code(ctx, condition)?, "x.equal_to(2)");
        Ok(())
    });
}

#[test]
fn sums_products_and_powers_print_in_both_forms() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x")?;
        let y = symbol(ctx, "y")?;
        let two = integer(ctx, 2)?;
        let minus_three = integer(ctx, -3)?;
        let square = ctx.power(x, two)?;
        let term = ctx.multiply(minus_three, y)?;
        let sum = ctx.add(square, term)?;
        assert_eq!(line(ctx, sum)?, "x² - 3·y");
        assert_eq!(code(ctx, sum)?, "x**2 - 3*y");
        let half_x = divide(ctx, x, two)?;
        assert_eq!(line(ctx, half_x)?, "x/2");
        let reciprocal = divide(ctx, integer(ctx, 1)?, ctx.add(x, y)?)?;
        assert_eq!(code(ctx, reciprocal)?, "1/(x + y)");
        Ok(())
    });
}

#[test]
fn a_counterexample_does_not_discard_a_parameter_region() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x")?;
        let nz = ctx.not_equal_to(x, integer(ctx, 0)?, Default::default())?;
        assert_eq!(ctx.always(nz, Default::default())?, Truth::False);
        assert_eq!(ctx.sometimes(nz, Default::default())?, Truth::True);
        // Integration must split on a symbolic slope, not treat it as zero.
        assert_eq!(
            verin_rewriting::decide_condition(ctx, nz)?,
            verin_rewriting::Decision::Unknown
        );
        Ok(())
    });
}

#[test]
fn a_limit_that_found_no_method_can_be_inspected() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x")?;
        let e = ctx.parse("exp(a*x)", Default::default())?;
        let to = ctx.parse("∞", Default::default())?;
        let result = ctx.limit(
            e,
            x,
            LimitOptions {
                to: Some(to),
                ..Default::default()
            },
        )?;
        let parts = ctx.incomplete_parts(result, Default::default())?;
        let [entry] = parts.as_slice() else {
            panic!("expected exactly one incomplete part")
        };
        assert_eq!(entry.part, result);
        assert_eq!(entry.reason, "no_method");
        assert!(
            ctx.describe(result, Default::default())?
                .contains(&entry.hint)
        );
        Ok(())
    });
}

#[test]
fn describe_reports_the_current_domain_and_guard() {
    with_ctx(|ctx| {
        let x = ctx.symbol(
            "describe_x",
            SymbolOptions {
                domain: Some(ctx.parse("PositiveReals", Default::default())?),
                ..Default::default()
            },
        )?;
        let guard = ctx.less_than(x, integer(ctx, 10)?, Default::default())?;
        let guarded = ctx.assume(x, guard, Default::default())?;
        let description = ctx.describe(guarded, Default::default())?;
        let condition = ctx.to_text(guard, Default::default())?;
        assert!(description.contains("PositiveReals"));
        assert!(
            description
                .split_once("Guards:")
                .is_some_and(|(_, text)| text.contains(&condition))
        );
        Ok(())
    });
}

#[test]
fn resource_exhaustion_preserves_typed_incomplete_results() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x")?;
        let expression = ctx.power(x, integer(ctx, 2)?)?;
        let budget = CallBudget {
            time: Some(std::time::Duration::ZERO),
            ..CallBudget::default()
        };
        let derivative = ctx.derivative(
            expression,
            x,
            DerivativeOptions {
                budget,
                ..DerivativeOptions::default()
            },
        )?;
        assert!(!ctx.is_complete(derivative, Default::default())?);
        assert_eq!(
            ctx.incomplete_parts(derivative, Default::default())?[0].reason,
            "time_limit"
        );
        assert_eq!(
            ctx.derivative(expression, x, Default::default())?,
            ctx.multiply(integer(ctx, 2)?, x)?
        );

        let error = ctx
            .free_symbols(divide(ctx, x, x)?, FreeSymbolsOptions { budget })
            .unwrap_err();
        let ErrorKind::Incomplete { expression, parts } = error.kind else {
            panic!("expected an incomplete call, got {error:?}");
        };
        assert_eq!(
            ctx.incomplete_parts(expression, Default::default())?,
            parts
                .into_iter()
                .map(IncompletePart::from)
                .collect::<Vec<_>>()
        );

        let condition = ctx.equal_to(x, x, Default::default())?;
        let truth = ctx.always(condition, AlwaysOptions { budget })?;
        assert!(!truth.is_complete());
        assert_eq!(truth.incomplete_parts(ctx)?[0].reason, "time_limit");
        assert_eq!(ctx.always(condition, Default::default())?, Truth::True);
        Ok(())
    });
}

#[test]
fn a_lazy_operation_charges_its_operands_to_its_budget() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x")?;
        let sum = ctx.add(x, integer(ctx, 1)?)?;
        let inner = ctx.lazy().expand(sum, Default::default())?;
        let zero = std::time::Duration::ZERO;
        let pending = ctx.lazy().derivative(
            inner,
            x,
            DerivativeOptions {
                budget: CallBudget {
                    time: Some(zero),
                    memory: None,
                },
                ..Default::default()
            },
        )?;
        assert!(matches!(
            ctx.force(pending),
            Err(Error {
                kind: ErrorKind::Incomplete { .. },
                ..
            })
        ));
        assert!(ctx.is_deferred(inner)? && ctx.is_deferred(pending)?);
        assert_eq!(
            ctx.force(ctx.lazy().derivative(inner, x, Default::default())?)?,
            integer(ctx, 1)?
        );
        Ok(())
    });
}

#[test]
fn a_stopped_search_can_publish_its_best_valid_expression() -> Result<(), Error> {
    use std::sync::Arc;
    use std::time::Duration;

    fn best(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
        let [Value::Expr(value), Value::Bool(memory)] = arguments else {
            unreachable!("the stub takes a valid form and which resource to exhaust");
        };
        let time = (!memory).then_some(Duration::ZERO);
        ctx.with_call_budget(time, memory.then_some(0), |limited| {
            let stop = limited.check().unwrap_err();
            let limit = match stop.kind {
                InterruptKind::TimeLimit { .. } => IncompleteLimit::Time,
                InterruptKind::MemoryLimit { .. } | InterruptKind::EngineMemoryLimit { .. } => {
                    IncompleteLimit::Memory
                }
                InterruptKind::StackLimit | InterruptKind::Cancelled => return Err(stop.into()),
            };
            limited
                .incomplete_best("test.best", *value, limit)
                .map(Value::Expr)
        })
    }

    let mut registry = RegistryBuilder::new();
    verin_core_functions::register(&mut registry).unwrap();
    verin_rewriting::register(&mut registry).unwrap();
    verin_printing::register(&mut registry).unwrap();
    register_incomplete_best(&mut registry, "test.best", "Retry with a larger limit.").unwrap();
    registry.operation("test.best", best).unwrap();
    let operations: Vec<_> = verin_rewriting::OPERATION_NAMES
        .iter()
        .chain(verin_printing::OPERATIONS)
        .copied()
        .chain(["test.best"])
        .collect();
    let workspace = Workspace::new(Arc::new(registry.finish(&operations).unwrap()));
    workspace.run(Arc::new(Settings::default()), &Run::unlimited(), |ctx| {
        let value = integer(ctx, 7)?;
        for (memory, reason) in [(false, "time_limit"), (true, "memory_limit")] {
            let Value::Expr(partial) =
                ctx.call_named("test.best", &[Value::Expr(value), Value::Bool(memory)])?
            else {
                panic!("best-so-far is an ordinary expression result");
            };
            assert!(!ctx.is_complete(partial, Default::default())?);
            let parts = ctx.incomplete_parts(partial, Default::default())?;
            let [part] = parts.as_slice() else {
                panic!("one diagnostic for the search")
            };
            assert_eq!(part.part, partial);
            assert_eq!(part.reason, reason);
            let description = ctx.describe(partial, Default::default())?;
            assert!(description.contains(reason) && description.contains(&part.hint));
            let label = reason.replace('_', " ");
            let printed = format!("incomplete(\"{label}\", test.best(7))");
            assert_eq!(line(ctx, partial)?, printed);
            assert!(code(ctx, partial)?.contains("test.best(7)"));
            assert_eq!(ctx.add(partial, integer(ctx, 5)?)?, integer(ctx, 12)?);
            assert_eq!(ctx.force(partial)?, value);
        }
        Ok(())
    })
}

#[test]
fn continuing_the_factor_remainder_gives_the_unlimited_answer() {
    use std::time::Duration;
    with_ctx(|ctx| {
        let parse = |s: &str| ctx.parse(s, ParseOptions::default());
        let x = symbol(ctx, "x")?;
        let caps = CallBudget {
            time: Some(Duration::ZERO),
            memory: None,
        };
        for n in [2, 3] {
            let power = ctx.power(x, integer(ctx, n)?)?;
            let quotient = ctx.add(power, integer(ctx, -1)?)?;
            let CallOutcome::Incomplete(marker) = run_operation(
                ctx,
                ctx.operation("factor").unwrap(),
                &[Value::Expr(quotient)],
                caps,
            )?
            else {
                panic!("a zero budget must stop before starting the factorization");
            };
            let partial = ctx.multiply(x, marker)?;
            let restored = parse(&line(ctx, partial)?)?;
            assert_eq!(restored, partial);
            assert_eq!(
                ctx.incomplete_parts(restored, Default::default())?[0].part,
                marker
            );
            let whole = ctx.multiply(x, quotient)?;
            let continued = ctx.with_call_budget(Some(Duration::from_secs(1)), None, |ctx| {
                retry_incomplete(ctx, restored)
            })?;
            assert_eq!(continued, ctx.factor(whole, Default::default())?);
        }
        Ok(())
    });
}

#[test]
fn continuing_an_integral_sum_does_not_integrate_finished_terms_again() {
    use std::time::Duration;
    with_ctx(|ctx| {
        let parse = |s: &str| ctx.parse(s, ParseOptions::default());
        let x = symbol(ctx, "x")?;
        for n in [2, 3] {
            let rest = format!("x^{n}");
            let partial = parse(&format!(
                r#"x + incomplete("time limit", integral({rest}, x))"#
            ))?;
            assert_eq!(parse(&line(ctx, partial)?)?, partial);
            let full = ctx.integrate(parse(&format!("1 + {rest}"))?, x, Default::default())?;
            let continued = ctx.with_call_budget(Some(Duration::from_secs(1)), None, |ctx| {
                retry_incomplete(ctx, partial)
            })?;
            assert_eq!(continued, ctx.force(full)?);
        }
        Ok(())
    });
}

#[test]
fn continuing_simplify_uses_the_already_justified_form() {
    with_ctx(|ctx| {
        let parse = |s: &str| ctx.parse(s, ParseOptions::default());
        let stopped = parse(r#"incomplete("time limit", simplify((x² - 1)/(x - 1)))"#)?;
        let full = ctx.simplify(parse("(x² - 1)/(x - 1)")?, Default::default())?;
        assert_eq!(retry_incomplete(ctx, stopped)?, full);
        Ok(())
    });
}

/// A sum over an infinite range states only the conditions that it needs,
/// not that `∞` or `ℕ` exists.
#[test]
fn an_infinite_sum_states_no_condition_on_its_range() {
    with_ctx(|ctx| {
        let sum = |term: &str, over: &str| -> Result<String, Error> {
            let arguments = [term, "k", over].map(|e| ctx.parse(e, Default::default()));
            let arguments = arguments
                .into_iter()
                .map(|e| e.map(Value::Expr))
                .collect::<Result<Vec<_>, _>>()?;
            match ctx.call_named("sum", &arguments)? {
                Value::Expr(sum) => ctx.to_text(ctx.force(sum)?, Default::default()),
                other => panic!("{other:?}"),
            }
        };
        assert_eq!(sum("1/(k*(k + 1))", "(1, infinity)")?, "1");
        assert_eq!(sum("x^k/factorial(k)", "(0, infinity)")?, "exp(x)");
        assert_eq!(sum("(1/2)^k", "Naturals")?, "2");
        assert_eq!(
            sum("x^k", "(1, infinity)")?,
            "x/(-x + 1)  (|x| < 1, -x + 1 ≠ 0)"
        );
        Ok(())
    });
}

/// The term shows `n!` and a coefficient past the order shows `Γ(1/3)`, which
/// the results don't. Both always exist, so there is nothing to state.
#[test]
fn values_that_always_exist_leave_no_condition() {
    with_ctx(|ctx| {
        let naturals = ctx.parse("Naturals", Default::default())?;
        let natural = SymbolOptions {
            domain: Some(naturals),
            ..Default::default()
        };
        ctx.symbol("n", natural)?;
        let answer = |operation: &str, arguments: &[&str], rest: &[Value]| {
            let mut values = Vec::new();
            for argument in arguments {
                values.push(Value::Expr(ctx.parse(argument, Default::default())?));
            }
            values.extend_from_slice(rest);
            match ctx.call_named(operation, &values)? {
                Value::Expr(e) => ctx.to_text(ctx.force(e)?, Default::default()),
                other => panic!("{other:?}"),
            }
        };
        let binomial = "factorial(n)/(factorial(k)*factorial(n - k))";
        assert_eq!(answer("sum", &[binomial, "k", "(0, n)"], &[])?, "2^n");
        let input = ["1 + gamma_function(1/3)*x^9", "x", "0", "5"];
        let both = [Value::Text("both".into())];
        assert_eq!(answer("series_expansion", &input, &both)?, "1 + O(x⁶)");
        Ok(())
    });
}
