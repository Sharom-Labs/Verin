use super::properties::Generator;
use super::*;

fn constant(ctx: &Ctx<'_>, builtin: BuiltinFunction) -> Expr {
    ctx.construct_builtin(builtin, &[]).unwrap()
}
fn relation(ctx: &Ctx<'_>, builtin: BuiltinFunction, left: Expr, right: Expr) -> Expr {
    ctx.construct_builtin(builtin, &[left, right]).unwrap()
}
fn piecewise(ctx: &Ctx<'_>, arguments: &[Expr]) -> Result<Expr, Error> {
    ctx.construct_builtin(BuiltinFunction::Piecewise, arguments)
}
#[test]
fn a_branch_proved_false_is_dropped_and_one_proved_true_ends_the_value() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let (x, truth) = (symbol(ctx, "x"), constant(ctx, BuiltinFunction::True));
        let (one, two, three) = (integer(ctx, 1), integer(ctx, 2), integer(ctx, 3));
        let unknown = relation(ctx, BuiltinFunction::Greater, x, one);
        let false_ = relation(ctx, BuiltinFunction::Less, two, one);
        let true_ = relation(ctx, BuiltinFunction::LessOrEqual, one, one);
        let built = piecewise(ctx, &[one, false_, two, unknown, three, true_, x, unknown])?;
        assert_eq!(built, piecewise(ctx, &[two, unknown, three, truth])?);
        // A lone otherwise branch is its value.
        assert_eq!(piecewise(ctx, &[x, false_, two, true_])?, two);
        Ok(())
    });
}

#[test]
fn no_branch_left_is_undefined_and_odd_arguments_are_refused() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let (one, two) = (integer(ctx, 1), integer(ctx, 2));
        let false_ = relation(ctx, BuiltinFunction::Equal, one, two);
        let error = piecewise(ctx, &[one, false_]).unwrap_err();
        assert!(matches!(error.kind, ErrorKind::Undefined { .. }));
        let error = piecewise(ctx, &[one]).unwrap_err();
        assert!(matches!(error.kind, ErrorKind::InvalidArgument { .. }));
        Ok(())
    });
}

#[test]
fn repeated_conditions_are_dropped_and_adjacent_equal_values_merge() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let (x, truth) = (symbol(ctx, "x"), constant(ctx, BuiltinFunction::True));
        let (one, two) = (integer(ctx, 1), integer(ctx, 2));
        let first = relation(ctx, BuiltinFunction::Greater, x, one);
        let second = relation(ctx, BuiltinFunction::Less, x, integer(ctx, -1));
        let either = ctx.construct_builtin(BuiltinFunction::Or, &[first, second])?;
        assert_eq!(
            piecewise(ctx, &[one, first, two, first, x, truth])?,
            piecewise(ctx, &[one, first, x, truth])?
        );
        assert_eq!(
            piecewise(ctx, &[one, first, one, second, x, truth])?,
            piecewise(ctx, &[one, either, x, truth])?
        );
        // A last branch equal to the otherwise value merges into it.
        assert_eq!(piecewise(ctx, &[two, first, x, second, x, truth])?, {
            piecewise(ctx, &[two, first, x, truth])?
        });
        Ok(())
    });
}

#[test]
fn total_inner_piecewise_values_are_spliced_in_order() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let (x, y, truth) = (
            symbol(ctx, "x"),
            symbol(ctx, "y"),
            constant(ctx, BuiltinFunction::True),
        );
        let (one, two, three) = (integer(ctx, 1), integer(ctx, 2), integer(ctx, 3));
        let c = relation(ctx, BuiltinFunction::Greater, x, one);
        let d = relation(ctx, BuiltinFunction::Greater, y, one);
        let inner = piecewise(ctx, &[one, d, two, truth])?;
        let both = ctx.construct_builtin(BuiltinFunction::And, &[c, d])?;
        assert_eq!(
            piecewise(ctx, &[inner, c, three, truth])?,
            piecewise(ctx, &[one, both, two, c, three, truth])?
        );
        // Not total and not last: splicing would let later branches apply
        // where the inner value is undefined, so it stays.
        let partial = piecewise(ctx, &[one, d])?;
        let kept = piecewise(ctx, &[partial, c, three, truth])?;
        assert_eq!(arguments(ctx, kept, BuiltinFunction::Piecewise)[0], partial);
        // As the otherwise branch it is spliced.
        assert_eq!(
            piecewise(ctx, &[three, c, partial, truth])?,
            piecewise(ctx, &[three, c, one, d])?
        );
        Ok(())
    });
}

#[test]
fn a_nested_test_is_not_evaluated_outside_its_selected_branch() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let x = ctx.slot(0)?;
        let y = ctx.slot(1)?;
        let zero = integer(ctx, 0);
        let one = integer(ctx, 1);
        let minus_one = integer(ctx, -1);
        let (seven, eight, otherwise) = (integer(ctx, 7), integer(ctx, 8), integer(ctx, 3));
        let truth = constant(ctx, BuiltinFunction::True);
        let test = relation(
            ctx,
            BuiltinFunction::Greater,
            ctx.power(y, minus_one)?,
            zero,
        );
        let inner = piecewise(ctx, &[seven, test, eight, truth])?;
        let outer = relation(ctx, BuiltinFunction::Greater, x, zero);
        let f = ctx.lambda(2, piecewise(ctx, &[inner, outer, otherwise, truth])?)?;
        assert_eq!(ctx.apply(f, &[minus_one, zero])?, otherwise);
        assert_eq!(ctx.apply(f, &[one, one])?, seven);
        assert_eq!(ctx.apply(f, &[one, minus_one])?, eight);
        assert!(
            matches!(ctx.apply(f, &[one, zero]), Err(error) if matches!(error.kind, ErrorKind::Undefined { .. }))
        );
        Ok(())
    });
}

#[test]
fn substitution_short_circuits_ordered_boolean_tests_at_a_pole() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let x = ctx.slot(0)?;
        let y = ctx.slot(1)?;
        let zero = integer(ctx, 0);
        let one = integer(ctx, 1);
        let minus_one = integer(ctx, -1);
        let (seven, otherwise) = (integer(ctx, 7), integer(ctx, 3));
        let truth = constant(ctx, BuiltinFunction::True);
        let first = relation(ctx, BuiltinFunction::Greater, x, zero);
        let second = relation(
            ctx,
            BuiltinFunction::Greater,
            ctx.power(y, minus_one)?,
            zero,
        );
        for (operator, stops, reaches, result) in [
            (BuiltinFunction::And, minus_one, one, otherwise),
            (BuiltinFunction::Or, one, minus_one, seven),
            (BuiltinFunction::Implies, minus_one, one, seven),
        ] {
            let test = ctx.construct_builtin(operator, &[first, second])?;
            let f = ctx.lambda(2, piecewise(ctx, &[seven, test, otherwise, truth])?)?;
            assert_eq!(ctx.apply(f, &[stops, zero])?, result);
            assert!(
                matches!(ctx.apply(f, &[reaches, zero]), Err(error) if matches!(error.kind, ErrorKind::Undefined { .. }))
            );
            // Substituting only the pole must preserve the part of the
            // remaining domain where the first operand short-circuits.
            let specialized = ctx.lambda(1, ctx.apply(f, &[ctx.slot(0)?, zero])?)?;
            assert_eq!(ctx.apply(specialized, &[stops])?, result);
            assert!(
                matches!(ctx.apply(specialized, &[reaches]), Err(error) if matches!(error.kind, ErrorKind::Undefined { .. }))
            );
        }
        Ok(())
    });
}

#[test]
fn guards_stay_on_their_branch_unless_every_input_needs_them() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let (x, y, truth) = (
            symbol(ctx, "x"),
            symbol(ctx, "y"),
            constant(ctx, BuiltinFunction::True),
        );
        let zero = integer(ctx, 0);
        let inverse = ctx.power(x, integer(ctx, -1))?;
        let c = relation(ctx, BuiltinFunction::NotEqual, x, zero);
        let x_over_x = ctx.multiply(x, inverse)?;
        assert!(matches!(ctx.view(x_over_x)?, NodeView::Guarded { .. }));
        let built = piecewise(ctx, &[x_over_x, c, zero, truth])?;
        let branches = arguments(ctx, built, BuiltinFunction::Piecewise);
        assert_eq!(branches[0], x_over_x);
        // The first condition is always evaluated: its guard floats out.
        let y_inverse = ctx.power(y, integer(ctx, -1))?;
        let guarded_condition =
            ctx.guarded(c, &[relation(ctx, BuiltinFunction::NotEqual, y, zero)])?;
        let built = piecewise(ctx, &[x, guarded_condition, y_inverse, truth])?;
        assert!(matches!(ctx.view(built)?, NodeView::Guarded { .. }));
        // A guard every value carries floats out.
        let y_over_y = ctx.multiply(y, y_inverse)?;
        let both = ctx.multiply(x_over_x, y_over_y)?;
        let built = piecewise(ctx, &[y_over_y, c, both, truth])?;
        let NodeView::Guarded { value, conditions } = ctx.view(built)? else {
            panic!("expected the common guard outside")
        };
        assert_eq!(
            conditions,
            &[relation(ctx, BuiltinFunction::NotEqual, y, zero)]
        );
        let branches = arguments(ctx, value, BuiltinFunction::Piecewise);
        assert_eq!(branches[0], integer(ctx, 1));
        assert_eq!(branches[2], x_over_x);
        Ok(())
    });
}

#[test]
fn facts_decide_conditions_and_the_whole_has_what_every_branch_has() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let (x, truth) = (symbol(ctx, "x"), constant(ctx, BuiltinFunction::True));
        let (zero, one) = (integer(ctx, 0), integer(ctx, 1));
        // `x + 1 > x`: the difference is the positive number 1.
        let above = relation(ctx, BuiltinFunction::Greater, ctx.add(x, one)?, x);
        assert_eq!(piecewise(ctx, &[x, above, zero, truth])?, x);
        let c = relation(ctx, BuiltinFunction::Equal, x, zero);
        let built = piecewise(ctx, &[integer(ctx, 3), c, integer(ctx, 2), truth])?;
        let facts = ctx.facts(built)?;
        assert!(facts.bits.contains(FactBits::POSITIVE));
        assert!(facts.domain.standard.contains(StandardDomain::INTEGERS));
        let built = piecewise(ctx, &[fraction(ctx, 1, 2), c, zero, truth])?;
        let facts = ctx.facts(built)?;
        assert!(!facts.bits.contains(FactBits::POSITIVE));
        assert!(!facts.domain.standard.contains(StandardDomain::INTEGERS));
        assert!(facts.domain.standard.contains(StandardDomain::RATIONALS));
        let built = piecewise(ctx, &[x, c, zero, truth])?;
        assert!(
            !ctx.facts(built)?
                .domain
                .standard
                .contains(StandardDomain::REALS)
        );
        Ok(())
    });
}

/// The value of an ordered branch list at `x = point`: the first branch
/// whose condition holds, `None` where none does or the value is
/// undefined. Independent of construction.
fn choose(ctx: &Ctx<'_>, branches: &[Expr], x: Expr, point: &Rational) -> Option<Rational> {
    for pair in branches.as_chunks::<2>().0.iter() {
        if holds(ctx, pair[1], x, point)? {
            return value(ctx, pair[0], x, point);
        }
    }
    None
}

fn value(ctx: &Ctx<'_>, e: Expr, x: Expr, point: &Rational) -> Option<Rational> {
    match ctx.view(e).unwrap() {
        NodeView::Call {
            function,
            arguments,
        } if function == BuiltinFunction::Piecewise.id() => choose(ctx, arguments, x, point),
        NodeView::Guarded {
            value: inner,
            conditions,
        } => {
            for &condition in conditions {
                if !holds(ctx, condition, x, point)? {
                    return None;
                }
            }
            value(ctx, inner, x, point)
        }
        _ => super::properties::evaluate(ctx, e, x, point),
    }
}

/// `None` where the condition is undefined.
fn holds(ctx: &Ctx<'_>, condition: Expr, x: Expr, point: &Rational) -> Option<bool> {
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(condition).unwrap()
    else {
        let NodeView::Guarded { value, conditions } = ctx.view(condition).unwrap() else {
            panic!("unexpected condition")
        };
        for &guard in conditions {
            if !holds(ctx, guard, x, point)? {
                return None;
            }
        }
        return holds(ctx, value, x, point);
    };
    let is = |b: BuiltinFunction| function == b.id();
    if is(BuiltinFunction::True) {
        return Some(true);
    }
    if is(BuiltinFunction::And) || is(BuiltinFunction::Or) {
        let all: Option<Vec<bool>> = arguments.iter().map(|&a| holds(ctx, a, x, point)).collect();
        let all = all?;
        return Some(if is(BuiltinFunction::And) {
            all.iter().all(|&b| b)
        } else {
            all.iter().any(|&b| b)
        });
    }
    let left = value(ctx, arguments[0], x, point)?;
    let right = value(ctx, arguments[1], x, point)?;
    Some(if is(BuiltinFunction::Greater) {
        left > right
    } else if is(BuiltinFunction::Less) {
        left < right
    } else if is(BuiltinFunction::Equal) {
        left == right
    } else {
        assert!(is(BuiltinFunction::NotEqual));
        left != right
    })
}

#[test]
#[ignore = "slow: seeded property sweep"]
fn canonicalization_preserves_values_at_sample_points() {
    with_context(|ctx| {
        let mut generator = Generator(0x9ece);
        let x = symbol(ctx, "x");
        let truth = constant(ctx, BuiltinFunction::True);
        let inverse = ctx.power(x, integer(ctx, -1))?;
        let relations = [
            BuiltinFunction::Greater,
            BuiltinFunction::Less,
            BuiltinFunction::Equal,
            BuiltinFunction::NotEqual,
        ];
        let mut checked = 0;
        for _ in 0..200 {
            let random_value = |generator: &mut Generator| -> Result<Expr, Error> {
                let k = integer(ctx, generator.next(5) - 2);
                Ok(match generator.next(4) {
                    0 => k,
                    1 => ctx.add(x, k)?,
                    2 => ctx.multiply(ctx.multiply(x, inverse)?, k)?,
                    _ => x,
                })
            };
            let random_condition = |generator: &mut Generator| -> Expr {
                let builtin = relations[generator.next(4) as usize];
                let left = if generator.next(3) == 0 {
                    integer(ctx, generator.next(3))
                } else {
                    x
                };
                relation(ctx, builtin, left, integer(ctx, generator.next(3) - 1))
            };
            let count = 1 + generator.next(4) as usize;
            let mut raw = Vec::new();
            for _ in 0..count {
                let value = if generator.next(4) == 0 {
                    let inner = [
                        random_value(&mut generator)?,
                        random_condition(&mut generator),
                        random_value(&mut generator)?,
                        if generator.next(2) == 0 {
                            truth
                        } else {
                            random_condition(&mut generator)
                        },
                    ];
                    match piecewise(ctx, &inner) {
                        Ok(built) => built,
                        Err(_) => continue,
                    }
                } else {
                    random_value(&mut generator)?
                };
                raw.push(value);
                raw.push(random_condition(&mut generator));
            }
            if generator.next(2) == 0 {
                raw.push(random_value(&mut generator)?);
                raw.push(truth);
            }
            if raw.is_empty() {
                continue;
            }
            let built = match piecewise(ctx, &raw) {
                Ok(built) => built,
                Err(error) => {
                    // Undefined only when no point chooses a branch.
                    assert!(matches!(error.kind, ErrorKind::Undefined { .. }));
                    for numerator in -6..=6 {
                        let point = Rational::new(
                            Integer::from_i64(numerator),
                            Integer::from_i64(2),
                            ctx.run(),
                        )?;
                        assert_eq!(choose(ctx, &raw, x, &point), None);
                    }
                    continue;
                }
            };
            for numerator in -6..=6 {
                let point = Rational::new(
                    Integer::from_i64(numerator),
                    Integer::from_i64(2),
                    ctx.run(),
                )?;
                assert_eq!(
                    value(ctx, built, x, &point),
                    choose(ctx, &raw, x, &point),
                    "at {numerator}/2"
                );
                checked += 1;
            }
        }
        assert!(checked > 1000);
        Ok(())
    });
}

#[test]
fn lambda_piecewise_does_not_evaluate_a_dead_reciprocal() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let x = ctx.slot(0)?;
        let (zero, two, seven) = (integer(ctx, 0), integer(ctx, 2), integer(ctx, 7));
        let inverse = ctx.power(x, integer(ctx, -1))?;
        let nonzero = relation(ctx, BuiltinFunction::NotEqual, x, zero);
        let truth = constant(ctx, BuiltinFunction::True);
        let f = ctx.lambda(1, piecewise(ctx, &[inverse, nonzero, seven, truth])?)?;
        assert_eq!(ctx.apply(f, &[zero])?, seven);
        assert_eq!(ctx.apply(f, &[two])?, fraction(ctx, 1, 2));
        Ok(())
    });
}

#[test]
fn a_reflexive_condition_does_not_erase_a_pole() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let x = ctx.slot(0)?;
        let (zero, two, seven, nine) = (
            integer(ctx, 0),
            integer(ctx, 2),
            integer(ctx, 7),
            integer(ctx, 9),
        );
        let inverse = ctx.power(x, integer(ctx, -1))?;
        let equal = relation(ctx, BuiltinFunction::Equal, inverse, inverse);
        let truth = constant(ctx, BuiltinFunction::True);
        let f = ctx.lambda(1, piecewise(ctx, &[seven, equal, nine, truth])?)?;
        assert_eq!(ctx.apply(f, &[two])?, seven);
        assert!(matches!(
            ctx.apply(f, &[zero]).unwrap_err().kind,
            ErrorKind::Undefined { .. }
        ));
        Ok(())
    });
}

#[test]
fn a_false_partial_test_only_restricts_the_tail_that_reaches_it() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let (x, s) = (ctx.slot(0)?, ctx.slot(1)?);
        let (zero, one, two, seven, nine) = (
            integer(ctx, 0),
            integer(ctx, 1),
            integer(ctx, 2),
            integer(ctx, 7),
            integer(ctx, 9),
        );
        let first = relation(ctx, BuiltinFunction::Equal, x, one);
        let product = ctx.multiply(x, ctx.add(x, integer(ctx, -1))?)?;
        let second = ctx.guarded(
            relation(ctx, BuiltinFunction::Equal, s, one),
            &[relation(ctx, BuiltinFunction::NotEqual, product, zero)],
        )?;
        let truth = constant(ctx, BuiltinFunction::True);
        let f = ctx.lambda(
            2,
            piecewise(ctx, &[seven, first, two, second, nine, truth])?,
        )?;
        let partial = ctx.lambda(1, ctx.apply(f, &[x, zero])?)?;
        assert_eq!(ctx.apply(partial, &[one])?, seven);
        let reached = ctx.apply(partial, &[two])?;
        match ctx.view(reached)? {
            NodeView::Guarded { value, conditions } => {
                assert_eq!(value, nine);
                for &condition in conditions {
                    assert_eq!(verin_core_functions::decide(ctx, condition)?, Truth::True);
                }
            }
            _ => assert_eq!(reached, nine),
        }
        // The false test is reached here, but its guard does not hold.
        match ctx.apply(partial, &[zero]) {
            Err(error) => assert!(matches!(error.kind, ErrorKind::Undefined { .. })),
            Ok(result) => {
                let NodeView::Guarded { conditions, .. } = ctx.view(result)? else {
                    panic!("the fallback must not be defined when the test has a false guard");
                };
                let decisions = conditions
                    .iter()
                    .map(|&condition| verin_core_functions::decide(ctx, condition))
                    .collect::<Result<Vec<_>, _>>()?;
                assert!(decisions.contains(&Truth::False), "{decisions:?}");
            }
        }
        Ok(())
    });
}
