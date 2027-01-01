//! Putting a value in for a bound variable, by application, substitution,
//! or a rule, means the same as binding the variable to the value.
//!
//! `integrate(lambda, n)` and `h(lambda, n)` stand for an integral and a sum
//! over a lambda, whose variables are slots. `for_all`, `exists`, `limit`,
//! `integral`, `solve`, and `ImageSet` bind symbols by name.

mod model;
mod scopes;
mod source;

use verin_kernel::*;
use verin_rewriting::{ReplaceOptions, binder, free_symbols, replace_matching, substitute};

use crate::structure::tuple;
use crate::support::*;
use model::{ASSIGNMENTS, Environment, environment, meaning, number};
use source::{Source, Special, captures};

fn refused(error: &Error) -> bool {
    matches!(error.kind, ErrorKind::InvalidArgument { .. })
        && error.message.contains("rename the bound symbol first")
}

/// What a check does with one seed.
#[derive(Default)]
struct Outcomes {
    done: u32,
    refused: u32,
}

impl Outcomes {
    /// Compares a result with what it should mean. A refusal needs a symbol
    /// that would really be captured, and an undefined result a value that
    /// is undefined for every assignment of the symbols.
    fn check(
        &mut self,
        ctx: &Ctx<'_>,
        result: Result<Expr, Error>,
        expected: impl Fn(&Environment) -> Option<i128>,
        captured: impl Fn() -> bool,
        place: &str,
    ) {
        let environments = ASSIGNMENTS.map(|values| environment(ctx, &values));
        match result {
            Ok(result) => {
                self.done += 1;
                for at in &environments {
                    assert_eq!(number(ctx, result, at), expected(at), "{place}");
                }
            }
            Err(error) if matches!(error.kind, ErrorKind::Undefined { .. }) => {
                for at in &environments {
                    assert_eq!(expected(at), None, "{place}: {error}");
                }
            }
            Err(error) => {
                assert!(refused(&error), "{place}: {error}");
                assert!(captured(), "{place}: needless: {error}");
                self.refused += 1;
            }
        }
    }

    fn assert_varied(&self) {
        let Outcomes { done, refused } = self;
        assert!(*done > 1_500 && *refused > 100, "{done} and {refused}");
    }
}

fn check_application(seeds: std::ops::Range<u64>) -> Outcomes {
    let mut outcomes = Outcomes::default();
    for seed in seeds {
        with_ctx(|ctx| {
            let mut source = Source::new(ctx, seed);
            let body = source.number(1 + (seed % 4) as u32, 2);
            source.guards = false;
            let arguments = [source.number(1, 0), source.number(0, 0)];
            let lambda = ctx.lambda(2, body)?;
            let result = ctx.apply(lambda, &arguments);
            if let Ok(result) = result {
                assert_eq!(binder::instantiate(ctx, lambda, &arguments)?, result);
            }
            let expected = |at: &Environment| {
                let mut inner = at.clone();
                for argument in arguments {
                    inner.slots.push(meaning(ctx, argument, at)?);
                }
                number(ctx, body, &inner)
            };
            let captured = || {
                captures(ctx, body, &|e, depth| match ctx.view(e).unwrap() {
                    NodeView::Slot(slot) => {
                        arguments.get(slot.checked_sub(depth)? as usize).copied()
                    }
                    _ => None,
                })
            };
            outcomes.check(ctx, result, expected, captured, &format!("seed {seed}"));
            Ok(())
        });
    }
    outcomes
}

#[test]
fn applying_a_lambda_means_binding_its_parameters() {
    check_application(0..2);
}

#[test]
#[ignore = "slow: seeded property sweep"]
fn applying_a_lambda_means_binding_its_parameters_sweep() {
    check_application(0..5_000).assert_varied();
}

fn check_replacement(seeds: std::ops::Range<u64>) -> Outcomes {
    let mut outcomes = Outcomes::default();
    for seed in seeds {
        with_ctx(|ctx| {
            let head = symbol(ctx, "F");
            let mut source = Source::new(ctx, seed);
            source.special = Special::Head(head);
            let e = source.number(2 + (seed % 3) as u32, 0);
            source.special = Special::Nothing;
            source.guards = false;
            let lambda = source.lambda(1, 2, 0);
            let rules = rule_set(ctx, &[rule(ctx, head, lambda)]);
            let by_rule = replace_matching(ctx, e, &rules, ReplaceOptions::default());
            // The lambda lands under a binder of `e`, or an argument, where
            // the lambda may have been put in before, under one of its own.
            let captured = || {
                let own = |e, _| (e == head).then_some(lambda);
                captures(ctx, e, &own)
                    || arguments_of(ctx, e, Some(head)).iter().any(|&argument| {
                        let given = tuple(ctx, &[argument]);
                        let given = [given, tuple(ctx, &[argument, lambda])]
                            [usize::from(free_symbols(ctx, argument).unwrap().contains(&head))];
                        captures(ctx, lambda, &|e, depth| match ctx.view(e).unwrap() {
                            NodeView::Slot(slot) => (slot + 1 == depth).then_some(given),
                            _ => None,
                        })
                    })
            };
            // A rule leaves the insides of lambdas alone, so F can remain.
            let by_rule = by_rule.and_then(|e| substitute(ctx, e, &[(head, lambda)]));
            for (way, result) in [
                ("value", substitute(ctx, e, &[(head, lambda)])),
                ("rule", by_rule),
            ] {
                let expected = |at: &Environment| {
                    let mut inner = at.clone();
                    inner.symbols.push((head, meaning(ctx, lambda, at)?));
                    number(ctx, e, &inner)
                };
                outcomes.check(
                    ctx,
                    result,
                    expected,
                    captured,
                    &format!("{way}, seed {seed}"),
                );
            }
            Ok(())
        });
    }
    outcomes
}

#[test]
fn putting_a_lambda_for_a_function_symbol_means_binding_the_symbol() {
    check_replacement(0..1);
}

#[test]
#[ignore = "slow: seeded property sweep"]
fn putting_a_lambda_for_a_function_symbol_means_binding_the_symbol_sweep() {
    check_replacement(0..5_000).assert_varied();
}

#[test]
fn a_condition_on_an_unknown_stays_with_the_equations() {
    with_ctx(|ctx| {
        let [x, ..] = model::symbols(ctx);
        let head = symbol(ctx, "F");
        let (two, unknowns) = (int(ctx, 2), tuple(ctx, &[x]));
        let solve = |equations| call(ctx, "solve", &[equations, unknowns]);
        // The function ignores an argument that may be undefined at some x.
        let argument = call(ctx, "integral", &[x, x]);
        let e = solve(tuple(ctx, &[ctx.apply(head, &[argument])?]));
        let result = substitute(ctx, e, &[(head, ctx.lambda(1, two)?)])?;
        let defined = relation(ctx, BuiltinFunction::Equal, argument, argument);
        let guarded = |condition| ctx.guarded(tuple(ctx, &[two]), &[condition]);
        assert_eq!(result, solve(guarded(defined)?));
        // 2 at each of three points, which are weighted 1, 3, and 5.
        let at = environment(ctx, &ASSIGNMENTS[0]);
        assert_eq!(number(ctx, result, &at), Some(18));
        let nonzero = relation(ctx, BuiltinFunction::NotEqual, x, int(ctx, 0));
        assert_eq!(number(ctx, solve(guarded(nonzero)?), &at), None);
        Ok(())
    });
}

/// Substitutes a number for a symbol that is free in some places and bound
/// in others.
fn check_symbol(seeds: std::ops::Range<u64>) -> Outcomes {
    let mut outcomes = Outcomes::default();
    for seed in seeds {
        with_ctx(|ctx| {
            let mut source = Source::new(ctx, seed);
            let e = source.number(1 + (seed % 4) as u32, 0);
            source.guards = false;
            let value = source.number(seed as u32 % 2, 0);
            let [x, ..] = model::symbols(ctx);
            let result = substitute(ctx, e, &[(x, value)]);
            if let Err(error) = &result
                && error.message.contains("no value at a point")
            {
                return Ok(());
            }
            let expected = |at: &Environment| {
                let mut inner = at.clone();
                inner.symbols.push((x, meaning(ctx, value, at)?));
                number(ctx, e, &inner)
            };
            // The variable of an integral can also meet its new name there.
            let captured = || {
                captures(ctx, e, &|e, _| (e == x).then_some(value))
                    || matches!(ctx.view(value), Ok(NodeView::Symbol(_)))
            };
            outcomes.check(ctx, result, expected, captured, &format!("seed {seed}"));
            Ok(())
        });
    }
    outcomes
}

#[test]
fn substituting_for_a_symbol_means_binding_its_free_occurrences() {
    check_symbol(0..1);
}

#[test]
#[ignore = "slow: seeded property sweep"]
fn substituting_for_a_symbol_means_binding_its_free_occurrences_sweep() {
    check_symbol(0..5_000).assert_varied();
}

/// A rule `f(a, b) → …` applied throughout an expression, against reading
/// `f` as the function the rule defines.
fn check_rule(seeds: std::ops::Range<u64>) -> Outcomes {
    let mut outcomes = Outcomes::default();
    for seed in seeds {
        with_ctx(|ctx| {
            let mut source = Source::new(ctx, seed);
            source.special = Special::Call(2);
            let e = source.number(2 + (seed % 3) as u32, 0);
            let placeholders = [placeholder(ctx, "a"), placeholder_in(ctx, "b", "Integers")];
            let pattern = call(ctx, "f", &placeholders);
            source.special = Special::Placeholders(placeholders.to_vec());
            source.guards = false;
            let becomes = source.number(1 + (seed % 2) as u32, 0);
            // Each placeholder of a rule occurs on both sides.
            let becomes = add(ctx, &[becomes, placeholders[0], placeholders[1]]);
            let rules = rule_set(ctx, &[rule(ctx, pattern, becomes)]);
            let result = replace_matching(ctx, e, &rules, ReplaceOptions::default());
            let definition = Some((placeholders.to_vec(), becomes));
            let defined = |e: Expr| {
                let definition = definition.clone();
                move |at: &Environment| {
                    let mut at = at.clone();
                    at.definition.clone_from(&definition);
                    number(ctx, e, &at)
                }
            };
            let expected = defined(e);
            match result {
                Ok(result) => {
                    outcomes.done += u32::from(result != e);
                    let found = defined(result);
                    for values in ASSIGNMENTS {
                        let at = environment(ctx, &values);
                        assert_eq!(found(&at), expected(&at), "seed {seed}");
                    }
                }
                result => {
                    let captured = || {
                        let any = |e: Expr, _| {
                            let NodeView::Call {
                                function,
                                arguments,
                            } = ctx.view(e).unwrap()
                            else {
                                return None;
                            };
                            (Some(function) == ctx.registry().function("f"))
                                .then(|| tuple(ctx, arguments))
                        };
                        // A symbol of the rule under a binder of `e`, or of
                        // an argument under a binder of the rule.
                        captures(ctx, e, &|part, depth| any(part, depth).map(|_| becomes))
                            || arguments_of(ctx, e, None).iter().any(|&argument| {
                                captures(ctx, becomes, &|part, _| {
                                    placeholders.contains(&part).then_some(argument)
                                })
                            })
                    };
                    outcomes.check(ctx, result, expected, captured, &format!("seed {seed}"));
                }
            }
            Ok(())
        });
    }
    outcomes
}

/// Every argument of a call of `f`, or of `head` where one is given, in `e`.
fn arguments_of(ctx: &Ctx<'_>, e: Expr, head: Option<Expr>) -> Vec<Expr> {
    let f = ctx.registry().function("f");
    let (mut found, mut stack) = (Vec::new(), vec![e]);
    while let Some(e) = stack.pop() {
        match ctx.view(e).unwrap() {
            NodeView::Call {
                function,
                arguments,
            } => {
                if Some(function) == f {
                    found.extend_from_slice(arguments);
                }
                stack.extend_from_slice(arguments);
            }
            NodeView::Guarded { value, conditions } => {
                stack.push(value);
                stack.extend_from_slice(conditions);
            }
            NodeView::Apply {
                head: applied,
                arguments,
            } => {
                if Some(applied) == head {
                    found.extend_from_slice(arguments);
                }
                stack.extend_from_slice(arguments);
            }
            NodeView::Lambda { body, .. } => stack.push(body),
            _ => {}
        }
    }
    found
}

#[test]
fn a_rule_for_a_call_means_defining_the_function() {
    check_rule(0..1);
}

#[test]
#[ignore = "slow: seeded property sweep"]
fn a_rule_for_a_call_means_defining_the_function_sweep() {
    let Outcomes { done, refused } = check_rule(0..8_000);
    assert!(done > 500 && refused > 100, "{done} and {refused}");
}

/// `for_all(x, x + y = 0)`.
fn quantified(ctx: &Ctx<'_>, bound: &str, other: Expr) -> Expr {
    let bound = symbol(ctx, bound);
    let body = relation(
        ctx,
        BuiltinFunction::Equal,
        add(ctx, &[bound, other]),
        int(ctx, 0),
    );
    ctx.construct_builtin(BuiltinFunction::ForAll, &[bound, body])
        .unwrap()
}

#[test]
fn a_rule_does_not_reach_or_capture_a_bound_symbol() {
    with_ctx(|ctx| {
        let (x, y, z) = (symbol(ctx, "x"), symbol(ctx, "y"), symbol(ctx, "z"));
        let e = quantified(ctx, "x", y);
        let replace = |from, to| {
            let rules = rule_set(ctx, &[rule(ctx, from, to)]);
            replace_matching(ctx, e, &rules, ReplaceOptions::default())
        };
        assert!(refused(&replace(y, x).unwrap_err()));
        assert_eq!(replace(x, y)?, e);
        assert_eq!(replace(y, z)?, quantified(ctx, "x", z));
        // The rule mentions x, but not where it is put under for_all.
        let f = call(ctx, "f", &[x]);
        assert_eq!(replace(y, z)?, quantified(ctx, "x", z));
        assert_eq!(replace(f, y)?, e);
        Ok(())
    });
}

#[test]
fn a_binding_keeps_its_meaning_under_the_binders_of_the_rule() {
    with_ctx(|ctx| {
        let (x, y, a) = (symbol(ctx, "x"), symbol(ctx, "y"), placeholder(ctx, "a"));
        let pass = |e, from, to| {
            let rules = rule_set(ctx, &[rule(ctx, from, to)]);
            replace_matching(ctx, e, &rules, ReplaceOptions::default())
        };
        // f(a) → integrate((t ↦ a·t), 1), where a is a slot from outside.
        let becomes = |a| {
            let body = multiply(ctx, &[a, ctx.slot(0).unwrap()]);
            call(
                ctx,
                "integrate",
                &[ctx.lambda(1, body).unwrap(), int(ctx, 1)],
            )
        };
        let inside = pass(
            call(ctx, "f", &[ctx.slot(0)?]),
            call(ctx, "f", &[a]),
            becomes(a),
        )?;
        assert_eq!(inside, becomes(ctx.slot(1)?));
        // f(a) → for_all(x, x + a = 0) captures only a binding about x.
        let under = quantified(ctx, "x", a);
        let f = |e| call(ctx, "f", &[e]);
        assert_eq!(pass(f(y), f(a), under)?, quantified(ctx, "x", y));
        assert!(refused(&pass(f(x), f(a), under).unwrap_err()));
        // What was matched under a quantifier may go under it again.
        let doubled = quantified(ctx, "x", multiply(ctx, &[int(ctx, 2), a]));
        let expected = quantified(ctx, "x", multiply(ctx, &[int(ctx, 2), f(x)]));
        assert_eq!(pass(quantified(ctx, "x", f(x)), under, doubled)?, expected);
        Ok(())
    });
}

#[test]
fn abstracting_a_symbol_reaches_an_anonymous_operator() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        // h ↦ (s ↦ x·h(s))
        let formula = |x| {
            let applied = ctx.apply(ctx.slot(1)?, &[ctx.slot(0)?])?;
            let body = ctx.lambda(1, multiply(ctx, &[x, applied]))?;
            ctx.build_operator(None, ctx.lambda(1, body)?)
        };
        let lambda = binder::abstract_body(ctx, formula(x)?, &[x])?;
        assert_eq!(ctx.apply(lambda, &[int(ctx, 3)])?, formula(int(ctx, 3))?);
        Ok(())
    });
}
