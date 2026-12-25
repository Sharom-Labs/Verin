//! Putting a value in for a bound variable, by application, substitution,
//! or a rule, means the same as binding the variable to the value.
//!
//! `integrate(lambda, n)` and `h(lambda, n)` stand for an integral and a sum:
//! calls over a lambda, whose variables are slots. `for_all` and `exists`
//! bind symbols by name. The generator uses the same few names inside and
//! outside of binders.

use verin_kernel::*;
use verin_rewriting::{ReplaceOptions, binder, free_symbols, replace_matching, substitute};

use crate::support::*;

const NAMES: &[&str] = &["x", "y", "z"];

/// A value in the finite model the expressions are read in.
#[derive(Clone)]
enum Meaning {
    Number(i128),
    /// A lambda's body and where it was written.
    Function(Expr, Environment),
}

impl Meaning {
    fn number(&self) -> i128 {
        match self {
            Meaning::Number(n) => *n,
            Meaning::Function(..) => panic!("a function where a number belongs"),
        }
    }

    fn at(&self, ctx: &Ctx<'_>, arguments: &[Meaning]) -> i128 {
        let Meaning::Function(body, written) = self else {
            panic!("a number was applied")
        };
        let mut inner = written.clone();
        inner.slots.splice(0..0, arguments.iter().cloned());
        meaning(ctx, *body, &inner).number()
    }
}

#[derive(Clone, Default)]
struct Environment {
    symbols: Vec<(Expr, Meaning)>,
    /// Innermost binder first, as slots count.
    slots: Vec<Meaning>,
}

/// Reads `e`: quantifiers range over 0, 1, 2, sums and integrals over a few
/// weighted points, and a condition is 0 or 1.
fn meaning(ctx: &Ctx<'_>, e: Expr, at: &Environment) -> Meaning {
    let number = |e: Expr| meaning(ctx, e, at).number();
    Meaning::Number(match ctx.view(e).unwrap() {
        NodeView::Integer(n) => i128::from(n.to_i64().unwrap()),
        NodeView::Symbol(_) => {
            let bound = at.symbols.iter().rev().find(|(symbol, _)| *symbol == e);
            return bound.expect("every symbol has a value").1.clone();
        }
        NodeView::Slot(slot) => return at.slots[slot as usize].clone(),
        NodeView::Lambda { body, .. } => return Meaning::Function(body, at.clone()),
        NodeView::Apply { head, arguments } => {
            let arguments: Vec<Meaning> = arguments.iter().map(|&a| meaning(ctx, a, at)).collect();
            meaning(ctx, head, at).at(ctx, &arguments)
        }
        NodeView::Call {
            function,
            arguments,
        } => {
            let is = |builtin: BuiltinFunction| function == builtin.id();
            let name = |name| ctx.registry().function(name) == Some(function);
            if is(BuiltinFunction::Add) {
                arguments.iter().map(|&a| number(a)).sum()
            } else if is(BuiltinFunction::Multiply) {
                arguments.iter().map(|&a| number(a)).product()
            } else if is(BuiltinFunction::Power) {
                number(arguments[0]).pow(u32::try_from(number(arguments[1])).unwrap())
            } else if is(BuiltinFunction::Equal) {
                i128::from(number(arguments[0]) == number(arguments[1]))
            } else if is(BuiltinFunction::NotEqual) {
                i128::from(number(arguments[0]) != number(arguments[1]))
            } else if is(BuiltinFunction::Not) {
                1 - number(arguments[0])
            } else if is(BuiltinFunction::And) {
                i128::from(arguments.iter().all(|&a| number(a) == 1))
            } else if is(BuiltinFunction::Or) {
                i128::from(arguments.iter().any(|&a| number(a) == 1))
            } else if is(BuiltinFunction::True) {
                1
            } else if is(BuiltinFunction::False) {
                0
            } else if is(BuiltinFunction::ForAll) || is(BuiltinFunction::Exists) {
                let holds = |value: i128| {
                    let mut inner = at.clone();
                    inner.symbols.push((arguments[0], Meaning::Number(value)));
                    meaning(ctx, arguments[1], &inner).number() == 1
                };
                i128::from(if is(BuiltinFunction::ForAll) {
                    (0..3).all(holds)
                } else {
                    (0..3).any(holds)
                })
            } else if is(BuiltinFunction::Piecewise) {
                let branch = arguments.chunks(2).find(|branch| number(branch[1]) == 1);
                number(branch.expect("the last branch is always taken")[0])
            } else if name("integrate") || name("h") {
                let body = meaning(ctx, arguments[0], at);
                let NodeView::Lambda { arity, .. } = ctx.view(arguments[0]).unwrap() else {
                    panic!("no lambda to add up")
                };
                let weight = if name("h") { 1 } else { 2 };
                let total: i128 = tuples(arity as usize)
                    .iter()
                    .enumerate()
                    .map(|(i, point)| (1 + weight * i as i128) * body.at(ctx, point))
                    .sum();
                total + 5 * number(arguments[1])
            } else {
                panic!(
                    "no meaning for {:?}",
                    ctx.registry()
                        .function_descriptor(function)
                        .map(|d| &d.name)
                )
            }
        }
        view => panic!("no meaning for {view:?}"),
    })
}

/// Every tuple over 0, 1, 2.
fn tuples(length: usize) -> Vec<Vec<Meaning>> {
    (0..length).fold(vec![Vec::new()], |shorter, _| {
        shorter
            .iter()
            .flat_map(|tuple| {
                (0..3).map(move |last| {
                    let mut tuple = tuple.clone();
                    tuple.push(Meaning::Number(last));
                    tuple
                })
            })
            .collect()
    })
}

/// Builds random numbers and conditions under `slots` enclosing parameters.
/// `head`, when given, is applied to one argument here and there.
struct Source<'c, 'w> {
    ctx: &'c Ctx<'w>,
    generator: Generator,
    head: Option<Expr>,
}

impl Source<'_, '_> {
    fn number(&mut self, size: u32, slots: u32) -> Expr {
        let ctx = self.ctx;
        if size == 0 {
            return match self.generator.below(5) {
                0 => int(ctx, self.generator.below(3) as i64),
                1 | 2 if slots > 0 => {
                    let slot = self.generator.below(u64::from(slots));
                    ctx.slot(slot as u32).unwrap()
                }
                _ => symbol(ctx, NAMES[self.generator.below(3) as usize]),
            };
        }
        match self.generator.below(7) {
            0 | 1 => add(ctx, &[self.number(size - 1, slots), self.number(0, slots)]),
            2 => multiply(ctx, &[self.number(size - 1, slots), self.number(0, slots)]),
            3 | 4 => {
                let arity = 1 + self.generator.below(2) as u32;
                let name = ["integrate", "h"][self.generator.below(2) as usize];
                let body = self.lambda(arity, size - 1, slots);
                call(ctx, name, &[body, self.number(0, slots)])
            }
            5 => {
                let truth = ctx.construct_builtin(BuiltinFunction::True, &[]).unwrap();
                let branches = [
                    self.number(0, slots),
                    self.condition(size - 1, slots),
                    self.number(size - 1, slots),
                    truth,
                ];
                ctx.construct_builtin(BuiltinFunction::Piecewise, &branches)
                    .unwrap()
            }
            _ => match self.head {
                Some(head) => ctx.apply(head, &[self.number(size - 1, slots)]).unwrap(),
                None => self.number(size - 1, slots),
            },
        }
    }

    fn condition(&mut self, size: u32, slots: u32) -> Expr {
        let ctx = self.ctx;
        if size == 0 || self.generator.below(3) == 0 {
            let mut sides = [self.number(size, slots), self.number(0, slots)];
            if let Some(head) = self.head {
                sides[1] = ctx.apply(head, &sides[1..]).unwrap();
            }
            return relation(ctx, BuiltinFunction::Equal, sides[0], sides[1]);
        }
        let quantifier = [BuiltinFunction::ForAll, BuiltinFunction::Exists];
        let quantifier = quantifier[self.generator.below(2) as usize];
        let bound = symbol(ctx, NAMES[self.generator.below(3) as usize]);
        let body = self.condition(size - 1, slots);
        ctx.construct_builtin(quantifier, &[bound, body]).unwrap()
    }

    fn lambda(&mut self, arity: u32, size: u32, slots: u32) -> Expr {
        let body = self.number(size, slots + arity);
        self.ctx.lambda(arity, body).unwrap()
    }
}

fn refused(error: &Error) -> bool {
    matches!(error.kind, ErrorKind::InvalidArgument { .. })
        && error.message.contains("rename the bound symbol first")
}

/// Whether `value` mentions a symbol some quantifier in `e` binds.
fn may_capture(ctx: &Ctx<'_>, e: Expr, value: Expr) -> bool {
    let free = free_symbols(ctx, value).unwrap();
    let mut stack = vec![e];
    while let Some(e) = stack.pop() {
        match ctx.view(e).unwrap() {
            NodeView::Call {
                function,
                arguments,
            } => {
                let quantifiers = [BuiltinFunction::ForAll.id(), BuiltinFunction::Exists.id()];
                if quantifiers.contains(&function) && free.contains(&arguments[0]) {
                    return true;
                }
                stack.extend_from_slice(arguments);
            }
            NodeView::Apply { head, arguments } => {
                stack.push(head);
                stack.extend_from_slice(arguments);
            }
            NodeView::Lambda { body, .. } => stack.push(body),
            _ => {}
        }
    }
    false
}

fn environment(ctx: &Ctx<'_>) -> Environment {
    Environment {
        symbols: NAMES
            .iter()
            .zip([1, 0, 2])
            .map(|(name, value)| (symbol(ctx, name), Meaning::Number(value)))
            .collect(),
        slots: Vec::new(),
    }
}

fn check_application(seeds: std::ops::Range<u64>) -> (u32, u32) {
    let (mut applied, mut captures) = (0, 0);
    for seed in seeds {
        with_ctx(|ctx| {
            let mut source = Source {
                ctx,
                generator: Generator::new(seed),
                head: None,
            };
            let size = 1 + (seed % 4) as u32;
            let body = source.number(size, 2);
            let arguments = [source.number(1, 0), source.number(0, 0)];
            let at = environment(ctx);
            let mut inner = at.clone();
            inner.slots = arguments.map(|a| meaning(ctx, a, &at)).to_vec();
            let lambda = ctx.lambda(2, body)?;
            match ctx.apply(lambda, &arguments) {
                Ok(result) => {
                    applied += 1;
                    assert_eq!(binder::instantiate(ctx, lambda, &arguments)?, result);
                    assert_eq!(
                        meaning(ctx, result, &at).number(),
                        meaning(ctx, body, &inner).number(),
                        "seed {seed}"
                    );
                }
                Err(error) => {
                    assert!(refused(&error), "seed {seed}: {error}");
                    assert!(arguments.iter().any(|&a| may_capture(ctx, body, a)));
                    captures += 1;
                }
            }
            Ok(())
        });
    }
    (applied, captures)
}

#[test]
fn applying_a_lambda_means_binding_its_parameters() {
    check_application(0..4);
}

#[test]
#[ignore = "slow: seeded property sweep"]
fn applying_a_lambda_means_binding_its_parameters_sweep() {
    let (done, refused) = check_application(0..3_000);
    assert!(done > 1_500 && refused > 0, "{done} and {refused}");
}

fn check_replacement(seeds: std::ops::Range<u64>) -> (u32, u32) {
    let (mut replaced, mut captures) = (0, 0);
    for seed in seeds {
        with_ctx(|ctx| {
            let head = symbol(ctx, "F");
            let mut source = Source {
                ctx,
                generator: Generator::new(seed),
                head: Some(head),
            };
            let e = source.number(2 + (seed % 3) as u32, 0);
            source.head = None;
            let lambda = source.lambda(1, 2, 0);
            let at = environment(ctx);
            let mut bound = at.clone();
            bound.symbols.push((head, meaning(ctx, lambda, &at)));
            let rules = rule_set(ctx, &[rule(ctx, head, lambda)]);
            let by_rule = replace_matching(ctx, e, &rules, ReplaceOptions::default());
            // A rule leaves the insides of lambdas alone, so F can remain.
            for result in [substitute(ctx, e, &[(head, lambda)]), by_rule] {
                match result {
                    Ok(result) => {
                        replaced += 1;
                        assert_eq!(
                            meaning(ctx, result, &bound).number(),
                            meaning(ctx, e, &bound).number(),
                            "seed {seed}"
                        );
                    }
                    Err(error) => {
                        assert!(refused(&error), "seed {seed}: {error}");
                        captures += 1;
                    }
                }
            }
            Ok(())
        });
    }
    (replaced, captures)
}

#[test]
fn putting_a_lambda_for_a_function_symbol_means_binding_the_symbol() {
    check_replacement(0..4);
}

#[test]
#[ignore = "slow: seeded property sweep"]
fn putting_a_lambda_for_a_function_symbol_means_binding_the_symbol_sweep() {
    let (done, refused) = check_replacement(0..3_000);
    assert!(done > 1_500 && refused > 0, "{done} and {refused}");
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
