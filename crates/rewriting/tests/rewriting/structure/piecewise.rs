use verin_kernel::*;
use verin_rewriting::{is_complete, substitute, substitute_exact};

use super::divide;
use crate::support::*;

fn truth(ctx: &Ctx<'_>) -> Expr {
    ctx.construct_builtin(BuiltinFunction::True, &[]).unwrap()
}
fn piecewise(ctx: &Ctx<'_>, arguments: &[Expr]) -> Result<Expr, Error> {
    ctx.construct_builtin(BuiltinFunction::Piecewise, arguments)
}

#[test]
fn a_decided_condition_selects_its_branch_without_building_the_others() {
    with_ctx(|ctx| {
        let (x, zero) = (symbol(ctx, "x"), int(ctx, 0));
        let inverse = divide(ctx, int(ctx, 1), x);
        let nonzero = relation(ctx, BuiltinFunction::NotEqual, x, zero);
        let e = piecewise(ctx, &[inverse, nonzero, int(ctx, 5), truth(ctx)])?;
        assert_eq!(substitute(ctx, e, &[(x, zero)])?, int(ctx, 5));
        assert_eq!(
            substitute(ctx, e, &[(x, int(ctx, 2))])?,
            divide(ctx, int(ctx, 1), int(ctx, 2))
        );
        Ok(())
    });
}

#[test]
fn an_undefined_value_leaves_its_inputs_without_a_branch() {
    with_ctx(|ctx| {
        let (x, y, zero) = (symbol(ctx, "x"), symbol(ctx, "y"), int(ctx, 0));
        let inverse = divide(ctx, int(ctx, 1), x);
        let positive = relation(ctx, BuiltinFunction::Greater, y, zero);
        let e = piecewise(ctx, &[inverse, positive, zero, truth(ctx)])?;
        let not_positive = ctx.construct_builtin(BuiltinFunction::Not, &[positive])?;
        assert_eq!(
            substitute(ctx, e, &[(x, zero)])?,
            piecewise(ctx, &[zero, not_positive])?
        );
        // An undefined first condition: every input reaches it.
        let condition = relation(ctx, BuiltinFunction::Greater, inverse, zero);
        let e = piecewise(ctx, &[int(ctx, 1), condition, int(ctx, 2), truth(ctx)])?;
        let error = substitute(ctx, e, &[(x, zero)]).unwrap_err();
        assert!(matches!(error.kind, ErrorKind::Undefined { .. }));
        // No branch chosen anywhere: undefined.
        let e = piecewise(ctx, &[y, positive])?;
        let error = substitute(ctx, e, &[(y, int(ctx, -1))]).unwrap_err();
        assert!(matches!(error.kind, ErrorKind::Undefined { .. }));
        Ok(())
    });
}

#[test]
fn ordered_piecewise_substitution_matches_only_original_tests() {
    with_ctx(|ctx| {
        use BuiltinFunction as F;
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        let zero = int(ctx, 0);
        let first = relation(ctx, F::Greater, x, zero);
        let second = relation(ctx, F::Greater, divide(ctx, int(ctx, 1), y), zero);
        let both = ctx.construct_builtin(F::And, &[first, second])?;
        let e = piecewise(ctx, &[int(ctx, 7), both, int(ctx, 3), truth(ctx)])?;
        // A direct replacement wins over rebuilding subexpressions at a pole.
        assert_eq!(
            substitute_exact(ctx, e, &[(both, truth(ctx)), (y, zero)])?,
            int(ctx, 7)
        );
        // The negation needed internally for an ordered conjunction is not
        // an input subexpression and must not match an exact replacement.
        let negated = ctx.construct_builtin(F::Not, &[first])?;
        assert_eq!(
            substitute_exact(
                ctx,
                e,
                &[
                    (negated, ctx.construct_builtin(F::False, &[])?),
                    (x, int(ctx, -1)),
                    (y, zero)
                ]
            )?,
            int(ctx, 3)
        );
        Ok(())
    });
}

#[test]
fn an_ordered_test_still_short_circuits_behind_a_guard() {
    with_ctx(|ctx| {
        use BuiltinFunction as F;
        let (x, y, z) = (symbol(ctx, "x"), symbol(ctx, "y"), symbol(ctx, "z"));
        let (zero, one, minus_one) = (int(ctx, 0), int(ctx, 1), int(ctx, -1));
        let first = relation(ctx, F::Greater, x, zero);
        let second = relation(ctx, F::Greater, divide(ctx, one, y), zero);
        let both = ctx.construct_builtin(F::And, &[first, second])?;
        let test = ctx.guarded(both, &[relation(ctx, F::Greater, z, zero)])?;
        let e = piecewise(
            ctx,
            &[
                int(ctx, 11),
                relation(ctx, F::Equal, z, zero),
                int(ctx, 7),
                test,
                int(ctx, 3),
                truth(ctx),
            ],
        )?;
        let at = |x_value, z_value| substitute(ctx, e, &[(x, x_value), (y, zero), (z, z_value)]);
        assert_eq!(at(minus_one, zero)?, int(ctx, 11));
        assert_eq!(at(minus_one, one)?, int(ctx, 3));
        for (x_value, z_value) in [(one, one), (minus_one, minus_one)] {
            assert!(
                matches!(at(x_value, z_value), Err(error) if matches!(error.kind, ErrorKind::Undefined { .. }))
            );
        }
        Ok(())
    });
}

struct Generator(u64);
impl Generator {
    fn below(&mut self, bound: u64) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (self.0 >> 33) % bound
    }
}

/// Decides a relation between exact numbers, independently of
/// construction.
fn decide(ctx: &Ctx<'_>, condition: Expr) -> Option<bool> {
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(condition).ok()?
    else {
        return None;
    };
    if function == BuiltinFunction::True.id() {
        return Some(true);
    }
    let number = |e: Expr| match ctx.view(e).ok()? {
        NodeView::Integer(value) => Some(Rational::from_integer(value.clone())),
        NodeView::Rational(value) => Some(value.clone()),
        _ => None,
    };
    let (left, right) = (number(arguments[0])?, number(arguments[1])?);
    let is = |b: BuiltinFunction| function == b.id();
    Some(if is(BuiltinFunction::Greater) {
        left > right
    } else if is(BuiltinFunction::Equal) {
        left == right
    } else {
        left != right
    })
}

#[test]
#[ignore = "slow: seeded property sweep"]
fn branch_selection_under_substitution_agrees_with_the_chosen_branch() {
    with_ctx(|ctx| {
        let mut generator = Generator(0x5eed);
        let x = symbol(ctx, "x");
        let relations = [
            BuiltinFunction::Greater,
            BuiltinFunction::Equal,
            BuiltinFunction::NotEqual,
        ];
        let mut compared = 0;
        for _ in 0..300 {
            let mut arguments = Vec::new();
            for _ in 0..generator.below(4) + 1 {
                let k = int(ctx, generator.below(5) as i64 - 2);
                let value = match generator.below(3) {
                    0 => k,
                    1 => divide(ctx, int(ctx, 1), add(ctx, &[x, k])),
                    _ => multiply(ctx, &[k, x]),
                };
                let relation_kind = relations[generator.below(3) as usize];
                let bound = int(ctx, generator.below(5) as i64 - 2);
                arguments.extend([value, relation(ctx, relation_kind, x, bound)]);
            }
            if generator.below(2) == 0 {
                arguments.extend([int(ctx, 7), truth(ctx)]);
            }
            let Ok(e) = piecewise(ctx, &arguments) else {
                continue;
            };
            for point in -3..=3 {
                let value = int(ctx, point);
                // The first branch whose condition holds at the point.
                let mut expected = None;
                for pair in arguments.as_chunks::<2>().0.iter() {
                    let condition = substitute(ctx, pair[1], &[(x, value)])?;
                    if decide(ctx, condition).unwrap() {
                        expected = Some(substitute(ctx, pair[0], &[(x, value)]));
                        break;
                    }
                }
                let actual = substitute(ctx, e, &[(x, value)]);
                match expected {
                    Some(Ok(expected)) => assert_eq!(actual?, expected),
                    // Undefined value, or no branch: undefined.
                    _ => assert!(matches!(
                        actual.unwrap_err().kind,
                        ErrorKind::Undefined { .. }
                    )),
                }
                compared += 1;
            }
        }
        assert!(compared > 1000);
        Ok(())
    });
}

#[test]
fn an_answer_is_complete_unless_some_branch_is_an_unevaluated_operation() {
    with_ctx(|ctx| {
        let (x, n) = (symbol(ctx, "x"), symbol(ctx, "n"));
        let minus_one = int(ctx, -1);
        let unsolved = call(ctx, "unsolved", &[x, n]);
        let solved = power(ctx, x, add(ctx, &[n, int(ctx, 1)]));
        let general = relation(ctx, BuiltinFunction::NotEqual, n, minus_one);
        let partial = piecewise(ctx, &[solved, general, unsolved, truth(ctx)])?;
        assert!(!is_complete(ctx, partial)?);
        assert!(is_complete(ctx, solved)?);
        // Substitution that chooses the solved branch completes it.
        assert!(is_complete(
            ctx,
            substitute(ctx, partial, &[(n, int(ctx, 2))])?
        )?);
        assert!(!is_complete(
            ctx,
            substitute(ctx, partial, &[(n, minus_one)])?
        )?);
        // Anywhere inside, not only in a branch.
        assert!(!is_complete(ctx, add(ctx, &[unsolved, int(ctx, 1)]))?);
        Ok(())
    });
}

#[test]
#[ignore = "slow: seeded property sweep"]
fn arithmetic_with_piecewise_values_agrees_pointwise() {
    with_ctx(|ctx| {
        let mut generator = Generator(0xa11);
        let x = symbol(ctx, "x");
        let mut compared = 0;
        let random_piecewise = |generator: &mut Generator| -> Result<Expr, Error> {
            let mut arguments = Vec::new();
            for _ in 0..generator.below(3) + 1 {
                let k = int(ctx, generator.below(7) as i64 - 3);
                let value = if generator.below(2) == 0 {
                    k
                } else {
                    add(ctx, &[x, k])
                };
                let bound = int(ctx, generator.below(5) as i64 - 2);
                arguments.extend([value, relation(ctx, BuiltinFunction::Greater, x, bound)]);
            }
            arguments.extend([int(ctx, generator.below(5) as i64), truth(ctx)]);
            piecewise(ctx, &arguments)
        };
        for _ in 0..100 {
            let (p, q) = (
                random_piecewise(&mut generator)?,
                random_piecewise(&mut generator)?,
            );
            let sum = add(ctx, &[p, q]);
            let product = multiply(ctx, &[p, q]);
            let power_of = power(ctx, p, int(ctx, 2));
            for point in -3..=3 {
                let at = |e: Expr| substitute(ctx, e, &[(x, int(ctx, point))]);
                let (pv, qv) = (at(p)?, at(q)?);
                assert_eq!(at(sum)?, add(ctx, &[pv, qv]));
                assert_eq!(at(product)?, multiply(ctx, &[pv, qv]));
                assert_eq!(at(power_of)?, power(ctx, pv, int(ctx, 2)));
                compared += 1;
            }
        }
        assert!(compared >= 700);
        Ok(())
    });
}
