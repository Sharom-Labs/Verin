//! Claims with transcendental functions, checked with guaranteed boxes
//! through the functions' `"enclosure"` registry property.

use verin_checking::{check_claim, check_step};
use verin_kernel::*;

use super::is_refuted;
use crate::support::*;

fn call(ctx: &Ctx<'_>, function: BuiltinFunction, argument: Expr) -> Expr {
    ctx.construct_builtin(function, &[argument]).unwrap()
}

fn constant(ctx: &Ctx<'_>, name: &str) -> Expr {
    ctx.construct(ctx.registry().function(name).unwrap(), &[])
        .unwrap()
}

fn equal(ctx: &Ctx<'_>, left: Expr, right: Expr) -> Expr {
    relation(ctx, BuiltinFunction::Equal, left, right)
}

/// The counterexample of a refuted claim.
fn counterexample(result: Result<EvidenceLevel, Error>) -> Expr {
    match result {
        Err(Error {
            kind:
                ErrorKind::ClaimRefuted {
                    counterexample: Some(point),
                    ..
                },
            ..
        }) => point,
        other => panic!("expected ClaimRefuted with a counterexample, got {other:?}"),
    }
}

#[test]
fn a_constant_claim_needing_boxes_is_numerically_checked() {
    with_ctx(|ctx| {
        // exp(1/2)² = E: two exp enclosures, never exact.
        let root = call(ctx, BuiltinFunction::Exp, fraction(ctx, 1, 2));
        let square = ctx.power(root, int(ctx, 2))?;
        let claim = equal(ctx, square, constant(ctx, "E"));
        assert_eq!(check_claim(ctx, claim)?, EvidenceLevel::NumericallyChecked);
        Ok(())
    });
}

#[test]
fn a_wrong_constant_claim_is_refuted() {
    with_ctx(|ctx| {
        let root = call(ctx, BuiltinFunction::Exp, fraction(ctx, 1, 2));
        let claim = equal(ctx, root, fraction(ctx, 33, 20));
        assert!(is_refuted(check_claim(ctx, claim)));
        Ok(())
    });
}

#[test]
#[ignore = "slow: 1 to 2 ms of box evaluation in test builds"]
fn identities_hold_at_overlapping_boxes() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let sine = call(ctx, BuiltinFunction::Sin, x);
        let cosine = call(ctx, BuiltinFunction::Cos, x);
        let two = int(ctx, 2);
        let pythagoras = ctx.add(ctx.power(sine, two)?, ctx.power(cosine, two)?)?;
        let claim = equal(ctx, pythagoras, int(ctx, 1));
        assert_eq!(check_claim(ctx, claim)?, EvidenceLevel::NumericallyChecked);
        Ok(())
    });
}

#[test]
fn wrong_identities_are_refuted_with_a_counterexample() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let claim = equal(
            ctx,
            call(ctx, BuiltinFunction::Sin, x),
            call(ctx, BuiltinFunction::Cos, x),
        );
        let point = counterexample(check_claim(ctx, claim));
        // `x = value` for the single symbol.
        let NodeView::Call {
            function,
            arguments,
        } = ctx.view(point)?
        else {
            panic!("a counterexample is a conjunction")
        };
        assert_eq!(function, BuiltinFunction::And.id());
        let NodeView::Call {
            function,
            arguments,
        } = ctx.view(arguments[0])?
        else {
            panic!("a counterexample's term is an equation")
        };
        assert_eq!(function, BuiltinFunction::Equal.id());
        assert_eq!(arguments[0], x);
        Ok(())
    });
}

#[test]
#[ignore = "slow: 1 to 2 ms of box evaluation in test builds"]
fn the_logarithm_of_a_product_is_refuted_off_the_positive_reals() {
    with_ctx(|ctx| {
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        let log = |e| call(ctx, BuiltinFunction::Log, e);
        let claim = equal(ctx, log(ctx.multiply(x, y)?), ctx.add(log(x), log(y))?);
        counterexample(check_claim(ctx, claim));
        // On the positive reals it holds.
        let (a, b) = (
            member(ctx, "a", "PositiveReals"),
            member(ctx, "b", "PositiveReals"),
        );
        let claim = equal(ctx, log(ctx.multiply(a, b)?), ctx.add(log(a), log(b))?);
        assert_eq!(check_claim(ctx, claim)?, EvidenceLevel::NumericallyChecked);
        Ok(())
    });
}

#[test]
fn symbol_free_claims_decided_by_boxes_are_only_numerically_checked() {
    with_ctx(|ctx| {
        let one = int(ctx, 1);
        let sine = call(ctx, BuiltinFunction::Sin, one);
        let cosine = call(ctx, BuiltinFunction::Cos, one);
        let two = int(ctx, 2);
        let sum = ctx.add(ctx.power(sine, two)?, ctx.power(cosine, two)?)?;
        let claim = equal(ctx, sum, one);
        assert_eq!(check_claim(ctx, claim)?, EvidenceLevel::NumericallyChecked);
        let wrong = equal(ctx, sine, cosine);
        assert!(is_refuted(check_claim(ctx, wrong)));
        // Structurally trivial claims stay proved.
        let pi = constant(ctx, "pi");
        assert_eq!(
            check_claim(ctx, equal(ctx, pi, pi))?,
            EvidenceLevel::VerinProved
        );
        Ok(())
    });
}

#[test]
#[ignore = "slow: 1 to 2 ms of box evaluation in test builds"]
fn irrational_powers_are_principal_boxes() {
    with_ctx(|ctx| {
        // Construction already merges 2^(1/2) · 3^(1/2) into 6^(1/2).
        let half = fraction(ctx, 1, 2);
        let root = |n| ctx.power(int(ctx, n), half).unwrap();
        let claim = equal(ctx, ctx.multiply(root(2), root(3))?, root(6));
        assert_eq!(check_claim(ctx, claim)?, EvidenceLevel::VerinProved);
        // (1 + 2^(1/2))^2 = 3 + 2·2^(1/2) needs the boxes.
        let square = ctx.power(ctx.add(int(ctx, 1), root(2))?, int(ctx, 2))?;
        let expanded = ctx.add(int(ctx, 3), ctx.multiply(int(ctx, 2), root(2))?)?;
        let claim = equal(ctx, square, expanded);
        assert_eq!(check_claim(ctx, claim)?, EvidenceLevel::NumericallyChecked);
        // exp(log(x)/2) = x^(1/2), the principal branch, wherever x ≠ 0.
        let x = symbol(ctx, "x");
        let log = call(ctx, BuiltinFunction::Log, x);
        let exp = call(ctx, BuiltinFunction::Exp, ctx.multiply(half, log)?);
        let claim = equal(ctx, exp, ctx.power(x, half)?);
        assert_eq!(check_claim(ctx, claim)?, EvidenceLevel::NumericallyChecked);
        // ... but not its negation.
        let negated = ctx.multiply(int(ctx, -1), ctx.power(x, half)?)?;
        assert!(is_refuted(check_claim(ctx, equal(ctx, exp, negated))));
        Ok(())
    });
}

#[test]
#[ignore = "slow: 1 to 2 ms of box evaluation in test builds"]
fn guards_are_decided_by_boxes() {
    with_ctx(|ctx| {
        let x = member(ctx, "x", "Reals");
        let sine = call(ctx, BuiltinFunction::Sin, x);
        let cosine = call(ctx, BuiltinFunction::Cos, x);
        let step = |output| ConstructionStep {
            function: BuiltinFunction::Sin.id(),
            arguments: vec![x],
            output,
            conditions: Vec::new(),
            assumed: Vec::new(),
            theorems: vec![RuleTheorem("Verin.Rules.keep".into())],
        };
        // cos x < 2 always holds for real x: the guarded output is defined.
        let below = relation(ctx, BuiltinFunction::Less, cosine, int(ctx, 2));
        let holds = step(ctx.guarded(sine, &[below])?);
        assert_eq!(check_step(ctx, &holds)?, EvidenceLevel::NumericallyChecked);
        // cos x = 2 never does: an output undefined where the input is
        // defined refutes the step.
        let never = relation(ctx, BuiltinFunction::Equal, cosine, int(ctx, 2));
        counterexample(check_step(ctx, &step(ctx.guarded(sine, &[never])?)));
        Ok(())
    });
}

#[test]
fn values_of_very_different_sizes_are_ordered() {
    with_ctx(|ctx| {
        let x = member(ctx, "x", "Reals");
        let sine = call(ctx, BuiltinFunction::Sin, x);
        // exp(10^15) has about 1.4·10^15 bits before the point.
        let huge = call(ctx, BuiltinFunction::Exp, int(ctx, 1_000_000_000_000_000));
        let above = relation(ctx, BuiltinFunction::Greater, huge, int(ctx, 3));
        let step = ConstructionStep {
            function: BuiltinFunction::Sin.id(),
            arguments: vec![x],
            output: ctx.guarded(sine, &[above])?,
            conditions: Vec::new(),
            assumed: Vec::new(),
            theorems: vec![RuleTheorem("Verin.Rules.keep".into())],
        };
        assert_eq!(check_step(ctx, &step)?, EvidenceLevel::NumericallyChecked);
        Ok(())
    });
}

#[test]
fn a_box_decided_branch_does_not_prove_an_exact_number() {
    with_ctx(|ctx| {
        let one = int(ctx, 1);
        let two = int(ctx, 2);
        let pi = constant(ctx, "pi");
        let above = relation(ctx, BuiltinFunction::Greater, pi, int(ctx, 3));
        let yes = ctx.construct_builtin(BuiltinFunction::True, &[])?;
        let step = |condition| ConstructionStep {
            function: BuiltinFunction::Piecewise.id(),
            arguments: vec![one, condition, two, yes],
            output: one,
            conditions: vec![],
            assumed: vec![],
            theorems: vec![RuleTheorem("Verin.Rules.keep".into())],
        };
        assert_eq!(
            check_step(ctx, &step(above))?,
            EvidenceLevel::NumericallyChecked
        );
        let exact = relation(ctx, BuiltinFunction::Greater, two, one);
        assert_eq!(check_step(ctx, &step(exact))?, EvidenceLevel::VerinProved);
        Ok(())
    });
}

#[test]
fn an_ordinary_real_enclosure_stays_within_its_allocation_budget() {
    use verin_arithmetic::Dyadic;
    use verin_checking::checkers::{ClosedEvaluation, RealComponent, evaluate_closed};
    use verin_test_support::thread_allocations;

    with_ctx(|ctx| {
        let exp = call(ctx, BuiltinFunction::Exp, fraction(ctx, 5, 4));
        let half = fraction(ctx, 1, 2);
        let root = ctx.power(int(ctx, 5), half)?;
        for (source, name, left, right, budget) in [
            (exp, "exp(5/4)", 3, 4, 0),
            (
                call(ctx, BuiltinFunction::Exp, int(ctx, 2)),
                "exp(2)",
                7,
                8,
                1,
            ),
            (
                ctx.construct_builtin(BuiltinFunction::Sqrt, &[fraction(ctx, 5, 4)])?,
                "sqrt(5/4)",
                1,
                2,
                0,
            ),
            (
                ctx.multiply(fraction(ctx, -1, 4), root)?,
                "-sqrt(5)/4",
                -1,
                0,
                2,
            ),
            (constant(ctx, "pi"), "pi", 3, 4, 0),
            (constant(ctx, "E"), "E", 2, 3, 0),
        ] {
            let before = thread_allocations().allocations;
            let result = evaluate_closed(ctx, source, 61)?;
            let allocated = thread_allocations().allocations - before;
            assert!(
                allocated <= budget,
                "enclosing {name} allocated {allocated} times"
            );
            let ClosedEvaluation::Real(RealComponent::Enclosed(boxed)) = result else {
                panic!("expected a real enclosure of {name}");
            };
            assert!(
                boxed.midpoint().subtract(boxed.radius())?
                    > Dyadic::from_integer(&Integer::from_i64(left))
            );
            assert!(
                boxed.midpoint().add(boxed.radius())?
                    < Dyadic::from_integer(&Integer::from_i64(right))
            );
        }
        Ok(())
    });
}

#[test]
fn a_short_square_root_resolves_near_a_binary_midpoint_without_more_bits() {
    use verin_arithmetic::{Dyadic, Rounding};
    use verin_checking::checkers::{ClosedEvaluation, RealComponent, evaluate_closed};

    with_ctx(|ctx| {
        // The root is just above the midpoint between 1 + 2^-52 and
        // 1 + 2*2^-52. The midpoint itself rounds up (ties to even).
        let numerator = (1i64 << 60) + (3 << 8) + 1;
        let source = call(
            ctx,
            BuiltinFunction::Sqrt,
            fraction(ctx, numerator, 1 << 60),
        );
        let ClosedEvaluation::Real(RealComponent::Enclosed(ball)) =
            evaluate_closed(ctx, source, 61)?
        else {
            panic!("expected a real square root enclosure");
        };
        let expected = Dyadic::from_parts(Integer::from_i64((1 << 51) + 1), -51)?;
        let radicand = Dyadic::from_parts(Integer::from_i64(numerator), -60)?;
        let lower = ball.midpoint().subtract(ball.radius())?;
        let upper = ball.midpoint().add(ball.radius())?;
        assert!(lower.signum() > 0);
        assert!(lower.multiply(&lower, ctx.run())? <= radicand);
        assert!(upper.multiply(&upper, ctx.run())? >= radicand);
        for end in [lower, upper] {
            assert_eq!(end.round(53, Rounding::Nearest)?.0, expected);
        }
        Ok(())
    });
}

#[test]
fn an_ordinary_complex_enclosure_stays_within_its_allocation_budget() {
    use verin_arithmetic::Dyadic;
    use verin_checking::checkers::{ClosedEvaluation, RealComponent, evaluate_closed};
    use verin_test_support::thread_allocations;

    with_ctx(|ctx| {
        let source = call(ctx, BuiltinFunction::Sqrt, fraction(ctx, -5, 4));
        let before = thread_allocations().allocations;
        let result = evaluate_closed(ctx, source, 61)?;
        let allocated = thread_allocations().allocations - before;
        assert!(
            allocated <= 3,
            "enclosing sqrt(-5/4) allocated {allocated} times"
        );
        let ClosedEvaluation::Complex(parts) = result else {
            panic!("expected the principal root on the positive imaginary axis");
        };
        let [real, RealComponent::Enclosed(imaginary)] = parts.as_slice() else {
            panic!("expected an imaginary enclosure");
        };
        assert!(match real {
            RealComponent::Exact(real) => real.is_zero(),
            RealComponent::Enclosed(real) => real.is_exact() && real.midpoint().is_zero(),
        });
        let lower = imaginary.midpoint().subtract(imaginary.radius())?;
        let upper = imaginary.midpoint().add(imaginary.radius())?;
        let norm = Dyadic::from_parts(Integer::from_i64(5), -2)?;
        // Scaling and rotating the positive square root must not widen
        // the single grid step bracketing its imaginary component.
        assert!(upper.subtract(&lower)? <= Dyadic::power_of_two(-61));
        assert!(lower.signum() > 0);
        assert!(lower.multiply(&lower, ctx.run())? <= norm);
        assert!(upper.multiply(&upper, ctx.run())? >= norm);
        Ok(())
    });
}
