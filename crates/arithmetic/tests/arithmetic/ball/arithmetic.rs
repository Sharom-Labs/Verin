//! Ball sums, differences, products, and quotients: the exact result for
//! every chosen point of the inputs lies in the result, and radii never
//! grow with precision.

use cedar_arithmetic::{ArithmeticError, Ball, Dyadic};
use cedar_execution::Run;

use super::{ball, ball_with_points};
use crate::support::{CASES, FEW_CASES, Generator, MANY_CASES, rational, run};

fn check_containment(generator: &mut Generator, run: &Run) {
    let (left, left_points) = ball_with_points(generator, run);
    let (right, right_points) = ball_with_points(generator, run);
    let precision = generator.precision();
    let sum = left.add(&right, precision).unwrap();
    let difference = left.subtract(&right, precision).unwrap();
    let product = left.multiply(&right, precision, run).unwrap();
    let quotient = left.divide(&right, precision, run);
    for x in &left_points {
        for y in &right_points {
            assert!(sum.contains(&x.add(y, run).unwrap()), "sum");
            assert!(
                difference.contains(&x.subtract(y, run).unwrap()),
                "difference"
            );
            assert!(product.contains(&x.multiply(y, run).unwrap()), "product");
            match &quotient {
                Ok(quotient) => {
                    assert!(quotient.contains(&x.divide(y, run).unwrap()), "quotient");
                }
                Err(ArithmeticError::DivisionByZero) => {
                    assert!(right.is_exact() && right.midpoint().is_zero());
                }
                Err(error) => {
                    assert_eq!(*error, ArithmeticError::NotDetermined);
                    assert!(right.contains_zero());
                }
            }
        }
    }
}

#[test]
fn results_contain_the_exact_results() {
    let run = run();
    let mut generator = Generator::new(311);
    for _ in 0..FEW_CASES {
        check_containment(&mut generator, &run);
    }
}

#[test]
#[ignore = "slow: thousands of exact rational checks"]
fn results_contain_the_exact_results_sweep() {
    let run = run();
    let mut generator = Generator::new(312);
    for _ in 0..MANY_CASES / 4 {
        check_containment(&mut generator, &run);
    }
}

fn check_monotone_radius(generator: &mut Generator, run: &Run) {
    let left = Ball::new(generator.dyadic(2, 60), &generator.dyadic(1, 60).abs()).unwrap();
    let right = Ball::new(generator.dyadic(2, 60), &generator.dyadic(1, 60).abs()).unwrap();
    let low = generator.precision();
    let high = low + 1 + generator.below(100);
    let radius = |ball: Result<Ball, ArithmeticError>| ball.map(|ball| ball.radius().clone());
    assert!(radius(left.add(&right, high)).unwrap() <= radius(left.add(&right, low)).unwrap());
    assert!(
        radius(left.multiply(&right, high, run)).unwrap()
            <= radius(left.multiply(&right, low, run)).unwrap()
    );
    if let (Ok(fine), Ok(coarse)) = (
        radius(left.divide(&right, high, run)),
        radius(left.divide(&right, low, run)),
    ) {
        assert!(fine <= coarse);
    }
    let value = generator.rational(2, run);
    assert!(
        Ball::from_rational(&value, high, run).unwrap().radius()
            <= Ball::from_rational(&value, low, run).unwrap().radius()
    );
}

#[test]
fn radii_never_grow_with_precision() {
    let run = run();
    let mut generator = Generator::new(313);
    for _ in 0..CASES / 2 {
        check_monotone_radius(&mut generator, &run);
    }
}

#[test]
fn exact_inputs_give_exact_results_when_representable() {
    let run = run();
    let a = Ball::from_dyadic(Dyadic::ONE);
    let b = ball(3, -2, 0, 0);
    assert!(a.add(&b, 10).unwrap().is_exact());
    assert!(a.multiply(&b, 10, &run).unwrap().is_exact());
    assert!(b.divide(&a, 10, &run).unwrap().is_exact());
    // 1/3 is not representable: a small, nonzero radius.
    let third = a.divide(&ball(3, 0, 0, 0), 53, &run).unwrap();
    assert!(!third.is_exact());
    assert!(third.radius() <= &Dyadic::power_of_two(-53));
    assert!(third.contains(&rational(1, 3)));
}

#[test]
fn division_by_balls_containing_zero_is_not_determined() {
    let run = run();
    let one = Ball::from_dyadic(Dyadic::ONE);
    assert_eq!(
        one.divide(&Ball::from_dyadic(Dyadic::ZERO), 10, &run),
        Err(ArithmeticError::DivisionByZero)
    );
    assert_eq!(
        one.divide(&ball(0, 0, 1, -5), 10, &run),
        Err(ArithmeticError::NotDetermined)
    );
    // Zero on the boundary counts.
    assert_eq!(
        one.divide(&ball(1, 0, 1, 0), 10, &run),
        Err(ArithmeticError::NotDetermined)
    );
    assert!(one.divide(&ball(1, 0, 1, -1), 10, &run).is_ok());
}
