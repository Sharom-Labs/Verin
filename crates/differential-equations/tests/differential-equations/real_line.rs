use verin_differential_equations::initial_data::PointValue;
use verin_differential_equations::real_line::autonomous::{Behavior, Fate};
use verin_differential_equations::real_line::existence::verify_rectangle;
use verin_differential_equations::real_line::sturm_liouville::{
    BoundaryCondition, Irregularity, Problem, Regular,
};
use verin_differential_equations::real_line::{
    End, Existence, Interval, RationalFunction, existence,
};
use verin_polynomials::RationalPolynomial;

use crate::engine::{Ctx, Rational};
use crate::support::{equation, parse, with_ctx, with_solver};

fn rational(numerator: i128, denominator: i128) -> Rational {
    Rational::from_i128_ratio(numerator, denominator).unwrap()
}

fn at(ctx: &Ctx<'_>, left: &str, x: &str, values: &[&str]) -> Existence {
    let equation = equation(ctx, left);
    let data: Vec<PointValue> = values
        .iter()
        .enumerate()
        .map(|(order, value)| PointValue {
            order,
            at: parse(ctx, x),
            value: parse(ctx, value),
        })
        .collect();
    with_solver(ctx, |solver| existence(solver, &equation, &data)).unwrap()
}

#[test]
#[ignore = "slow: three problems"]
fn a_linear_equation_reaches_to_the_next_singular_point() {
    with_ctx(|ctx| {
        let found = at(ctx, "(x^2 - 2)*p + y", "0", &["1"]).interval.unwrap();
        for end in [&found.lower, &found.upper] {
            assert!(matches!(end, End::Root { .. }));
        }
        let found = at(ctx, "q + x*y", "0", &["1", "0"]).interval.unwrap();
        assert_eq!((found.lower, found.upper), (End::Infinite, End::Infinite));
        // x y' = 2 y has many solutions through the origin.
        assert!(!at(ctx, "x*p - 2*y", "0", &["0"]).is_unique());
        Ok(())
    });
}

#[test]
#[ignore = "slow: 625 rectangles"]
fn a_rectangle_bounds_the_interval() {
    with_ctx(|ctx| {
        // y = 1/(1 - x) exists up to 1; (1 + b)² b⁻¹ is least for b = 1.
        let found = at(ctx, "p - y^2", "0", &["1"]);
        let (slope, rectangle) = found.rectangle.unwrap();
        assert_eq!(rectangle.half_width, rational(1, 4));
        assert!(verify_rectangle(ctx, &slope, &rectangle)?);
        let mut wrong = rectangle.clone();
        wrong.half_width = rational(1, 2);
        wrong.width = rational(1, 2);
        assert!(!verify_rectangle(ctx, &slope, &wrong)?);
        let Some(Behavior::Moving {
            increasing: true,
            forward: Fate::FiniteTime,
            backward: Fate::TendsTo(_),
        }) = found.behavior
        else {
            panic!("{:?}", found.behavior);
        };
        // y y' = y is y' = 1 only away from y = 0, where a solution can
        // stay.
        let found = at(ctx, "y*p - y", "0", &["1"]);
        assert!(found.behavior.is_none());
        assert_eq!(found.rectangle.unwrap().1.half_width, rational(1, 2));
        assert!(!at(ctx, "y*p - y", "0", &["0"]).is_unique());
        Ok(())
    });
}

fn line(constant: i128, slope: i128) -> RationalFunction {
    RationalFunction::polynomial(RationalPolynomial::new(vec![
        rational(constant, 1),
        rational(slope, 1),
    ]))
}

fn problem(q: i128, lower: BoundaryCondition, upper: BoundaryCondition) -> Problem {
    Problem {
        p: line(1, 0),
        q: line(q, 0),
        w: line(1, 0),
        on: Interval {
            lower: rational(0, 1),
            upper: rational(1, 1),
        },
        lower,
        upper,
    }
}

/// The function for the eigenvalue `n` has `n - 1` zeros, which is what
/// makes the list complete.
#[test]
fn eigenfunctions_have_the_right_number_of_zeros() {
    use BoundaryCondition::{Dirichlet, Neumann};
    with_ctx(|ctx| {
        for lower in [Dirichlet, Neumann] {
            for upper in [Dirichlet, Neumann] {
                let regular = Regular::new(ctx, problem(0, lower.clone(), upper))?.unwrap();
                let spectrum = regular.constant_spectrum(ctx)?.unwrap();
                for n in 1..6 {
                    assert_eq!(spectrum.zeros(ctx, n)?.len(), n as usize - 1);
                    let (least, greatest) = regular.eigenvalue_bounds(ctx, n)?.unwrap();
                    let value = spectrum.eigenvalue(ctx, n)?;
                    assert_eq!((&least, &greatest), (&value, &value));
                }
            }
        }
        Ok(())
    });
}

#[test]
fn regular_problems_are_told_from_singular_ones() {
    use BoundaryCondition::{Dirichlet, Neumann};
    with_ctx(|ctx| {
        // Legendre's equation is singular at the ends.
        let mut legendre = problem(0, Dirichlet, Dirichlet);
        legendre.on.lower = rational(-1, 1);
        legendre.p = RationalFunction::polynomial(RationalPolynomial::new(vec![
            rational(1, 1),
            rational(0, 1),
            rational(-1, 1),
        ]));
        assert_eq!(Regular::new(ctx, legendre)?, Err(Irregularity::Leading));
        // -((1 + x) y')' = λ y: between the eigenvalues for p = 1 and p = 2
        let mut variable = problem(0, Dirichlet, Dirichlet);
        variable.p = line(1, 1);
        let regular = Regular::new(ctx, variable)?.unwrap();
        assert!(regular.constant_spectrum(ctx)?.is_none());
        let (least, greatest) = regular.eigenvalue_bounds(ctx, 1)?.unwrap();
        assert_eq!(least.pi_squared, rational(1, 1));
        assert_eq!(greatest.pi_squared, rational(2, 1));
        assert_eq!(regular.is_uniquely_solvable(ctx)?, Some(true));
        // -y'' - 20 y: π² - 20 < 0 < 4 π² - 20
        let between = Regular::new(ctx, problem(-20, Dirichlet, Dirichlet))?.unwrap();
        assert_eq!(between.is_uniquely_solvable(ctx)?, Some(true));
        let free = Regular::new(ctx, problem(0, Neumann, Neumann))?.unwrap();
        assert_eq!(free.is_uniquely_solvable(ctx)?, Some(false));
        Ok(())
    });
}
