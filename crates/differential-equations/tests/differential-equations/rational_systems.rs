use verin_differential_equations::build;
use verin_differential_equations::field::{Field, Fraction, FunctionField};
use verin_differential_equations::polynomial::Polynomial;
use verin_differential_equations::rational_system::{
    HyperexponentialSpace, RationalMatrix, hyperexponential_solutions, rational_solutions,
    residual, singular_points,
};
use verin_differential_equations::reading::{Constant, Constants};
use verin_differential_equations::system::LinearSystem;
use verin_differential_equations::variable_system;

use crate::support::{equation, parse, with_ctx, with_rational_functions, with_solver};

fn matrix(read: &dyn Fn(&str) -> Fraction<Constant>, rows: &[&[&str]]) -> RationalMatrix<Constant> {
    rows.iter()
        .map(|row| row.iter().map(|entry| read(entry)).collect())
        .collect()
}

fn assert_solves(
    f: &FunctionField<'_, Constants<'_, '_>>,
    a: &RationalMatrix<Constant>,
    space: &HyperexponentialSpace<Constant>,
) {
    for vector in &space.vectors {
        let y: Vec<_> = vector.iter().map(|p| f.polynomial(p)).collect();
        let rest = residual(f, a, &space.logarithmic_derivative, &y, &[]).unwrap();
        assert!(rest.iter().all(|entry| f.is_zero(entry)));
        assert!(!vector.iter().all(Polynomial::is_zero));
    }
}

#[test]
fn an_irrational_rate_is_reported() {
    // exp(±√2 x)
    assert_dimensions(&[(&[&["0", "1"], &["2", "0"]], 0, false)]);
}

#[test]
#[ignore = "slow: six systems"]
fn hyperexponential_solutions_solve_their_systems() {
    assert_dimensions(&[
        // (1, 0) and (1/x², x): a pole of order four, of rank zero.
        (&[&["0", "-2/x^4"], &["0", "1/x"]], 2, true),
        // x² and x³ with their derivatives
        (&[&["0", "1"], &["-6/x^2", "4/x"]], 2, true),
        // exp(1/x) (1, 0), and a second one that is not
        (&[&["-1/x^2", "1"], &["0", "0"]], 1, true),
        // Airy's equation
        (&[&["0", "1"], &["x", "0"]], 0, true),
        // exp(±√2 x)
        (&[&["0", "1"], &["2", "0"]], 0, false),
        // ordinary everywhere but at infinity
        (&[&["1", "x"], &["0", "1"]], 2, true),
    ]);
}

/// A matrix, the dimension of its hyperexponential solutions over ℚ, and
/// whether that is all over ℂ.
type Case<'a> = (&'a [&'a [&'a str]], usize, bool);

fn assert_dimensions(cases: &[Case<'_>]) {
    with_rational_functions(|f, read| {
        for &(rows, dimension, over_extensions) in cases {
            let a = matrix(read, rows);
            let found = hyperexponential_solutions(f, &a)?;
            assert_eq!(found.dimension(), dimension, "{rows:?}");
            assert!(found.complete, "{rows:?}");
            assert_eq!(found.complete_over_extensions, over_extensions, "{rows:?}");
            for space in &found.spaces {
                assert_solves(f, &a, space);
            }
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: the local data of a system"]
fn exponents_outside_the_field_are_reported() {
    with_rational_functions(|f, read| {
        // y'' = y/x² has the exponents (1 ± √5)/2.
        let a = matrix(read, &[&["0", "1"], &["1/x^2", "0"]]);
        let found = singular_points(f, &a)?.unwrap();
        assert!(found.finite[0].local.outside_field);
        assert!(found.finite[0].local.exponents.is_empty());
        Ok(())
    });
}

#[test]
#[ignore = "slow: a whole system"]
fn rational_solutions_include_right_sides() {
    with_rational_functions(|f, read| {
        // y' = y/x + 1/x²: C x - 1/(2 x)
        let a = matrix(read, &[&["1/x"]]);
        let g = vec![read("1/x^2")];
        let (basis, complete) = rational_solutions(f, &a, std::slice::from_ref(&g))?;
        assert!(complete);
        assert_eq!(basis.len(), 2);
        for (y, c) in &basis {
            let right = vec![f.scale(&g[0], &c[0])?];
            let rest = residual(f, &a, &f.zero(), y, &right)?;
            assert!(f.is_zero(&rest[0]));
        }
        assert!(basis.iter().any(|(_, c)| !f.constants.is_zero(&c[0])));
        // y' = 1/x has none with the right side.
        let (basis, complete) =
            rational_solutions(f, &matrix(read, &[&["0"]]), &[vec![read("1/x")]])?;
        assert!(complete);
        assert!(basis.iter().all(|(_, c)| f.constants.is_zero(&c[0])));
        Ok(())
    });
}

#[test]
#[ignore = "slow: a whole system"]
fn a_system_with_variable_coefficients_is_solved() {
    with_ctx(|ctx| {
        let read = |text: &str| parse(ctx, text);
        // (C₁ + C₂/x², C₂ x), and with the right side (0, 1)
        let system = LinearSystem {
            x: read("x"),
            matrix: vec![
                vec![read("0"), read("-2/x^4")],
                vec![read("0"), read("1/x")],
            ],
            right: vec![read("0"), read("0")],
            real: true,
        };
        with_solver(ctx, |solver| {
            let families = variable_system::solve(solver, &system)?.unwrap();
            assert_eq!(families.len(), 1);
            let family = &families[0];
            assert!(family.is_general);
            assert_eq!(family.constants.len(), 2);
            Ok(())
        })
    });
}

/// The solutions `exp(a x) (1, a)` and `exp(b x) (1, b)` are one for `a = b`.
#[test]
#[ignore = "slow: a whole system"]
fn rates_that_meet_are_an_exception() {
    with_ctx(|ctx| {
        equation(ctx, "p - y");
        let read = |text: &str| parse(ctx, text);
        let system = LinearSystem {
            x: read("x"),
            matrix: vec![
                vec![read("0"), read("1")],
                vec![read("-a*b"), read("a + b")],
            ],
            right: vec![read("0"), read("0")],
            real: true,
        };
        with_solver(ctx, |solver| {
            let families = variable_system::solve(solver, &system)?.unwrap();
            assert_eq!(families.len(), 1);
            let family = &families[0];
            assert!(family.is_general);
            let mut is_excluded = false;
            for &e in &family.nonzero {
                let met = build::substitute(ctx, e, &[(read("b"), read("a"))])?.unwrap();
                is_excluded |= solver.is_zero(met)?;
            }
            assert!(is_excluded, "{:?}", family.nonzero);
            Ok(())
        })
    });
}
