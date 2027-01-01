use verin_differential_equations::field::Field;
use verin_differential_equations::operator::{
    self, Irreducibility, Operator, apply, divide_right, exponential_solutions, factor,
    integrate_logarithmic_derivative, least_common_left_multiple, monic, rational_solutions,
};

use crate::support::{operator, with_rational_functions};

#[test]
fn division_from_the_right_inverts_multiplication() {
    with_rational_functions(|f, read| {
        let a = operator(f, read, &["x", "1/(x - 1)", "1"]);
        let b = operator(f, read, &["x^2 + 1", "2/x"]);
        let r = operator(f, read, &["3*x"]);
        let product = operator::add(f, &operator::multiply(f, &a, &b)?, &r)?;
        let (quotient, remainder) = divide_right(f, &product, &b)?;
        assert_eq!(quotient, a);
        assert_eq!(remainder, r);
        Ok(())
    });
}

#[test]
fn the_common_multiple_has_the_solutions_of_both() {
    with_rational_functions(|f, read| {
        // D - 1/x kills x, and D - 2/x kills x².
        let a = Operator::first_order(f, &read("1/x"))?;
        let b = Operator::first_order(f, &read("2/x"))?;
        let both = least_common_left_multiple(f, &a, &b)?;
        assert_eq!(both.order(), 2);
        for y in ["x", "x^2", "3*x - 5*x^2"] {
            assert!(f.is_zero(&apply(f, &both, &read(y))?));
        }
        Ok(())
    });
}

#[test]
fn rational_solutions_include_the_right_side() {
    with_rational_functions(|f, read| {
        // x² y'' + 2 x y' = 2 has y = C₁ + C₂/x + 2 log x: no rational
        // solution with the right side; x² y'' - 2 y = 4 has -2, x², 1/x.
        let without = operator(f, read, &["0", "2*x", "x^2"]);
        let found = rational_solutions(f, &without, &[read("2")])?;
        assert_eq!(found.basis.len(), 2);
        assert!(found.basis.iter().all(|(_, c)| f.constants.is_zero(&c[0])));
        let with = operator(f, read, &["-2", "0", "x^2"]);
        let right = read("4");
        let found = rational_solutions(f, &with, std::slice::from_ref(&right))?;
        assert_eq!(found.basis.len(), 3);
        for (y, c) in &found.basis {
            assert_eq!(apply(f, &with, y)?, f.scale(&right, &c[0])?);
        }
        Ok(())
    });
}

#[test]
fn two_exponential_solutions_are_found() {
    assert_exponential(&[(&["-1", "0", "1"], 2)]);
}

#[test]
#[ignore = "slow: five operators"]
fn exponential_solutions_solve_their_operators() {
    assert_exponential(&[
        // y = exp(x²) and its second solution with an error function.
        (&["-2", "-2*x", "1"], 1),
        (&["6", "-4*x", "x^2"], 2),
        // exp(1/x)
        (&["-1/x^4 - 2/x^3", "0", "1"], 1),
        // exp(±√2 x) are not exponential over ℚ.
        (&["-2", "0", "1"], 0),
        (&["-x", "0", "1"], 0),
    ]);
}

/// Coefficients, and the dimension of the exponential solutions over ℚ.
fn assert_exponential(cases: &[(&[&str], usize)]) {
    with_rational_functions(|f, read| {
        for &(coefficients, dimension) in cases {
            let equation = operator(f, read, coefficients);
            let found = exponential_solutions(f, &equation)?;
            assert_eq!(found.dimension(), dimension, "{coefficients:?}");
            for space in &found.spaces {
                for w in space.logarithmic_derivatives(f)? {
                    let factor = Operator::first_order(f, &w)?;
                    assert!(divide_right(f, &equation, &factor)?.1.is_zero());
                }
            }
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: several operations on operators"]
fn factors_multiply_to_the_operator() {
    with_rational_functions(|f, read| {
        let airy = operator(f, read, &["-x", "0", "1"]);
        let first = operator(f, read, &["1/x", "1"]);
        for (left, right) in [(&airy, &first), (&first, &airy), (&first, &first)] {
            let product = operator::multiply(f, left, right)?;
            let factors = factor(f, &product)?;
            assert_eq!(factors.len(), 2);
            let mut again = Operator::scalar(f, f.one());
            for part in &factors {
                assert_eq!(part.irreducible, Irreducibility::Proved);
                again = operator::multiply(f, &again, &part.operator)?;
            }
            assert_eq!(again, monic(f, &product)?);
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: several operations on operators"]
fn logarithmic_derivatives_integrate_back() {
    with_rational_functions(|f, read| {
        let w = read("2*x - 3/x^2 + 1/(2*(x - 1)) - 4*x/(x^2 + 1)^2 + 1/(x^2 - 2)");
        let parts = integrate_logarithmic_derivative(f, &w)?;
        let mut sum = f.add(&f.derivative(&parts.rational)?, &parts.rest)?;
        for (p, c) in &parts.logarithms {
            let term = f.logarithmic_derivative(&f.polynomial(p))?;
            sum = f.add(&sum, &f.scale(&term, c)?)?;
        }
        assert_eq!(sum, w);
        // 1/(x² - 2) has residues ±1/(2√2).
        assert!(!f.is_zero(&parts.rest));
        Ok(())
    });
}
