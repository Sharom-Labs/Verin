use verin_differential_equations::field::Field;
use verin_differential_equations::operator::{
    self, Irreducibility, Operator, RightFactor, companion, divide_right, exterior_power, factor,
    least_common_left_multiple, monic, right_factor, symmetric_power, symmetric_square_root,
};
use verin_differential_equations::rational_system::{hyperexponential_solutions, residual};
use verin_differential_equations::third_order::{
    ThirdOrder, liouvillian_solutions, satisfies_riccati,
};

use crate::support::{operator, with_rational_functions};

/// Products and least common multiples of irreducible operators of order
/// two, which have no factor of order one on either side.
#[test]
#[ignore = "slow: systems of minors"]
fn factors_of_order_two_are_found() {
    with_rational_functions(|f, read| {
        let airy = operator(f, read, &["-x", "0", "1"]);
        let moved = operator(f, read, &["-x - 1", "0", "1"]);
        let bessel = operator(f, read, &["1 - 1/(9*x^2)", "1/x", "1"]);
        let both = least_common_left_multiple(f, &airy, &bessel)?;
        for product in [
            operator::multiply(f, &airy, &bessel)?,
            operator::multiply(f, &airy, &airy)?,
            // These two commute, so that the minors form a pencil with two
            // members that belong to factors.
            operator::multiply(f, &airy, &moved)?,
            both,
        ] {
            let factors = factor(f, &product)?;
            assert_eq!(factors.len(), 2);
            let mut again = Operator::scalar(f, f.one());
            for part in &factors {
                assert_eq!(part.operator.order(), 2);
                assert_eq!(part.irreducible, Irreducibility::Proved);
                again = operator::multiply(f, &again, &part.operator)?;
            }
            assert_eq!(again, monic(f, &product)?);
        }
        Ok(())
    });
}

/// `y⁗ = x y` has the growth `exp(c x^(5/4))`, which no proper factor can
/// share. The minors have an invariant all the same, since the operator is
/// its own adjoint; it is not one of a factor.
#[test]
#[ignore = "slow: systems of minors"]
fn an_irreducible_operator_of_order_four_is_proved_so() {
    with_rational_functions(|f, read| {
        let equation = operator(f, read, &["-x", "0", "0", "0", "1"]);
        assert_eq!(right_factor(f, &equation, 2)?, RightFactor::None);
        let system = exterior_power(f, &companion(f, &equation)?, 2)?.unwrap();
        let found = hyperexponential_solutions(f, &system.matrix)?;
        assert_eq!(found.dimension(), 1);
        let space = &found.spaces[0];
        let vector: Vec<_> = space.vectors[0].iter().map(|p| f.polynomial(p)).collect();
        let rest = residual(
            f,
            &system.matrix,
            &space.logarithmic_derivative,
            &vector,
            &[],
        )?;
        assert!(rest.iter().all(|entry| f.is_zero(entry)));
        let factors = factor(f, &equation)?;
        assert_eq!(factors.len(), 1);
        assert_eq!(factors[0].irreducible, Irreducibility::Proved);
        Ok(())
    });
}

#[test]
fn symmetric_powers_of_order_two() {
    with_rational_functions(|f, read| {
        // (x², x³) → x⁴, x⁵, x⁶, and its root.
        let euler = operator(f, read, &["6/x^2", "-4/x", "1"]);
        let square = symmetric_power(f, &euler, 2)?;
        assert_eq!(square.order(), 3);
        for y in ["x^4", "x^5", "x^6"] {
            assert!(f.is_zero(&operator::apply(f, &square, &read(y))?));
        }
        assert_eq!(symmetric_square_root(f, &square)?, Some(euler));
        let other = operator(f, read, &["-x", "0", "0", "1"]);
        assert_eq!(symmetric_square_root(f, &other)?, None);
        Ok(())
    });
}

#[test]
#[ignore = "slow: systems of minors"]
fn liouvillian_solutions_of_order_three() {
    with_rational_functions(|f, read| {
        // The products of Airy functions: y''' = 4 x y' + 2 y.
        let airy = operator(f, read, &["-2", "-4*x", "0", "1"]);
        let ThirdOrder::SymmetricSquare(root) = liouvillian_solutions(f, &airy)? else {
            panic!("the square of Airy's equation");
        };
        assert_eq!(root, operator(f, read, &["-x", "0", "1"]));
        // exp(∫ u) for the three roots of u³ = x.
        let roots = operator(f, read, &["-x", "5/(9*x^2)", "-1/x", "1"]);
        let ThirdOrder::Imprimitive {
            logarithmic_derivative,
        } = liouvillian_solutions(f, &roots)?
        else {
            panic!("the solutions exp(∫ x^(1/3))");
        };
        assert_eq!(logarithmic_derivative.degree(), Some(3));
        assert_eq!(logarithmic_derivative.coefficient(f, 0), read("-x"));
        assert!(satisfies_riccati(f, &logarithmic_derivative, &roots)?);
        assert!(!satisfies_riccati(f, &logarithmic_derivative, &airy)?);
        // D (D² - x)
        let reducible = operator(f, read, &["-1", "-x", "0", "1"]);
        assert!(matches!(
            liouvillian_solutions(f, &reducible)?,
            ThirdOrder::Reducible
        ));
        Ok(())
    });
}

/// The group of `y''' = x y` is the whole special linear group.
#[test]
#[ignore = "slow: systems of minors"]
fn no_solution_of_order_three_is_proved() {
    with_rational_functions(|f, read| {
        let equation = operator(f, read, &["-x", "0", "0", "1"]);
        let found = liouvillian_solutions(f, &equation)?;
        assert!(matches!(found, ThirdOrder::NoneExists), "{found:?}");
        Ok(())
    });
}

#[test]
#[ignore = "slow: systems of minors"]
fn a_found_factor_divides() {
    with_rational_functions(|f, read| {
        let left = operator(f, read, &["x^2", "0", "1"]);
        let right = operator(f, read, &["-1/x", "0", "1"]);
        let product = operator::multiply(f, &left, &right)?;
        let RightFactor::Found(found) = right_factor(f, &product, 2)? else {
            panic!("a right factor of order two");
        };
        assert!(divide_right(f, &product, &found)?.1.is_zero());
        Ok(())
    });
}
