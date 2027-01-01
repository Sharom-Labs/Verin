use verin_summation::field::Field;
use verin_summation::recurrence::polynomial_solutions::polynomial_solutions;
use verin_summation::recurrence::rational_solutions::rational_solutions;

use crate::support::{polynomial, recurrence, with_functions};

#[test]
fn sums_of_powers_are_polynomials() {
    with_functions(&[], |f, read| {
        // y(n+1) - y(n) = n²
        let step = recurrence(read, &["-1", "1"]);
        let right = polynomial(read, "n^2");
        let found = polynomial_solutions(f.constants, step.coefficients(), &[right])?;
        assert!(!found.truncated);
        assert_eq!(found.basis.len(), 2);
        let (y, c) = found
            .basis
            .iter()
            .find(|(_, c)| !f.constants.is_zero(&c[0]))
            .unwrap();
        let y = f.scale(&f.polynomial(y), &f.constants.inverse(&c[0])?)?;
        assert_eq!(step.apply(f, &y)?, read("n^2"));
        assert_eq!(y.numerator.degree(), Some(3));
        Ok(())
    });
}

/// A degree that only the indicial polynomial shows: `n y(n+1) = (n+5) y(n)`
/// has `n(n+1)⋯(n+3)`.
#[test]
fn a_degree_can_come_from_the_operator_alone() {
    with_functions(&[], |f, read| {
        let step = recurrence(read, &["-(n + 5)", "n"]);
        let found = polynomial_solutions(f.constants, step.coefficients(), &[])?;
        assert_eq!(found.basis.len(), 1);
        assert_eq!(found.basis[0].0.degree(), Some(5));
        Ok(())
    });
}

#[test]
fn poles_apart_are_found() {
    with_functions(&[], |f, read| {
        // y = 1/(n (n+2)) solves (n+1)(n+3) y(n+1) = n (n+2) y(n).
        let step = recurrence(read, &["-n*(n + 2)", "(n + 1)*(n + 3)"]);
        let found = rational_solutions(f, step.coefficients(), &[])?;
        assert!(!found.truncated);
        assert_eq!(found.basis.len(), 1);
        let y = &found.basis[0].0;
        assert!(f.is_zero(&step.apply(f, y)?));
        assert!(
            f.constant_value(&f.divide(y, &read("1/(n*(n + 2))"))?)
                .is_some()
        );
        Ok(())
    });
}

/// The harmonic numbers are not rational: `y(n+1) - y(n) = 1/n` has no
/// rational solution.
#[test]
fn harmonic_numbers_are_not_rational() {
    with_functions(&[], |f, read| {
        let step = recurrence(read, &["-1", "1"]);
        let found = rational_solutions(f, step.coefficients(), &[read("1/n")])?;
        assert!(found.basis.iter().all(|(_, c)| f.constants.is_zero(&c[0])));
        Ok(())
    });
}

/// `y(n+1) - y(n) = 1/(n(n+1))` has the solution `-1/n`.
#[test]
fn a_right_side_brings_its_poles() {
    with_functions(&[], |f, read| {
        let step = recurrence(read, &["-1", "1"]);
        let found = rational_solutions(f, step.coefficients(), &[read("1/(n*(n + 1))")])?;
        let (y, c) = found
            .basis
            .iter()
            .find(|(_, c)| !f.constants.is_zero(&c[0]))
            .unwrap();
        let image = step.apply(f, y)?;
        assert_eq!(image, f.scale(&read("1/(n*(n + 1))"), &c[0])?);
        Ok(())
    });
}

#[test]
fn parameters_stay_symbols() {
    with_functions(&["a"], |f, read| {
        // y(n+1) - a y(n) = n has the solution n/(1-a) - 1/(1-a)².
        let step = recurrence(read, &["-a", "1"]);
        let found = rational_solutions(f, step.coefficients(), &[read("n")])?;
        assert_eq!(found.basis.len(), 1);
        let (y, c) = &found.basis[0];
        let y = f.scale(y, &f.constants.inverse(&c[0])?)?;
        assert_eq!(y, read("n/(1 - a) - 1/(1 - a)^2"));
        Ok(())
    });
}
