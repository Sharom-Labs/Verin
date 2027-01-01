use verin_differential_equations::field::Field;
use verin_differential_equations::kovacic::{
    Liouvillian, liouvillian_solutions, satisfies_riccati,
};

use crate::support::{operator, with_rational_functions};

#[derive(Debug, PartialEq)]
enum Case {
    Exponential,
    Product,
    Algebraic(usize),
    None,
}

#[test]
fn an_exponential_solution_is_found() {
    assert_cases(&[("1", Case::Exponential)]);
}

#[test]
#[ignore = "slow: ten equations"]
fn each_case_is_recognized() {
    assert_cases(&[
        ("6/x^2 - 1", Case::Product),
        ("x^2 + 3", Case::Exponential),
        (
            "(4*x^6 - 8*x^5 + 12*x^4 + 4*x^3 + 7*x^2 - 20*x + 4)/(4*x^4)",
            Case::Exponential,
        ),
        ("1/x - 3/(16*x^2)", Case::Product),
        ("2", Case::Product),
        ("-1/3", Case::Product),
        ("x", Case::None),
        ("x^2 + 2", Case::None),
        ("x^3 + 1", Case::None),
        // Kovacic's example with a tetrahedral group.
        (
            "-3/(16*x^2) - 2/(9*(x - 1)^2) + 3/(16*x*(x - 1))",
            Case::Algebraic(4),
        ),
    ]);
}

/// The cases of `y'' = r y`.
fn assert_cases(cases: &[(&str, Case)]) {
    with_rational_functions(|f, read| {
        for (r, expected) in cases {
            let r_value = read(r);
            let minus = f.negate(&r_value)?;
            let mut equation = operator(f, read, &["0", "0", "1"]);
            equation = verin_differential_equations::operator::add(
                f,
                &equation,
                &verin_differential_equations::operator::Operator::scalar(f, minus),
            )?;
            let found = match liouvillian_solutions(f, &equation)? {
                Liouvillian::Exponential(_) => Case::Exponential,
                Liouvillian::Product { .. } => Case::Product,
                Liouvillian::Algebraic {
                    logarithmic_derivative,
                } => {
                    assert!(satisfies_riccati(f, &logarithmic_derivative, &r_value)?);
                    Case::Algebraic(logarithmic_derivative.degree_or_zero())
                }
                Liouvillian::NoneExists => Case::None,
                Liouvillian::Open(reason) => panic!("{r}: {reason:?}"),
            };
            assert_eq!(&found, expected, "{r}");
        }
        Ok(())
    });
}
