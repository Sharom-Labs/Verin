//! Integrals of several roots, nested roots, and functions given by other
//! equations.

use verin_algebraic_functions::{
    AlgebraicIntegrand, Extension, Fraction, IncompleteReason, Integral, Obstruction, RationalField,
};
use verin_execution::Run;

use crate::support::{integral, q, two_roots};

#[test]
#[ignore = "slow: whole integrals"]
fn two_square_roots() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    let zero = Fraction::zero(&k);
    for coefficients in [
        // 1/(√x √(x + 1)), √x + √(x + 1), and √(x + 1)/x.
        vec![
            zero.clone(),
            zero.clone(),
            zero.clone(),
            q(&k, &[1], &[0, 1, 1]),
        ],
        vec![
            zero.clone(),
            q(&k, &[1], &[1]),
            q(&k, &[1], &[1]),
            zero.clone(),
        ],
        vec![
            zero.clone(),
            zero.clone(),
            q(&k, &[1], &[0, 1]),
            zero.clone(),
        ],
    ] {
        let integrand = two_roots(&k, &[0, 1], &[1, 1], coefficients);
        assert!(matches!(integral(k, &integrand), Integral::Elementary(_)));
    }
}

#[test]
#[ignore = "slow: whole integrals"]
fn roots_that_depend_on_each_other_are_not_decided() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    // √x √(4 x) is 2 x or −2 x, depending on the branches.
    let zero = Fraction::zero(&k);
    let coefficients = vec![zero.clone(), zero.clone(), zero, q(&k, &[1], &[1])];
    let integrand = two_roots(&k, &[0, 1], &[0, 4], coefficients);
    assert!(matches!(
        integral(k, &integrand),
        Integral::Incomplete(IncompleteReason::CurveNotIrreducible { components: 2 })
    ));
}

#[test]
#[ignore = "slow: whole integrals"]
fn a_nested_root() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    // √(x + √x).
    let zero = Fraction::zero(&k);
    let integrand = AlgebraicIntegrand {
        extensions: vec![
            Extension::root(&k, 2, vec![q(&k, &[0, 1], &[1])]),
            Extension::root(&k, 2, vec![q(&k, &[0, 1], &[1]), q(&k, &[1], &[1])]),
        ],
        coefficients: vec![zero.clone(), zero.clone(), q(&k, &[1], &[1]), zero],
    };
    let Integral::Elementary(found) = integral(k, &integrand) else {
        panic!("the integral is elementary");
    };
    assert_eq!(found.logarithms.len(), 1);
}

#[test]
#[ignore = "slow: whole integrals"]
fn functions_given_by_cubic_equations() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    let zero = Fraction::zero(&k);
    let cubic = |constant: &[i64], linear: &[i64]| AlgebraicIntegrand {
        extensions: vec![Extension {
            degree: 3,
            power: vec![
                q(&k, constant, &[1]),
                q(&k, linear, &[1]),
                Fraction::zero(&k),
            ],
        }],
        coefficients: vec![zero.clone(), q(&k, &[1], &[1]), zero.clone()],
    };
    // The folium x³ + y³ = 3 x y, and y³ + y + x = 0: rational curves.
    for integrand in [cubic(&[0, 0, 0, -1], &[0, 3]), cubic(&[0, -1], &[-1])] {
        assert!(matches!(integral(k, &integrand), Integral::Elementary(_)));
    }
    // y³ + y + x² = 0 has genus 1, and ∫ y dx is of the second kind.
    assert!(matches!(
        integral(k, &cubic(&[0, 0, -1], &[-1])),
        Integral::NotElementary(Obstruction::SecondKind)
    ));
}

#[test]
#[ignore = "slow: whole integrals"]
fn a_root_written_as_an_equation_gives_the_same_decision() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    // (y − x)² = x³ + 1 in place of a root: y = x + √(x³ + 1), and
    // (y − x)/(x⁴ + x) has an elementary integral.
    let equation = Extension {
        degree: 2,
        power: vec![q(&k, &[1, 0, -1, 1], &[1]), q(&k, &[0, 2], &[1])],
    };
    let integrand = AlgebraicIntegrand {
        extensions: vec![equation],
        coefficients: vec![
            q(&k, &[0, -1], &[0, 1, 0, 0, 1]),
            q(&k, &[1], &[0, 1, 0, 0, 1]),
        ],
    };
    let Integral::Elementary(found) = integral(k, &integrand) else {
        panic!("the integral is elementary");
    };
    assert_eq!(found.logarithms.len(), 1);
}
