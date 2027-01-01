use verin_algebraic_functions::{
    Algebra, AlgebraicIntegrand, Field, Fraction, Integral, RationalField, real_logarithms,
};
use verin_arithmetic::Rational;
use verin_execution::Run;

use crate::support::{integral, over_root, q, rational};

/// Checks that the derivative of the real form is the integrand.
///
/// With `w = √d`, `(w arctan(w B/A))′ = d (B′ A − B A′)/(A² + d B²)`.
fn check(k: RationalField<'_>, integrand: &AlgebraicIntegrand) {
    let Integral::Elementary(found) = integral(k, integrand) else {
        panic!("the integral is elementary");
    };
    let real = real_logarithms(&k, integrand, &found).unwrap().unwrap();
    let algebra = Algebra::new(&k, &integrand.extensions).unwrap();
    let multiply =
        |a: &[Fraction<Rational>], b: &[Fraction<Rational>]| algebra.multiply(&k, a, b).unwrap();
    let derive = |a: &[Fraction<Rational>]| algebra.derivative(&k, a).unwrap();
    let add = |sum: &mut Vec<Fraction<Rational>>, factor: &Rational, a: &[Fraction<Rational>]| {
        for (slot, value) in sum.iter_mut().zip(a) {
            *slot = slot.add(&value.scale(factor, &k).unwrap(), &k).unwrap();
        }
    };
    let mut sum = derive(&found.algebraic);
    sum[0] = sum[0].add(&found.rational, &k).unwrap();
    for (coefficient, argument) in &real.logarithms {
        let inverse = algebra.inverse(&k, argument).unwrap().unwrap();
        add(
            &mut sum,
            coefficient,
            &multiply(&derive(argument), &inverse),
        );
    }
    for term in &real.arctangents {
        let (b, a) = (&term.numerator, &term.denominator);
        let mut below = multiply(a, a);
        add(&mut below, &real.radicand, &multiply(b, b));
        let mut above = multiply(&derive(b), a);
        add(&mut above, &rational(-1, 1, &k), &multiply(b, &derive(a)));
        let inverse = algebra.inverse(&k, &below).unwrap().unwrap();
        let factor = k.multiply(&term.coefficient, &real.radicand).unwrap();
        add(&mut sum, &factor, &multiply(&above, &inverse));
    }
    assert_eq!(sum, integrand.coefficients);
}

#[test]
fn an_inverse_sine_is_an_arctangent() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    check(k, &over_root(&k, &[1], &[1], &[1, 0, -1]));
}

#[test]
fn a_cube_root_gives_a_logarithm_and_an_arctangent() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    // 1/((x − 1) x^(1/3)): the residues are the cube roots of unity.
    let zero = Fraction::zero(&k);
    let integrand = AlgebraicIntegrand::with_root(
        &k,
        3,
        q(&k, &[0, 1], &[1]),
        vec![zero.clone(), zero, q(&k, &[1], &[0, -1, 1])],
    )
    .unwrap();
    check(k, &integrand);
}

#[test]
fn real_constants_have_no_such_form() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    let integrand = over_root(&k, &[1], &[1], &[1, 0, 1]);
    let Integral::Elementary(found) = integral(k, &integrand) else {
        panic!("the integral is elementary");
    };
    assert!(real_logarithms(&k, &integrand, &found).unwrap().is_none());
}
