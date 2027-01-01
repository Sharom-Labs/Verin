//! Integrals with letters, and what they say about values of the letters.

use verin_algebraic_functions::parametric::{
    AtValue, Validity, WithLetters, at_values, exceptions, integrate_with_letters,
};
use verin_algebraic_functions::{
    AlgebraicIntegrand, Field, Fraction, Integral, Limits, Obstruction, ParameterField,
    ParameterFraction, Polynomial, RationalField, polynomial as polynomials, verify,
};
use verin_execution::Run;

use crate::support::rational;

/// Integers, and `c · a` as `(c, 1)`.
type Entry = (i64, usize);

fn polynomial(k: &ParameterField<'_>, entries: &[Entry]) -> Polynomial<ParameterFraction> {
    let a = k.letter(0).unwrap();
    let coefficients = entries
        .iter()
        .map(|&(c, power)| {
            let mut value = k.integer(c).unwrap();
            for _ in 0..power {
                value = k.multiply(&value, &a).unwrap();
            }
            value
        })
        .collect();
    Polynomial::new(k, coefficients)
}

/// `numerator/(denominator √f)`.
fn over_root(
    k: &ParameterField<'_>,
    numerator: &[Entry],
    denominator: &[Entry],
    f: &[Entry],
) -> WithLetters {
    let radicand = Fraction::from_polynomial(k, polynomial(k, f));
    let coefficient = Fraction::new(k, polynomial(k, numerator), polynomial(k, denominator))
        .unwrap()
        .multiply(&radicand.inverse(k).unwrap(), k)
        .unwrap();
    AlgebraicIntegrand::with_root(k, 2, radicand, vec![Fraction::zero(k), coefficient]).unwrap()
}

#[test]
#[ignore = "slow: integrals with letters"]
fn elementary_integrals_with_a_letter_hold_where_they_are_defined() {
    let run = Run::unlimited();
    let k = ParameterField::new(&run, 1);
    for integrand in [
        // 1/√(x² + a)
        over_root(&k, &[(1, 0)], &[(1, 0)], &[(1, 1), (0, 0), (1, 0)]),
        // 1/(x √(x³ + a)): log((y − √a)/(y + √a))/(3 √a)
        over_root(
            &k,
            &[(1, 0)],
            &[(0, 0), (1, 0)],
            &[(1, 1), (0, 0), (0, 0), (1, 0)],
        ),
    ] {
        let found = integrate_with_letters(&k, &integrand, &Limits::default()).unwrap();
        let Integral::Elementary(answer) = &found.integral else {
            panic!("the integral is elementary");
        };
        assert!(verify(&k, &integrand, answer).unwrap());
        assert!(matches!(found.validity, Validity::Where(_)));
    }
}

/// `log(x + √(x² + a))`, whose argument is zero for `a = 0` and `x < 0`.
#[test]
#[ignore = "slow: integrals with letters"]
fn a_value_where_a_logarithm_has_no_argument_on_a_branch_is_an_exception() {
    let run = Run::unlimited();
    let k = ParameterField::new(&run, 1);
    let integrand = over_root(&k, &[(1, 0)], &[(1, 0)], &[(1, 1), (0, 0), (1, 0)]);
    let limits = Limits::default();
    let found = integrate_with_letters(&k, &integrand, &limits).unwrap();
    assert!(matches!(found.integral, Integral::Elementary(_)));
    let exceptions = exceptions(&k, &integrand, &found.validity, &limits)
        .unwrap()
        .unwrap();
    let zero = rational(0, 1, &RationalField::new(&run));
    assert!(exceptions.values.iter().any(|(value, _)| *value == zero));
}

#[test]
#[ignore = "slow: integrals with letters"]
fn a_first_kind_differential_is_decided_outside_finitely_many_values() {
    let run = Run::unlimited();
    let k = ParameterField::new(&run, 1);
    // 1/√(x³ + a), for a = 0 the elementary x^(−3/2).
    let integrand = over_root(&k, &[(1, 0)], &[(1, 0)], &[(1, 1), (0, 0), (0, 0), (1, 0)]);
    let limits = Limits::default();
    let found = integrate_with_letters(&k, &integrand, &limits).unwrap();
    assert!(matches!(
        found.integral,
        Integral::NotElementary(Obstruction::FirstKind)
    ));
    let exceptions = exceptions(&k, &integrand, &found.validity, &limits)
        .unwrap()
        .unwrap();
    let zero = rational(0, 1, &RationalField::new(&run));
    let at_zero = exceptions
        .values
        .iter()
        .find(|(value, _)| *value == zero)
        .map(|(_, found)| found);
    let Some(AtValue::Integral(at_zero)) = at_zero else {
        panic!("a = 0 is an exception");
    };
    assert!(matches!(**at_zero, Integral::Elementary(_)));
    // No other value is special.
    for (value, found) in &exceptions.values {
        if *value != zero {
            let AtValue::Integral(found) = found else {
                panic!("the integrand is defined for all a");
            };
            assert!(matches!(**found, Integral::NotElementary(_)));
        }
    }
}

/// The derivative of `√f/(a x + 1)` plus `1/√f` for `f = x³ + 1`. With a monic
/// denominator its coefficients have `a` below, and at `a = 0`, where the
/// integrand is defined, a computation with them proves nothing.
#[test]
#[ignore = "slow: integrals with letters"]
fn a_value_where_only_the_stored_form_is_undefined_is_an_exception() {
    let run = Run::unlimited();
    let k = ParameterField::new(&run, 1);
    let f = [(1, 0), (0, 0), (0, 0), (1, 0)];
    let mut integrand = over_root(
        &k,
        &[(-2, 1), (0, 0), (3, 0), (1, 1)],
        &[(2, 0), (4, 1), (2, 2)],
        &f,
    );
    let first_kind = over_root(&k, &[(1, 0)], &[(1, 0)], &f);
    integrand.coefficients[1] = integrand.coefficients[1]
        .add(&first_kind.coefficients[1], &k)
        .unwrap();
    let limits = Limits::default();
    let found = integrate_with_letters(&k, &integrand, &limits).unwrap();
    assert!(matches!(
        found.integral,
        Integral::NotElementary(Obstruction::FirstKind)
    ));
    let exceptions = exceptions(&k, &integrand, &found.validity, &limits)
        .unwrap()
        .unwrap();
    let zero = rational(0, 1, &RationalField::new(&run));
    let at_zero = exceptions.values.iter().find(|(value, _)| *value == zero);
    let Some((_, AtValue::Integral(at_zero))) = at_zero else {
        panic!("a = 0 is an exception where the integrand is defined");
    };
    assert!(matches!(
        **at_zero,
        Integral::NotElementary(Obstruction::FirstKind)
    ));
}

/// The integral that Chebyshev's theory is known for: elementary for 71, not
/// for 72. The class has order 8 modulo each of nine primes for 71, and
/// for 72 the orders 3 and 13 modulo 7 and 11. So infinite order for the
/// letter says nothing about a value.
#[test]
#[ignore = "slow: integrals with letters"]
fn infinite_order_for_a_letter_is_no_statement_about_values() {
    let run = Run::unlimited();
    let k = ParameterField::new(&run, 1);
    let integrand = over_root(
        &k,
        &[(0, 0), (1, 0)],
        &[(1, 0)],
        &[(-1, 1), (-96, 0), (10, 0), (0, 0), (1, 0)],
    );
    let limits = Limits::default();
    let found = integrate_with_letters(&k, &integrand, &limits).unwrap();
    assert!(matches!(
        found.integral,
        Integral::NotElementary(Obstruction::NotTorsion(_))
    ));
    assert_eq!(found.validity, Validity::Letters);
    assert!(
        exceptions(&k, &integrand, &found.validity, &limits)
            .unwrap()
            .is_none()
    );
    let rationals = RationalField::new(&run);
    let value = [rational(72, 1, &rationals)];
    let at_value = at_values(&k, &rationals, &integrand, &value)
        .unwrap()
        .unwrap();
    assert!(matches!(
        crate::support::integral(rationals, &at_value),
        Integral::NotElementary(Obstruction::NotTorsion(_))
    ));
}

#[test]
fn values_where_the_integrand_is_undefined() {
    let run = Run::unlimited();
    let k = ParameterField::new(&run, 1);
    let rationals = RationalField::new(&run);
    // 1/((a x − a) √(x² + a)) is undefined for a = 0. In lowest terms over
    // ℚ(a)(x) the denominator is x − 1, and the coefficient 1/a remains.
    let integrand = over_root(&k, &[(1, 0)], &[(-1, 1), (1, 1)], &[(1, 1), (0, 0), (1, 0)]);
    for (value, defined) in [(0, false), (1, true), (-1, true)] {
        let value = [rational(value, 1, &rationals)];
        let found = at_values(&k, &rationals, &integrand, &value).unwrap();
        assert_eq!(found.is_some(), defined);
    }
    assert!(at_values(&k, &rationals, &integrand, &[]).is_err());
}

/// `gcd((x + a)² (x² + a), (x + a)² (x² + 1))`. At `a = 1` the cofactors
/// have a common divisor, so the record has to name that value.
#[test]
fn a_common_divisor_names_the_values_where_it_is_larger() {
    let run = Run::unlimited();
    let k = ParameterField::new(&run, 1);
    let a = k.letter(0).unwrap();
    let whole = |coefficients: Vec<_>| Polynomial::new(&k, coefficients);
    let common = whole(vec![a.clone(), k.one()]);
    let common = polynomials::multiply(&k, &common, &common).unwrap();
    let times = |constant| {
        let other = whole(vec![constant, k.zero(), k.one()]);
        polynomials::multiply(&k, &common, &other).unwrap()
    };
    let found = polynomials::gcd(&k, &times(a.clone()), &times(k.one())).unwrap();
    assert_eq!(found, common);
    let named = k.subtract(&a, &k.one()).unwrap();
    let recorded = k.recorded().unwrap().unwrap();
    assert!(recorded.contains(named.numerator()), "{recorded:?}");
}
