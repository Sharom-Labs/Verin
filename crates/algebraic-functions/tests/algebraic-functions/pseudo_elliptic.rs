//! Classical criteria for integrals that look elliptic and are elementary.
//! Nothing in the algorithm knows them: they have to come out.

use verin_algebraic_functions::{
    AlgebraicIntegrand, Fraction, Integral, Obstruction, RationalField,
};
use verin_execution::Run;

use crate::support::{integral, over_root, q};

/// Goursat (1887): with an involution `σ` of the line that permutes the
/// branch points, `∫ f dx/√P` is elementary when `f(σx) = −f(x)`.
///
/// For `P = x⁴ + 1` and `σx = 1/x`: the differential `dx/√P` changes its sign
/// for `x > 0`, so `f dx/√P` comes from a curve of genus 0.
#[test]
fn goursat_integrals() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    // (1 − x²)/((1 + x²) √(x⁴ + 1)) and (x² − 1)/(x √(x⁴ + 1))
    for (numerator, denominator) in [(&[1, 0, -1][..], &[1, 0, 1][..]), (&[-1, 0, 1], &[0, 1])] {
        let found = integral(k, &over_root(&k, numerator, denominator, &[1, 0, 0, 0, 1]));
        assert!(matches!(found, Integral::Elementary(_)));
    }
    // f(x) + f(1/x) = 1 for f = 1/(1 + x²): half of ∫ dx/√(x⁴ + 1) is left.
    let found = integral(k, &over_root(&k, &[1], &[1, 0, 1], &[1, 0, 0, 0, 1]));
    assert!(matches!(
        found,
        Integral::NotElementary(Obstruction::FirstKind)
    ));
}

/// Chebyshev (1853): `∫ x^m (1 + x^n)^p dx` with rational exponents is
/// elementary exactly when `p`, `(m + 1)/n`, or `(m + 1)/n + p` is an
/// integer.
#[test]
fn chebyshev_binomials() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    // x^m y^j/(1 + x³) with y³ = 1 + x³, so p = j/3 − 1.
    for (m, j, elementary) in [
        // (m + 1)/3 + p = 0
        (0, 2, true),
        (1, 1, true),
        // (m + 1)/3 = 1
        (2, 1, true),
        (2, 2, true),
        (0, 1, false),
        (1, 2, false),
    ] {
        let mut power = vec![0; m];
        power.push(1);
        let mut coefficients = vec![Fraction::zero(&k); 3];
        coefficients[j] = q(&k, &power, &[1, 0, 0, 1]);
        let integrand =
            AlgebraicIntegrand::with_root(&k, 3, q(&k, &[1, 0, 0, 1], &[1]), coefficients).unwrap();
        let found = integral(k, &integrand);
        assert_eq!(
            matches!(found, Integral::Elementary(_)),
            elementary,
            "m = {m}, j = {j}"
        );
        assert_eq!(
            matches!(found, Integral::NotElementary(_)),
            !elementary,
            "m = {m}, j = {j}"
        );
    }
}
