use verin_arithmetic::{Integer, Rational};
use verin_polynomials::IntegerPolynomial;

use super::power_of_two;
use crate::support::{rational, run};

/// The primitive sign of the discriminant is deliberately tiny relative to
/// the coefficients. Translation by -1 also makes both evaluation points
/// negative, exercising the reversal of directed Horner bounds.
fn check_near_double_root(exponent: u64, bits: u64) {
    let _guard = verin_test_support::start();
    let run = run();
    let leading = Integer::ONE.shift_left(2 * exponent);
    let linear = leading.shift_left(1);
    let two = Integer::from_i64(2);
    let p = IntegerPolynomial::new(vec![
        leading.subtract(&two),
        linear.clone(),
        leading.clone(),
    ]);
    let miss = IntegerPolynomial::new(vec![leading.add(&two), linear, leading]);
    // 2^(2k)(x+1)^2+2 is strictly positive, while changing +2 to
    // -2 gives exactly one zero on each side of -1.
    assert!(miss.isolate_real_roots(&run).unwrap().is_empty());
    let coarse = p.isolate_real_roots(&run).unwrap();
    assert_eq!(coarse.len(), 2);
    let minus_one = rational(-1, 1);
    assert!(coarse[0].upper <= minus_one && minus_one <= coarse[1].lower);
    let unit = power_of_two(exponent);
    let target = Rational::ONE.divide(&power_of_two(bits), &run).unwrap();
    let rescale = |x: &Rational| {
        x.add(&Rational::ONE, &run)
            .unwrap()
            .multiply(&unit, &run)
            .unwrap()
    };
    for (original, side) in coarse.iter().zip([-1, 1]) {
        let refined = p.refine_real_root(original, bits, &run).unwrap();
        assert!(
            original.lower <= refined.lower
                && refined.lower < refined.upper
                && refined.upper <= original.upper
        );
        assert!(refined.upper.subtract(&refined.lower, &run).unwrap() <= target);
        let lo = rescale(&refined.lower);
        let hi = rescale(&refined.upper);
        assert_eq!(lo.signum(), side);
        assert_eq!(hi.signum(), side);
        let (inside, outside) = if side < 0 { (hi, lo) } else { (lo, hi) };
        let two = rational(2, 1);
        assert!(inside.multiply(&inside, &run).unwrap() < two);
        assert!(outside.multiply(&outside, &run).unwrap() > two);
    }
}

#[test]
fn refinement_separates_a_near_double_root_from_a_near_complex_pair() {
    check_near_double_root(12, 520);
}

#[test]
#[ignore = "slow: isolation of roots separated by less than 2^-268"]
fn refinement_certifies_a_cluster_with_hundreds_of_bits_of_cancellation() {
    check_near_double_root(270, 768);
}
