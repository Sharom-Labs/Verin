use crate::support::{polynomial, run};
use cedar_polynomials::IrreducibilityEvidence;

// Minimal polynomials of sums of square roots of the first k primes.
// The Galois group has exponent two, so no single good prime proves
// irreducibility: modular factors have degree at most two.
const FOUR: &[i64] = &[
    46225, 0, -5596840, 0, 13950764, 0, -7453176, 0, 1513334, 0, -141912, 0, 6476, 0, -136, 0, 1,
];
const FIVE: &[i64] = &[
    2000989041197056,
    0,
    -44660812492570624,
    0,
    183876928237731840,
    0,
    -255690851718529024,
    0,
    172580952324702208,
    0,
    -65892492886671360,
    0,
    15459151516270592,
    0,
    -2349014746136576,
    0,
    239210760462336,
    0,
    -16665641517056,
    0,
    801918722048,
    0,
    -26625650688,
    0,
    602397952,
    0,
    -9028096,
    0,
    84864,
    0,
    -448,
    0,
    1,
];

#[test]
#[ignore = "slow: exhaustive recombination of many quadratic modular factors"]
fn irreducible_despite_splitting_at_every_prime() {
    let run = run();
    for coefficients in [FOUR, FIVE] {
        let input = polynomial(coefficients);
        let result = input.factor(&run).unwrap();
        assert!(result.check(&input, &run).unwrap());
        assert_eq!(result.factors, vec![(input, 1)]);
        assert!(matches!(
            result.evidence.as_slice(),
            [IrreducibilityEvidence::Recombination { .. }]
        ));
    }
}

#[test]
#[ignore = "slow: recombine multiple leaves on both sides of a split"]
fn product_of_two_multiquadratic_fields() {
    let run = run();
    let left = polynomial(&[1, 0, -10, 0, 1]);
    let right = polynomial(&[576, 0, -960, 0, 352, 0, -40, 0, 1]);
    let input = left.multiply(&right, &run).unwrap();
    let result = input.factor(&run).unwrap();
    assert_eq!(result.factors, vec![(left, 1), (right, 1)]);
    assert!(result.check(&input, &run).unwrap());
}
