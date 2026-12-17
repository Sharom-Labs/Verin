use crate::support::{polynomial, run};
use cedar_polynomials::IntegerPolynomial;

// Φ₁ through Φ₃₀, constant first. The factorization of x^n - 1 contains
// exactly the entries whose index divides n, each once.
const CYCLOTOMIC: &[&[i64]] = &[
    &[-1, 1],
    &[1, 1],
    &[1, 1, 1],
    &[1, 0, 1],
    &[1, 1, 1, 1, 1],
    &[1, -1, 1],
    &[1, 1, 1, 1, 1, 1, 1],
    &[1, 0, 0, 0, 1],
    &[1, 0, 0, 1, 0, 0, 1],
    &[1, -1, 1, -1, 1],
    &[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    &[1, 0, -1, 0, 1],
    &[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    &[1, -1, 1, -1, 1, -1, 1],
    &[1, -1, 0, 1, -1, 1, 0, -1, 1],
    &[1, 0, 0, 0, 0, 0, 0, 0, 1],
    &[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    &[1, 0, 0, -1, 0, 0, 1],
    &[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    &[1, 0, -1, 0, 1, 0, -1, 0, 1],
    &[1, -1, 0, 1, -1, 0, 1, 0, -1, 1, 0, -1, 1],
    &[1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1],
    &[
        1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    ],
    &[1, 0, 0, 0, -1, 0, 0, 0, 1],
    &[
        1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1,
    ],
    &[1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1],
    &[1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    &[1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1],
    &[
        1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    ],
    &[1, 1, 0, -1, -1, -1, 0, 1, 1],
];

#[test]
#[ignore = "slow: thirty complete cyclotomic factorizations"]
fn roots_of_unity_through_degree_thirty() {
    let run = run();
    let one = polynomial(&[1]);
    for degree in 1..=30 {
        let input = one.shift(degree).subtract(&one);
        let result = input.factor(&run).unwrap();
        assert!(result.check(&input, &run).unwrap());
        let mut expected: Vec<(IntegerPolynomial, usize)> = (1..=degree)
            .filter(|index| degree % index == 0)
            .map(|index| (polynomial(CYCLOTOMIC[index - 1]), 1))
            .collect();
        expected.sort_by(|(a, _), (b, _)| {
            (a.degree(), a.coefficients()).cmp(&(b.degree(), b.coefficients()))
        });
        assert_eq!(result.factors, expected, "degree {degree}");
    }
}
