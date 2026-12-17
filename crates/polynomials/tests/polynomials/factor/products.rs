use crate::support::{Generator, integer, polynomial, run};
use cedar_polynomials::IntegerPolynomial;

fn seeded_products(cases: usize, max_degree: u64, max_factors: u64) {
    let run = run();
    let mut generator = Generator::new(0xd1ce_cafe);
    for _ in 0..cases {
        let content = integer(-1 - generator.below(31) as i64);
        let mut input = IntegerPolynomial::constant(content.clone());
        let mut expected: Vec<(IntegerPolynomial, usize)> = Vec::new();
        for _ in 0..2 + generator.below(max_factors - 1) {
            // Eisenstein at 2 with odd leading coefficient. The constant
            // is ±2, so these are primitive, including nonmonic inputs.
            let degree = 1 + generator.below(max_degree) as usize;
            let mut coefficients = vec![if generator.coin() { 2 } else { -2 }];
            for _ in 1..degree {
                coefficients.push(2 * generator.below(17) as i64 - 16);
            }
            coefficients.push(1 + 2 * generator.below(6) as i64);
            let factor = polynomial(&coefficients);
            let multiplicity = 1 + generator.below(3) as usize;
            input = input
                .multiply(&factor.power(multiplicity as u32, &run).unwrap(), &run)
                .unwrap();
            if let Some((_, count)) = expected.iter_mut().find(|(p, _)| p == &factor) {
                *count += multiplicity;
            } else {
                expected.push((factor, multiplicity));
            }
        }
        expected.sort_by(|(a, _), (b, _)| {
            (a.degree(), a.coefficients()).cmp(&(b.degree(), b.coefficients()))
        });
        let result = input.factor(&run).unwrap();
        assert_eq!(result.content, content);
        assert_eq!(result.factors, expected);
        assert_eq!(result.evidence.len(), expected.len());
        assert!(result.check(&input, &run).unwrap());
        assert_eq!(result, input.factor(&run).unwrap());
    }
}

#[test]
fn small_seeded_product() {
    seeded_products(1, 2, 2);
}

#[test]
#[ignore = "slow: seeded nonmonic Eisenstein products with repeated factors"]
fn seeded_sweep() {
    seeded_products(100, 5, 5);
}

#[test]
#[ignore = "slow: lift through multiple machine words"]
fn large_nonmonic_leading_coefficients() {
    let run = run();
    let big = integer(2).power(150, &run).unwrap();
    let left = IntegerPolynomial::new(vec![integer(-1), big.clone()]);
    let right = IntegerPolynomial::new(vec![big, integer(3)]);
    let input = left.multiply(&right, &run).unwrap();
    let result = input.factor(&run).unwrap();
    assert_eq!(result.factors, vec![(left, 1), (right, 1)]);
    assert!(result.check(&input, &run).unwrap());
}
