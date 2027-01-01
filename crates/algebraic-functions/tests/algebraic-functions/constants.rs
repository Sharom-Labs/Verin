use verin_algebraic_functions::{
    Field, NumberField, Polynomial, RationalField, factor_over, integer_relations, polynomial,
    splitting_field,
};
use verin_arithmetic::Integer;
use verin_execution::Run;

use crate::support::{Generator, p, rational};

#[test]
fn elements_of_a_number_field_have_inverses() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    let field = NumberField::new(k, &p(&k, &[-2, 0, 0, 1])).unwrap();
    let mut random = Generator::new(1);
    for _ in 0..20 {
        let a = random.nonzero_polynomial(&k, 2);
        let product = field.multiply(&a, &field.inverse(&a).unwrap()).unwrap();
        assert_eq!(product, field.one());
    }
}

#[test]
fn the_rationals_are_a_number_field_of_degree_one() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    let field = NumberField::trivial(k);
    assert_eq!(field.degree(), 1);
    assert!(field.generator().unwrap().is_zero());
    let third = field.embed(&rational(1, 3, &k));
    assert_eq!(field.inverse(&third).unwrap(), p(&k, &[3]));
}

#[test]
fn the_resultant_of_two_products_is_the_product_of_differences() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    // (x − 1)(x − 2) and 3 (x − 4): 3² (1 − 4)(2 − 4).
    let value = polynomial::resultant(&k, &p(&k, &[2, -3, 1]), &p(&k, &[-12, 3])).unwrap();
    assert_eq!(value, rational(54, 1, &k));
    // Exchanging arguments of odd degrees changes the sign.
    let a = p(&k, &[1, 0, 0, 2]);
    let b = p(&k, &[5, 1]);
    let forward = polynomial::resultant(&k, &a, &b).unwrap();
    let backward = polynomial::resultant(&k, &b, &a).unwrap();
    assert_eq!(forward, backward.negate());
}

#[test]
#[ignore = "slow: random number fields"]
fn factors_over_a_number_field_multiply_to_the_polynomial() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    // x⁴ + 1 over ℚ(i) is (x² + i)(x² − i).
    let field = NumberField::new(k, &p(&k, &[1, 0, 1])).unwrap();
    let whole = field.embed_polynomial(&p(&k, &[1, 0, 0, 0, 1]));
    let factors = factor_over(&field, &whole).unwrap();
    assert_eq!(factors.len(), 2);
    let product = polynomial::multiply(&field, &factors[0], &factors[1]).unwrap();
    assert_eq!(product, whole);
    // x² − 2 stays irreducible.
    let other = field.embed_polynomial(&p(&k, &[-2, 0, 1]));
    assert_eq!(factor_over(&field, &other).unwrap(), vec![other]);
}

#[test]
#[ignore = "slow: random number fields"]
fn a_splitting_field_contains_every_root() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    for (modulus, degree) in [(&[-2_i64, 0, 0, 1][..], 6), (&[1, 0, 0, 1][..], 2)] {
        let polynomials = [p(&k, modulus)];
        let polynomials = polynomials
            .iter()
            .flat_map(|whole| {
                let rationals = NumberField::trivial(k);
                factor_over(&rationals, &rationals.embed_polynomial(whole)).unwrap()
            })
            .map(|factor| {
                let constants = factor.coefficients().iter();
                Polynomial::new(&k, constants.map(|c| c.coefficient(&k, 0)).collect())
            })
            .collect::<Vec<_>>();
        let Ok(splitting) = splitting_field(&k, &polynomials, 8).unwrap() else {
            panic!("the field is within the limit");
        };
        assert_eq!(splitting.field.degree(), degree);
        for (polynomial, roots) in polynomials.iter().zip(&splitting.roots) {
            assert_eq!(roots.len(), polynomial.degree_or_zero());
            let embedded = splitting.field.embed_polynomial(polynomial);
            for root in roots {
                let value = polynomial::evaluate(&splitting.field, &embedded, root).unwrap();
                assert!(value.is_zero());
            }
        }
    }
}

#[test]
#[ignore = "slow: random number fields"]
fn a_splitting_field_above_the_limit_is_reported() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    let found = splitting_field(&k, &[p(&k, &[-2, 0, 0, 1])], 5).unwrap();
    assert_eq!(found.err(), Some(6));
}

#[test]
fn relations_over_the_integers_give_the_vectors_back() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    let mut random = Generator::new(2);
    for _ in 0..20 {
        let vectors: Vec<Vec<_>> = (0..4)
            .map(|_| {
                (0..3)
                    .map(|_| {
                        let denominator = random.between(1, 4);
                        rational(random.between(-5, 5), denominator, &k)
                    })
                    .collect()
            })
            .collect();
        let found = integer_relations(&vectors, &run).unwrap();
        assert!(found.basis.len() <= 3);
        for (vector, multiplicities) in vectors.iter().zip(&found.multiplicities) {
            for (index, entry) in vector.iter().enumerate() {
                let mut sum = k.zero();
                for (basis, multiplicity) in found.basis.iter().zip(multiplicities) {
                    let factor = verin_arithmetic::Rational::from_integer(multiplicity.clone());
                    let term = k.multiply(&basis[index], &factor).unwrap();
                    sum = k.add(&sum, &term).unwrap();
                }
                assert_eq!(&sum, entry);
            }
        }
    }
}

#[test]
fn a_half_and_a_third_generate_the_sixths() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    let vectors = [vec![rational(1, 2, &k)], vec![rational(1, 3, &k)]];
    let found = integer_relations(&vectors, &run).unwrap();
    assert_eq!(found.basis.len(), 1);
    assert_eq!(found.basis[0][0].abs(), rational(1, 6, &k));
    let multiplicities: Vec<_> = found
        .multiplicities
        .iter()
        .map(|row| row[0].abs())
        .collect();
    assert_eq!(
        multiplicities,
        vec![Integer::from_i64(3), Integer::from_i64(2)]
    );
}

#[test]
fn multiplicities_are_small() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    // Determinant 1, so the two vectors are a basis themselves.
    let vectors: Vec<Vec<_>> = [[1_333, 407], [8_486, 2_591], [-1_333, -407]]
        .iter()
        .map(|vector| vector.iter().map(|&entry| rational(entry, 1, &k)).collect())
        .collect();
    let found = integer_relations(&vectors, &run).unwrap();
    assert_eq!(found.basis.len(), 2);
    for multiplicity in found.multiplicities.iter().flatten() {
        assert!(multiplicity.abs() <= Integer::ONE);
    }
}

#[test]
#[ignore = "slow: random number fields"]
fn a_common_divisor_over_a_number_field() {
    let run = Run::unlimited();
    let k = RationalField::new(&run);
    let mut random = Generator::new(5);
    for modulus in [&[-2, 0, 0, 1][..], &[1, 0, -10, 0, 1]] {
        let field = NumberField::new(k, &p(&k, modulus)).unwrap();
        let mut draw = |degree: usize| {
            let mut coefficients: Vec<_> = (0..degree)
                .map(|_| {
                    field
                        .reduce(&random.polynomial(&k, field.degree() - 1))
                        .unwrap()
                })
                .collect();
            coefficients.push(field.integer(3).unwrap());
            Polynomial::new(&field, coefficients)
        };
        for _ in 0..4 {
            let (common, a, b) = (draw(3), draw(2), draw(3));
            let found = polynomial::gcd(
                &field,
                &polynomial::multiply(&field, &common, &a).unwrap(),
                &polynomial::multiply(&field, &common, &b).unwrap(),
            )
            .unwrap();
            // Euclid's algorithm, which is used below degree 3, for the
            // rest.
            let rest = polynomial::gcd(&field, &a, &b).unwrap();
            let expected = polynomial::multiply(&field, &common, &rest).unwrap();
            assert_eq!(found, polynomial::monic(&field, &expected).unwrap());
        }
    }
}
