use verin_differential_equations::field::{
    ConstantField, ExtensionField, Field, ParameterField, integer_roots, roots,
};
use verin_differential_equations::polynomial::{self, Polynomial};

use crate::support::with_ctx;

fn integers<K: Field>(k: &K, values: &[i64]) -> Polynomial<K::Element> {
    Polynomial::new(
        k,
        values
            .iter()
            .map(|value| k.integer(*value).unwrap())
            .collect(),
    )
}

#[test]
fn translation_is_composition() {
    with_ctx(|ctx| {
        let k = ParameterField::new(ctx, 0);
        // (x + 2)³ - 1
        let moved = polynomial::translate(&k, &integers(&k, &[-1, 0, 0, 1]), &k.integer(2)?)?;
        assert_eq!(moved, integers(&k, &[7, 12, 6, 1]));
        Ok(())
    });
}

#[test]
fn roots_in_the_field_are_told_from_others() {
    with_ctx(|ctx| {
        let k = ParameterField::new(ctx, 0);
        // (x - 3)² (x + 1) (x² - 2)
        let mut p = integers(&k, &[-2, 0, 1]);
        for root in [3, 3, -1] {
            p = polynomial::multiply(&k, &p, &integers(&k, &[-root, 1]))?;
        }
        let (found, others) = roots(&k, &p)?;
        assert_eq!(found.len(), 2);
        assert!(others);
        assert_eq!(integer_roots(&k, &p)?, [-1, 3]);
        Ok(())
    });
}

#[test]
#[ignore = "slow: a norm and its factors"]
fn a_polynomial_splits_over_its_extension() {
    with_ctx(|ctx| {
        let k = ParameterField::new(ctx, 0);
        let modulus = integers(&k, &[-2, 0, 1]);
        let extension = ExtensionField::new(&k, &modulus)?;
        // x⁴ - 4 = (x - √2)(x + √2)(x² + 2)
        let factors = extension.factor(&integers(&extension, &[-4, 0, 0, 0, 1]))?;
        let mut degrees: Vec<usize> = factors.iter().map(|(p, _)| p.degree_or_zero()).collect();
        degrees.sort_unstable();
        assert_eq!(degrees, [1, 1, 2]);
        // The trace of √2 is zero, and that of 1 is the degree.
        assert!(k.is_zero(&extension.trace(&extension.generator()?)?));
        assert_eq!(extension.trace(&extension.one())?, k.integer(2)?);
        Ok(())
    });
}
