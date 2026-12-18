//! Dimension algebra laws and conversion round trips on generated cases.

use verin_units::Dimension;

use crate::support::*;

fn random_dimension(random: &mut Random) -> Dimension {
    let mut exponents = [0; 7];
    for exponent in &mut exponents {
        *exponent = random.exponent();
    }
    dimension_from(exponents)
}

#[test]
fn dimensions_form_an_abelian_group() {
    let _test = verin_test_support::start();
    let mut random = Random::new(0x5eed);
    for _ in 0..64 {
        let (a, b, c) = (
            random_dimension(&mut random),
            random_dimension(&mut random),
            random_dimension(&mut random),
        );
        assert_eq!(a.multiply(b), b.multiply(a));
        assert_eq!(a.multiply(b).multiply(c), a.multiply(b.multiply(c)));
        assert_eq!(a.multiply(Dimension::DIMENSIONLESS), a);
        assert!(a.divide(a).is_dimensionless());
        assert_eq!(a.power(2, 1), Some(a.multiply(a)));
        assert_eq!(a.power(2, 1).and_then(|square| square.power(1, 2)), Some(a));
        assert_eq!(Dimension::from_fact(a.to_fact().unwrap()), a);
    }
}

#[test]
fn constructed_products_have_the_product_of_dimensions() {
    with_ctx(|ctx| {
        let mut random = Random::new(7);
        let names = ["m", "kg", "s", "A", "K", "N", "J", "W", "V", "ohm"];
        for _ in 0..12 {
            let (first, second) = (
                names[random.below(names.len() as u64) as usize],
                names[random.below(names.len() as u64) as usize],
            );
            let (p, q) = (random.exponent(), random.exponent());
            let a = ctx.power(unit(ctx, first), int(ctx, p.into()))?;
            let b = ctx.power(unit(ctx, second), int(ctx, q.into()))?;
            let expected = dimension(ctx, a)
                .unwrap_or_default()
                .multiply(dimension(ctx, b).unwrap_or_default());
            let product = ctx.multiply(a, b)?;
            assert_eq!(dimension(ctx, product).unwrap_or_default(), expected);
        }
        Ok(())
    });
}

#[test]
fn conversions_round_trip_exactly() {
    with_ctx(|ctx| {
        let mut random = Random::new(11);
        let families: [&[&str]; 4] = [
            &["m", "km", "mm", "μm", "au", "nm"],
            &["s", "min", "h", "d", "ms"],
            &["J", "kJ", "eV", "MeV", "mJ"],
            &["L", "mL", "kL"],
        ];
        for _ in 0..8 {
            let family = families[random.below(4) as usize];
            let from = unit(ctx, family[random.below(family.len() as u64) as usize]);
            let to = unit(ctx, family[random.below(family.len() as u64) as usize]);
            let value = ctx.multiply(int(ctx, random.below(1000) as i64 + 1), from)?;
            let there = verin_units::convert_units(ctx, value, to)?;
            let back = verin_units::convert_units(ctx, there, from)?;
            assert_eq!(back, value);
        }
        Ok(())
    });
}
