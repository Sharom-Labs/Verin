//! The `root` function: facts and enclosures.

use cedar::*;

use crate::support::*;

#[test]
fn real_roots_know_their_sign() {
    with_ctx(|ctx| {
        let positive = root_of(ctx, "x^3 - x - 1", 0)?;
        let facts = ctx.facts(positive)?;
        assert!(facts.bits.contains(FactBits::POSITIVE));
        assert!(facts.domain.standard.contains(StandardDomain::REALS));
        let negative = root_of(ctx, "x^3 - x + 1", 0)?;
        assert!(ctx.facts(negative)?.bits.contains(FactBits::NEGATIVE));
        let complex = root_of(ctx, "x^3 - x - 1", 1)?;
        let facts = ctx.facts(complex)?;
        assert!(!facts.domain.standard.contains(StandardDomain::REALS));
        assert!(facts.bits.contains(FactBits::NONZERO));
        Ok(())
    });
}

/// The constant enclosure of a root node at `precision` bits, as
/// (midpoint mantissa, exponent, radius mantissa, exponent) per part.
fn enclosure(ctx: &Ctx<'_>, root: Expr, precision: i64) -> Vec<Integer> {
    let function = ctx.registry().function("root").unwrap();
    let key = ctx.registry().property_key("constant_enclosure").unwrap();
    let Some(PropertyValue::Native(hook)) = ctx.property(function, key) else {
        panic!("root has no constant enclosure");
    };
    let Value::List(parts) = hook(
        ctx,
        &[
            Value::Integer(Integer::from_i64(precision)),
            Value::Expr(root),
        ],
    )
    .unwrap() else {
        panic!("not a box");
    };
    parts
        .into_iter()
        .map(|part| match part {
            Value::Integer(value) => value,
            _ => panic!("not an integer"),
        })
        .collect()
}

#[test]
fn enclosures_contain_the_plastic_number() {
    with_ctx(|ctx| {
        // 1.3247179572447460...
        let root = root_of(ctx, "x^3 - x - 1", 0)?;
        let parts = enclosure(ctx, root, 60);
        let exponent = parts[1].to_i64().unwrap();
        assert_eq!(exponent, -62);
        let middle = parts[0].to_i128().unwrap() as f64 * 2f64.powi(-62);
        assert!((middle - 1.324_717_957_244_746).abs() < 1e-15);
        assert!(parts[4].is_zero() && parts[6].is_zero());
        Ok(())
    });
}
