use verin::*;

use crate::support::with_ctx;

#[test]
fn decimal_literals_keep_digits_beyond_binary_float_precision() {
    with_ctx(|ctx| {
        let literal = ctx.exact("-0.1000000000000000000001", ExactOptions::default())?;
        let ratio = ctx.parse(
            "-1000000000000000000001/10000000000000000000000",
            ParseOptions::default(),
        )?;
        assert_eq!(literal, ratio);
        assert_ne!(literal, ctx.exact("-0.1", ExactOptions::default())?);
        Ok(())
    });
}

/// A closed interval for a positive square root must straddle the radicand
/// after squaring its exact endpoints (no floating-point oracle needed).
#[test]
fn guaranteed_square_root_enclosures_hold_at_each_precision() {
    with_ctx(|ctx| {
        for (radicand, bits) in [(2, 6), (3, 12), (11, 28)] {
            let n = Integer::from_i64(radicand);
            let root = ctx.construct_builtin(BuiltinFunction::Sqrt, &[ctx.integer(n.clone())?])?;
            let value = ctx.numeric(
                root,
                NumericOptions {
                    bits: Some(Integer::from_i64(bits)),
                    digits: None,
                    ..Default::default()
                },
            )?;
            let interval = ctx.enclosure(value, EnclosureOptions::default())?;
            let NodeView::Call {
                arguments: [lo, hi, ..],
                ..
            } = ctx.view(interval)?
            else {
                panic!("expected an interval")
            };
            let number = |e| {
                Ok::<_, Error>(match ctx.view(e)? {
                    NodeView::Rational(r) => r.clone(),
                    NodeView::Integer(n) => Rational::from_integer(n.clone()),
                    _ => panic!("endpoint is not exact"),
                })
            };
            let (lo, hi) = (number(*lo)?, number(*hi)?);
            let exact = Rational::from_integer(n);
            assert!(lo.signum() > 0);
            assert!(lo.multiply(&lo, ctx.run())? <= exact);
            assert!(hi.multiply(&hi, ctx.run())? >= exact);
            assert!(
                hi.subtract(&lo, ctx.run())?
                    < Rational::new(Integer::ONE, Integer::from_i64(1 << bits), ctx.run())?
            );
        }
        Ok(())
    });
}

#[test]
fn adding_rounded_operands_uses_current_precision_once() {
    with_ctx(|ctx| {
        let value = |literal| {
            ctx.float(
                ctx.exact(literal, ExactOptions::default())?,
                FloatOptions {
                    bits: Some(Integer::from_i64(6)),
                    digits: None,
                    ..Default::default()
                },
            )
        };
        let (a, b) = (value("1.0")?, value("0.125")?);
        let settings = std::sync::Arc::new(Settings {
            precision_bits: 3,
            ..Settings::default()
        });
        ctx.with_settings(settings, |ctx| {
            let one = ctx.float(ctx.integer(Integer::ONE)?, FloatOptions::default())?;
            assert_eq!(ctx.add(a, b)?, one); // ties to an even mantissa
            Ok(())
        })
    });
}
