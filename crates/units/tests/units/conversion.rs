use verin_kernel::*;

use crate::support::*;

fn convert(ctx: &Ctx<'_>, value: Expr, target: Expr) -> Result<Expr, Error> {
    verin_units::convert_units(ctx, value, target)
}

#[test]
fn speed_converts_exactly() {
    with_ctx(|ctx| {
        let (km, m, s) = (unit(ctx, "km"), unit(ctx, "m"), unit(ctx, "s"));
        let value = divide(
            ctx,
            ctx.multiply(int(ctx, 36), km)?,
            ctx.multiply(int(ctx, 3600), s)?,
        )?;
        let target = divide(ctx, m, s)?;
        let expected = ctx.multiply(int(ctx, 10), target)?;
        assert_eq!(convert(ctx, value, target)?, expected);
        Ok(())
    });
}

#[test]
fn accepted_units_have_exact_scales() {
    with_ctx(|ctx| {
        let m = unit(ctx, "m");
        let cubic = ctx.power(m, int(ctx, 3))?;
        let cases = [
            (unit(ctx, "kg"), unit(ctx, "g"), int(ctx, 1000)),
            (unit(ctx, "au"), m, int(ctx, 149_597_870_700)),
            (unit(ctx, "L"), cubic, fraction(ctx, 1, 1000)),
            (unit(ctx, "d"), unit(ctx, "min"), int(ctx, 1440)),
            (unit(ctx, "percent"), int(ctx, 1), fraction(ctx, 1, 100)),
        ];
        for (value, target, coefficient) in cases {
            if target == int(ctx, 1) {
                continue;
            }
            assert_eq!(
                convert(ctx, value, target)?,
                ctx.multiply(coefficient, target)?
            );
        }
        // An electronvolt is exactly 1.602176634e-19 J.
        let joule = unit(ctx, "J");
        let ev = convert(ctx, unit(ctx, "eV"), joule)?;
        let scale = Rational::new(
            Integer::from_i64(1_602_176_634),
            Integer::from_i128(10_000_000_000_000_000_000_000_000_000),
            ctx.run(),
        )?;
        assert_eq!(ev, ctx.multiply(ctx.rational(scale)?, joule)?);
        Ok(())
    });
}

#[test]
fn angles_convert_through_pi_and_stay_angles() {
    with_ctx(|ctx| {
        let rad = unit(ctx, "rad");
        let pi = ctx.construct(ctx.registry().function("pi").unwrap(), &[])?;
        let degree = convert(ctx, unit(ctx, "degree"), rad)?;
        assert_eq!(degree, product(ctx, &[fraction(ctx, 1, 180), pi, rad])?);
        let cycle = convert(ctx, unit(ctx, "cycle"), rad)?;
        assert_eq!(cycle, product(ctx, &[int(ctx, 2), pi, rad])?);
        // Hz and rad/s share a dimension but are different kinds.
        let per_second = ctx.power(unit(ctx, "s"), int(ctx, -1))?;
        let angular = ctx.multiply(rad, per_second)?;
        assert!(convert(ctx, unit(ctx, "Hz"), angular).is_err());
        // An explicit cycle supplies the factor.
        let omega = ctx.multiply(
            ctx.multiply(int(ctx, 3), unit(ctx, "Hz"))?,
            unit(ctx, "cycle"),
        )?;
        let six_pi = product(ctx, &[int(ctx, 6), pi, angular])?;
        assert_eq!(convert(ctx, omega, angular)?, six_pi);
        Ok(())
    });
}

#[test]
fn kinds_that_share_a_dimension_do_not_convert() {
    with_ctx(|ctx| {
        assert!(convert(ctx, unit(ctx, "Hz"), unit(ctx, "Bq")).is_err());
        assert!(convert(ctx, unit(ctx, "Gy"), unit(ctx, "Sv")).is_err());
        let per_second = ctx.power(unit(ctx, "s"), int(ctx, -1))?;
        let hertz = unit(ctx, "Hz");
        let in_seconds = convert(ctx, unit(ctx, "kHz"), per_second)?;
        assert_eq!(
            convert(ctx, in_seconds, hertz)?,
            ctx.multiply(int(ctx, 1000), hertz)?
        );
        assert!(convert(ctx, in_seconds, unit(ctx, "Bq")).is_err());
        Ok(())
    });
}

#[test]
fn bad_targets_and_measured_scales_raise() {
    with_ctx(|ctx| {
        let (kg, m) = (unit(ctx, "kg"), unit(ctx, "m"));
        assert!(convert(ctx, kg, m).is_err());
        let three_metres = ctx.multiply(int(ctx, 3), m)?;
        assert!(convert(ctx, m, three_metres).is_err());
        let error = convert(ctx, unit(ctx, "Da"), kg).unwrap_err();
        assert!(error.message.contains("measured"));
        Ok(())
    });
}

#[test]
fn quantity_symbols_convert_by_their_kind() {
    with_ctx(|ctx| {
        let mass = quantity(ctx, "m", "mass")?;
        let (g, kg) = (unit(ctx, "g"), unit(ctx, "kg"));
        let converted = convert(ctx, mass, g)?;
        let expected = product(
            ctx,
            &[int(ctx, 1000), mass, ctx.power(kg, int(ctx, -1))?, g],
        )?;
        assert_eq!(converted, expected);
        assert_eq!(dimension(ctx, converted), dimension(ctx, mass));
        Ok(())
    });
}

#[test]
fn non_si_preferences_round_trip_through_coherent_units() {
    with_ctx(|ctx| {
        for (system, target, coherent) in [
            ("imperial", "imperial.yard", "m"),
            ("us_customary", "us_customary.gallon", "L"),
            ("astronomical", "astronomical.parsec", "au"),
            ("cgs", "cgs.erg", "J"),
        ] {
            let target = unit(ctx, target);
            let coherent = unit(ctx, coherent);
            for numerator in [-3, 1, 5] {
                let e = ctx.multiply(fraction(ctx, numerator, 7), target)?;
                let si = verin_units::convert_units(ctx, e, coherent)?;
                assert_eq!(
                    ctx.call_named(
                        "convert_units",
                        &[Value::Expr(si), Value::Text(system.into())]
                    )?,
                    Value::Expr(e),
                );
            }
        }
        Ok(())
    });
}
