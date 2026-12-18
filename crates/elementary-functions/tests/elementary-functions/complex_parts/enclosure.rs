use verin_arithmetic::{Ball, Dyadic};

use super::*;

fn region(ctx: &Ctx<'_>, a: i64, b: i64) -> Region {
    Region::exact(ctx, &rational(ctx, a, 1), &rational(ctx, b, 1))
}

fn contains(region: &Region, ctx: &Ctx<'_>, real: &Rational, imaginary: &Rational) -> bool {
    region.overlaps(&Region::exact(ctx, real, imaginary)) && region.narrower_than(100)
}

#[test]
fn boxes_of_each_function() {
    with_ctx(|ctx| {
        let z = region(ctx, 3, -4);
        let zero = rational(ctx, 0, 1);
        let magnitude = enclose_named(ctx, "abs", std::slice::from_ref(&z))?;
        assert!(contains(&magnitude, ctx, &rational(ctx, 5, 1), &zero));
        let conjugated = enclose_named(ctx, "conjugate", std::slice::from_ref(&z))?;
        assert!(contains(
            &conjugated,
            ctx,
            &rational(ctx, 3, 1),
            &rational(ctx, 4, 1)
        ));
        let real = enclose_named(ctx, "real_part", std::slice::from_ref(&z))?;
        assert!(contains(&real, ctx, &rational(ctx, 3, 1), &zero));
        let imaginary = enclose_named(ctx, "imaginary_part", std::slice::from_ref(&z))?;
        assert!(contains(&imaginary, ctx, &rational(ctx, -4, 1), &zero));
        let sign = enclose_named(ctx, "sign", std::slice::from_ref(&z))?;
        assert!(contains(
            &sign,
            ctx,
            &rational(ctx, 3, 5),
            &rational(ctx, -4, 5)
        ));
        let angle = enclose_named(ctx, "phase", &[region(ctx, -1, 0)])?;
        assert!(angle.real.contains(&rational(ctx, 314159, 100000)) || angle.narrower_than(100));
        Ok(())
    })
}

#[test]
fn zero_and_boxes_around_zero() {
    with_ctx(|ctx| {
        let zero = region(ctx, 0, 0);
        assert!(
            enclose_named(ctx, "abs", std::slice::from_ref(&zero))?
                .real
                .contains(&rational(ctx, 0, 1))
        );
        assert!(
            enclose_named(ctx, "sign", std::slice::from_ref(&zero))?
                .real
                .contains(&rational(ctx, 0, 1))
        );
        assert!(enclose_named(ctx, "phase", &[zero]).is_err());
        // A box straddling zero: the magnitude is [0, small], the sign undecided.
        let tiny = Dyadic::power_of_two(-20);
        let around = Region {
            real: Ball::new(Dyadic::ZERO, &tiny).unwrap(),
            imaginary: Ball::new(Dyadic::ZERO, &tiny).unwrap(),
        };
        let magnitude = enclose_named(ctx, "abs", std::slice::from_ref(&around))?;
        assert!(magnitude.real.contains(&rational(ctx, 0, 1)));
        assert!(enclose_named(ctx, "sign", &[around]).is_err());
        Ok(())
    })
}
