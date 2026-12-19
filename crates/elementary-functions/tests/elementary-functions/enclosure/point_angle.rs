//! `arctan(x=x, y=y) = arg(x + iy)`: every quadrant, the axes, the cut, and
//! the refusals.

use verin_arithmetic::{Ball, Dyadic};

use super::boxes::*;
use crate::*;

/// (y, x, arctan(x=x, y=y)), from mpmath 1.3 at 70 digits.
const ANGLES: &[(&str, &str, &str)] = &[
    (
        "1",
        "1",
        "0.785398163397448309615660845819875721049292349843776455243736",
    ),
    (
        "1",
        "-1",
        "2.356194490192344928846982537459627163147877049531329365731208",
    ),
    (
        "-1",
        "-1",
        "-2.356194490192344928846982537459627163147877049531329365731208",
    ),
    (
        "-1",
        "1",
        "-0.785398163397448309615660845819875721049292349843776455243736",
    ),
    ("0", "1", "0"),
    (
        "0",
        "-1",
        "3.141592653589793238462643383279502884197169399375105820974945",
    ),
    (
        "1",
        "0",
        "1.570796326794896619231321691639751442098584699687552910487472",
    ),
    (
        "-1",
        "0",
        "-1.570796326794896619231321691639751442098584699687552910487472",
    ),
    (
        "-3",
        "-0.25",
        "-1.653937558683337849141990006290532739629716040315572336722100",
    ),
];

fn angle(ctx: &Ctx<'_>, y: Region, x: Region) -> Result<Region, Error> {
    named(ctx, "arctan_xy", &[x, y], 64)
}

#[test]
fn arctan2_contains_references() {
    with_ctx(|ctx| {
        for (y, x, value) in ANGLES {
            let result = angle(ctx, point(ctx, y, "0"), point(ctx, x, "0"))?;
            assert!(
                holds(&result.real, value),
                "arctan(x={x}, y={y}): {result:?}"
            );
            assert!(result.narrower_than(56) && result.imaginary.is_exact());
            if *value == "0" {
                assert!(result.real.is_exact() && result.real.midpoint().is_zero());
            }
        }
        Ok(())
    })
}

#[test]
fn arctan2_refuses_where_undecided_or_undefined() {
    with_ctx(|ctx| {
        let zero = point(ctx, "0", "0");
        let one = point(ctx, "1", "0");
        let minus_one = point(ctx, "-1", "0");
        // Undefined at the origin and for a nowhere-real argument.
        assert!(is_undefined_box(&angle(ctx, zero.clone(), zero.clone())));
        assert!(is_undefined_box(&angle(
            ctx,
            point(ctx, "0", "1"),
            one.clone()
        )));
        assert!(is_undefined_box(&angle(
            ctx,
            one.clone(),
            point(ctx, "1", "1")
        )));
        // Undecided: an imaginary part around zero, a box around the origin,
        // a box across the cut.
        let fuzzy = vertical(ctx, "1", -1, 1);
        assert!(is_not_determined(&angle(ctx, fuzzy, one.clone())));
        let small = Region::real(Ball::new(Dyadic::ZERO, &Dyadic::power_of_two(-20)).unwrap());
        assert!(is_not_determined(&angle(ctx, small.clone(), small.clone())));
        assert!(is_not_determined(&angle(ctx, small, minus_one.clone())));
        // y in [0, 2^-20] with x = -1 reaches the cut from above: about π.
        let upper =
            Region::real(Ball::new(Dyadic::power_of_two(-21), &Dyadic::power_of_two(-21)).unwrap());
        let value = angle(ctx, upper, minus_one)?;
        assert!(holds(&value.real, ANGLES[5].2) && value.narrower_than(18));
        Ok(())
    })
}

#[test]
fn point_angle_enclosures_agree_in_each_quadrant() {
    with_ctx(|ctx| {
        // Deterministic dyadic samples on both sides of the quadrant boundaries.
        let mut state = 901_u32;
        let mut sample = || {
            state = state.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
            f64::from((state >> 24) + 1) / 64.0
        };
        for (sx, sy) in [(1., 1.), (-1., 1.), (-1., -1.), (1., -1.)] {
            for _ in 0..4 {
                let (x, y) = (sx * sample(), sy * sample());
                let actual = angle(
                    ctx,
                    point(ctx, &y.to_string(), "0"),
                    point(ctx, &x.to_string(), "0"),
                )?;
                // Float reference is not exact: allow 2^-43 around it, much
                // smaller than the distance between the different branches.
                let reference = Region {
                    real: interval(ctx, &format!("{:.17}", y.atan2(x)), -43),
                    imaginary: Ball::from_dyadic(Dyadic::ZERO),
                };
                assert!(
                    actual.overlaps(&reference) && actual.narrower_than(56),
                    "({x}, {y}): {actual:?}"
                );
            }
        }
        Ok(())
    })
}
