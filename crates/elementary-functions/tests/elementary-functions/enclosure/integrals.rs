use super::{boxes, with_ctx};
use verin_arithmetic::Dyadic;

#[test]
#[ignore = "slow: verifies both logarithmic branch boundaries at high precision"]
fn exponential_and_logarithmic_integrals_do_not_enclose_across_the_pv_segment() {
    with_ctx(|ctx| {
        for (function, value) in [
            ("exponential_integral", "-1"),
            ("logarithmic_integral", "0.5"),
        ] {
            let crossing = boxes::vertical(ctx, value, -1, 1);
            assert!(boxes::is_not_determined(&boxes::single(
                ctx, function, &crossing, 48
            )));
            let upper = boxes::point(ctx, value, "0.00000095367431640625");
            let lower = boxes::point(ctx, value, "-0.00000095367431640625");
            let upper = boxes::single(ctx, function, &upper, 48)?;
            let lower = boxes::single(ctx, function, &lower, 48)?;
            for part in [upper.imaginary, lower.imaginary.negate()] {
                let low = part.midpoint().subtract(part.radius())?;
                let high = part.midpoint().add(part.radius())?;
                assert!(low > Dyadic::ONE.add(&Dyadic::power_of_two(1))?);
                assert!(high < Dyadic::power_of_two(2));
            }
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: verifies high-precision complex enclosures on both cosine cuts"]
fn cosine_integrals_take_the_upper_boundary_value_on_the_negative_axis() {
    with_ctx(|ctx| {
        // mpmath 1.3.0 at 75 digits. The imaginary part is +π on the axis.
        let pi = "3.141592653589793238462643383279502884197169399375105820975";
        for (name, real) in [
            (
                "cosine_integral",
                "0.337403922900968134662646203889150769997578032585731894802",
            ),
            (
                "hyperbolic_cosine_integral",
                "0.837866940980208240894678579435756309993006644162899692034",
            ),
        ] {
            boxes::check(ctx, &(name, "-1", "0", real, pi), 48);
        }
        Ok(())
    });
}

#[test]
fn fresnel_integrals_use_the_same_normalization_on_the_imaginary_axis() {
    with_ctx(|ctx| {
        // F_C(i) = i F_C(1), F_S(i) = -i F_S(1). The zero real part is exact.
        boxes::check(
            ctx,
            &(
                "fresnel_sine",
                "0",
                "1",
                "0",
                "-0.438259147390354766076756696625152637493786572452416567334",
            ),
            48,
        );
        boxes::check(
            ctx,
            &(
                "fresnel_cosine",
                "0",
                "1",
                "0",
                "0.779893400376822829474206413652690136630625708136320960103",
            ),
            48,
        );
        Ok(())
    });
}
