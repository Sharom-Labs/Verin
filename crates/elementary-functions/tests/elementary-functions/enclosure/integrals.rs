use super::{boxes, with_ctx};
use verin_arithmetic::Dyadic;

#[test]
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
