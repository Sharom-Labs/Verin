//! Verify high-precision roots by exact inequalities, not by another root.

use super::*;
use verin_arithmetic::{Ball, Dyadic};

const BITS: u64 = 2_048;

fn endpoints(x: &Ball) -> (Dyadic, Dyadic) {
    (
        x.midpoint().subtract(x.radius()).unwrap(),
        x.midpoint().add(x.radius()).unwrap(),
    )
}

fn reference_real_root(ctx: &Ctx<'_>, bits: u64, radius: Dyadic) -> Result<(), Error> {
    let midpoint = Dyadic::from_parts(Integer::from_i64(5), -2)?;
    let id = ctx.registry().function("sqrt").unwrap();
    let input = Ball::new(midpoint, &radius)?;
    let image = enclose(ctx, id, &[Region::real(input.clone())], bits)?;
    assert!(image.narrower_than(bits as i64 - 8));
    let (a, b) = endpoints(&input);
    let (l, h) = endpoints(&image.real);
    assert!(l.signum() > 0);
    assert!(l.multiply(&l, ctx.run())? <= a);
    assert!(h.multiply(&h, ctx.run())? >= b);
    Ok(())
}

#[test]
fn high_precision_real_square_root_bounds_both_input_endpoints() {
    with_ctx(|ctx| reference_real_root(ctx, BITS, Dyadic::power_of_two(-(BITS as i64) + 4)));
}

#[test]
fn short_real_square_root_bounds_the_exact_radicand() {
    with_ctx(|ctx| {
        reference_real_root(ctx, 61, Dyadic::ZERO)?;
        reference_real_root(ctx, 69, Dyadic::ZERO)
    });
}

#[test]
fn wide_square_root_of_a_short_dyadic_square_is_exact() {
    with_ctx(|ctx| {
        let root = Dyadic::from_parts(Integer::from_i64((1 << 27) + 1), -34)?;
        let square = root.multiply(&root, ctx.run())?;
        let id = ctx.registry().function("sqrt").unwrap();
        let image = enclose(ctx, id, &[Region::real(Ball::from_dyadic(square))], 3340)?;
        assert_eq!(image.real, Ball::from_dyadic(root));
        Ok(())
    });
}

fn check_complex_square_root(bits: u64) {
    with_ctx(|ctx| {
        let input = Region::exact(ctx, &rational(ctx, -5, 4), &rational(ctx, -3, 8));
        let id = ctx.registry().function("sqrt").unwrap();
        let image = enclose(ctx, id, std::slice::from_ref(&input), bits)?;
        assert!(image.narrower_than(bits as i64 - 8));
        let (a, b) = (input.real.midpoint(), input.imaginary.midpoint());
        let (lo, hi) = endpoints(&image.imaginary);
        assert!(hi.is_negative()); // the input is below the cut
        let square = |x: &Dyadic| x.multiply(x, ctx.run());
        let norm_squared = square(a)?.add(&square(b)?)?;
        // The positive u and |v| obey (2u²-a)² = (2v²+a)² = a²+b².
        // Both inside expressions are positive at these test endpoints.
        for (part, shift) in [
            (&image.real, a.negate()),
            (&image.imaginary.negate(), a.clone()),
        ] {
            let (low, high) = endpoints(part);
            assert!(low.signum() > 0);
            let low = square(&low)?.multiply_by_power_of_two(1)?.add(&shift)?;
            let high = square(&high)?.multiply_by_power_of_two(1)?.add(&shift)?;
            assert!(low.signum() > 0);
            assert!(square(&low)? <= norm_squared);
            assert!(square(&high)? >= norm_squared);
        }
        assert!(lo < hi);
        Ok(())
    });
}

#[test]
fn high_precision_complex_square_root_encloses_both_principal_components() {
    check_complex_square_root(BITS);
}

#[test]
fn short_complex_square_root_encloses_both_principal_components() {
    check_complex_square_root(61);
}
