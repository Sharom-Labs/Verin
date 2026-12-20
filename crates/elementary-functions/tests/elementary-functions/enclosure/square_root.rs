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
    reference_real_root_at(ctx, midpoint, radius, bits)
}

fn reference_real_root_at(
    ctx: &Ctx<'_>,
    midpoint: Dyadic,
    radius: Dyadic,
    bits: u64,
) -> Result<(), Error> {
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
        for bits in [61, 69, 124, 125, 126, 3330] {
            reference_real_root(ctx, bits, Dyadic::ZERO)?;
        }
        let near_four = Dyadic::from_parts(Integer::from_i64((1 << 61) - 1), -59)?;
        reference_real_root_at(ctx, near_four, Dyadic::ZERO, 125)
    });
}

#[test]
#[ignore = "slow: exact endpoint checks for wide reciprocal-root enclosures"]
fn very_wide_short_real_roots_enclose_odd_and_even_exponent_grids() {
    with_ctx(|ctx| {
        for (word, exponent, bits) in [(5, -2, 32_768), (3, -3, 36_013), (7, 1, 36_127)] {
            let x = Dyadic::from_parts(Integer::from_i64(word), exponent)?;
            reference_real_root_at(ctx, x, Dyadic::ZERO, bits)?;
        }
        Ok(())
    });
}

#[test]
fn wide_square_root_of_a_short_dyadic_square_is_exact() {
    check_short_exact_square(3_340);
}

#[test]
fn very_wide_square_root_of_a_short_dyadic_square_uses_short_storage() {
    check_short_exact_square(36_000);
}

fn check_short_exact_square(bits: u64) {
    with_ctx(|ctx| {
        let root = Dyadic::from_parts(Integer::from_i64((1 << 27) + 1), -34)?;
        let square = root.multiply(&root, ctx.run())?;
        let id = ctx.registry().function("sqrt").unwrap();
        let input = Region::real(Ball::from_dyadic(square));
        let before = verin_test_support::thread_allocations().allocated_bytes;
        let image = enclose(ctx, id, &[input], bits)?;
        let bytes = verin_test_support::thread_allocations().allocated_bytes - before;
        assert_eq!(image.real, Ball::from_dyadic(root));
        assert!(bytes < 1024, "short exact root allocated {bytes} bytes");
        Ok(())
    });
}

#[test]
fn wide_real_root_is_exact_at_a_square_and_encloses_its_neighbors() {
    with_ctx(|ctx| {
        let mantissa = Integer::ONE.shift_left(159).add(&Integer::from_u64(35));
        let root = Dyadic::from_parts(mantissa, -157)?;
        let square = root.multiply(&root, ctx.run())?;
        let id = ctx.registry().function("sqrt").unwrap();
        let input = Region::real(Ball::from_dyadic(square.clone()));
        let image = enclose(ctx, id, &[input], BITS)?;
        assert_eq!(image.real, Ball::from_dyadic(root));
        let gap = Dyadic::power_of_two(-320);
        for x in [square.subtract(&gap)?, square.add(&gap)?] {
            reference_real_root_at(ctx, x, Dyadic::ZERO, BITS)?;
        }
        Ok(())
    });
}

fn check_complex_square_root(bits: u64, a: i64, b: i64) {
    with_ctx(|ctx| {
        let input = Region::exact(ctx, &rational(ctx, a, 4), &rational(ctx, b, 8));
        let id = ctx.registry().function("sqrt").unwrap();
        let image = enclose(ctx, id, std::slice::from_ref(&input), bits)?;
        assert!(image.narrower_than(bits as i64 - 8));
        let (a, b) = (input.real.midpoint(), input.imaginary.midpoint());
        let (lo, hi) = endpoints(&image.imaginary);
        let imaginary_abs = if b.is_negative() {
            assert!(hi.is_negative());
            image.imaginary.negate()
        } else {
            assert!(lo.signum() > 0);
            image.imaginary.clone()
        };
        let square = |x: &Dyadic| x.multiply(x, ctx.run());
        let norm_squared = square(a)?.add(&square(b)?)?;
        // The positive u and |v| obey (2u²-a)² = (2v²+a)² = a²+b².
        // Both inside expressions are positive at these test endpoints.
        for (part, shift) in [(&image.real, a.negate()), (&imaginary_abs, a.clone())] {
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
    check_complex_square_root(BITS, -5, -3);
    check_complex_square_root(3_347, 5, 3);
}

#[test]
fn short_complex_square_root_encloses_both_principal_components() {
    for (a, b) in [(-5, -3), (-5, 3), (0, -3), (5, -3), (5, 3), (6, 12)] {
        check_complex_square_root(61, a, b);
    }
}

#[test]
#[ignore = "slow: exact endpoint checks for a 36,000-bit complex enclosure"]
fn very_wide_complex_square_root_bounds_both_components() {
    check_complex_square_root(36_000, 5, 3);
}
