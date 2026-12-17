//! Identities at exact Gaussian rational points, compared as constructed
//! (canonical) values: `|ab| = |a||b|`, `conjugate(conjugate z) = z`,
//! `z = real_part z + ⅈ·imaginary_part z`, `|z|² = z·conjugate z`, and
//! `sign(z)·|z| = z`.

use super::*;

struct Generator(u64);

impl Generator {
    fn next(&mut self, bound: i64) -> i64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (self.0 >> 33) as i64 % bound
    }

    /// `a + b·ⅈ` with small rational parts, and the parts.
    fn gaussian(&mut self, ctx: &Ctx<'_>) -> (Expr, Rational, Rational) {
        let a = rational(ctx, self.next(13) - 6, self.next(3) + 1);
        let b = rational(ctx, self.next(13) - 6, self.next(3) + 1);
        let value = ctx
            .add(
                number(ctx, &a),
                ctx.multiply(number(ctx, &b), i(ctx)).unwrap(),
            )
            .unwrap();
        (value, a, b)
    }
}

/// `(a + bⅈ)(c + dⅈ)`, multiplied out exactly.
fn product(ctx: &Ctx<'_>, (a, b): (&Rational, &Rational), (c, d): (&Rational, &Rational)) -> Expr {
    let run = ctx.run();
    let real = a
        .multiply(c, run)
        .unwrap()
        .subtract(&b.multiply(d, run).unwrap(), run)
        .unwrap();
    let imaginary = a
        .multiply(d, run)
        .unwrap()
        .add(&b.multiply(c, run).unwrap(), run)
        .unwrap();
    ctx.add(
        number(ctx, &real),
        ctx.multiply(number(ctx, &imaginary), i(ctx)).unwrap(),
    )
    .unwrap()
}

#[test]
#[ignore = "slow: every identity at many Gaussian points"]
fn identities_at_gaussian_points() {
    with_ctx(|ctx| {
        let mut generator = Generator(17);
        for _ in 0..12 {
            let (z, a, b) = generator.gaussian(ctx);
            let (w, c, d) = generator.gaussian(ctx);
            let zw = product(ctx, (&a, &b), (&c, &d));
            assert_eq!(
                abs(ctx, zw),
                ctx.multiply(abs(ctx, z), abs(ctx, w))?,
                "|zw| at {z:?}, {w:?}"
            );
            assert_eq!(conjugate(ctx, conjugate(ctx, z)), z);
            let parts = ctx.add(
                real_part(ctx, z),
                ctx.multiply(i(ctx), imaginary_part(ctx, z))?,
            )?;
            assert_eq!(parts, z);
            let conjugated = (&a, &b.negate());
            let square = product(ctx, (&a, &b), conjugated);
            assert_eq!(ctx.power(abs(ctx, z), int(ctx, 2))?, square);
            if !(a.is_zero() && b.is_zero()) {
                let back = ctx.multiply(sign(ctx, z), abs(ctx, z))?;
                // sign(z)·|z| is a product of a sum and a radical; compare
                // through the real and imaginary parts.
                assert_eq!(real_part(ctx, back), number(ctx, &a));
                assert_eq!(imaginary_part(ctx, back), number(ctx, &b));
            }
        }
        Ok(())
    })
}
