//! Negative bases, `exp(qπi)`, `log((-1)^f)` and towers of -1: every
//! recorded step agrees with the independent checker (exact values or
//! guaranteed boxes), and equal values built by different routes are the
//! same node.

use cedar_checking::{RecordedStep, check_step, record};
use cedar_format::theorems::is_known_theorem;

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

    /// A nonintegral rational `n/d` with `2 ≤ d ≤ 6` and `|n/d| < 3`.
    fn fraction(&mut self) -> (i64, i64) {
        loop {
            let denominator = self.next(5) + 2;
            let numerator = self.next(6 * denominator) - 3 * denominator;
            if numerator % denominator != 0 {
                return (numerator, denominator);
            }
        }
    }
}

fn exp(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    call(ctx, BuiltinFunction::Exp, e)
}

fn log(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    call(ctx, BuiltinFunction::Log, e)
}

fn pi_i(ctx: &Ctx<'_>, value: &Rational) -> Result<Expr, Error> {
    ctx.multiply(ctx.multiply(number(ctx, value), pi(ctx))?, i(ctx))
}

/// `value - 2k` in `(-1, 1]`, computed apart from the rules.
fn principal(ctx: &Ctx<'_>, value: &Rational) -> Rational {
    let run = ctx.run();
    let two = rational(ctx, 2, 1);
    let mut reduced = value.clone();
    while reduced > rational(ctx, 1, 1) {
        reduced = reduced.subtract(&two, run).unwrap();
    }
    while reduced <= rational(ctx, -1, 1) {
        reduced = reduced.add(&two, run).unwrap();
    }
    reduced
}

#[test]
fn examples() {
    with_ctx(|ctx| {
        let i = i(ctx);
        let power = |base, numerator, denominator| {
            ctx.power(int(ctx, base), fraction(ctx, numerator, denominator))
                .unwrap()
        };
        assert_eq!(power(-4, 1, 2), ctx.multiply(int(ctx, 2), i)?);
        assert_eq!(power(-8, 1, 3), ctx.multiply(int(ctx, 2), power(-1, 1, 3))?);
        assert_eq!(power(-2, 1, 2), ctx.multiply(sqrt(ctx, int(ctx, 2)), i)?);
        assert_eq!(sqrt(ctx, int(ctx, -9)), ctx.multiply(int(ctx, 3), i)?);
        // A declared sign is enough.
        let p = member(ctx, "p", "NonnegativeReals");
        let minus_p = negate(ctx, p);
        assert_eq!(sqrt(ctx, minus_p), ctx.multiply(sqrt(ctx, p), i)?);
        let n = member(ctx, "n", "NegativeReals");
        let cube_root = ctx.power(n, fraction(ctx, 1, 3))?;
        let expected = ctx.multiply(
            ctx.power(negate(ctx, n), fraction(ctx, 1, 3))?,
            power(-1, 1, 3),
        )?;
        assert_eq!(cube_root, expected);
        // exp(qπi) and log((-1)^f) invert each other on the principal strip.
        let angle = pi_i(ctx, &rational(ctx, 2, 3))?;
        assert_eq!(exp(ctx, angle)?, power(-1, 2, 3));
        assert_eq!(log(ctx, exp(ctx, angle)?)?, angle);
        Ok(())
    })
}

#[test]
#[ignore = "slow: seeded sweep through the checker"]
fn negative_bases_are_checked_and_canonical() {
    with_ctx(|ctx| {
        let mut generator = Generator(0x5eed_ba5e);
        let p = member(ctx, "p", "NonnegativeReals");
        let n = member(ctx, "n", "NegativeReals");
        let (result, recording) = record(ctx, |ctx| -> Result<(), Error> {
            let run = ctx.run();
            let minus_one = int(ctx, -1);
            for _ in 0..48 {
                let magnitude = rational(ctx, generator.next(30) + 1, generator.next(4) + 1);
                let (top, bottom) = generator.fraction();
                let a = rational(ctx, top, bottom);
                let exponent = number(ctx, &a);
                // (-r)^a = r^a (-1)^a = r^a exp(aπi).
                let direct = ctx.power(number(ctx, &magnitude.negate()), exponent)?;
                let positive = ctx.power(number(ctx, &magnitude), exponent)?;
                let split = ctx.multiply(positive, ctx.power(minus_one, exponent)?)?;
                let rotated = ctx.multiply(positive, exp(ctx, pi_i(ctx, &a)?)?)?;
                assert_eq!(direct, split, "({magnitude:?})^({a:?})");
                assert_eq!(direct, rotated, "({magnitude:?})^({a:?})");
                // log((-1)^a) is the principal angle.
                let angle = principal(ctx, &a);
                assert_eq!(
                    log(ctx, ctx.power(minus_one, exponent)?)?,
                    pi_i(ctx, &angle)?
                );
                // Towers over the reduced power multiply their exponents.
                let (top, bottom) = generator.fraction();
                let b = rational(ctx, top, bottom);
                let inner = ctx.power(minus_one, number(ctx, &angle))?;
                let tower = ctx.power(inner, number(ctx, &b))?;
                let product = angle.multiply(&b, run)?;
                assert_eq!(tower, ctx.power(minus_one, number(ctx, &product))?);
                // Symbols with a declared sign.
                ctx.power(negate(ctx, p), exponent)?;
                ctx.power(n, exponent)?;
            }
            Ok(())
        });
        result?;
        let mut checked = 0;
        for step in recording.steps() {
            let RecordedStep::Construction(step) = step else {
                continue;
            };
            for theorem in &step.theorems {
                assert!(
                    is_known_theorem(&theorem.0),
                    "unknown theorem {}",
                    theorem.0
                );
            }
            let level = check_step(ctx, &step)?;
            assert!(
                matches!(
                    level,
                    EvidenceLevel::NumericallyChecked | EvidenceLevel::CedarProved
                ),
                "{level:?}"
            );
            checked += 1;
        }
        assert!(checked > 100);
        Ok(())
    })
}
