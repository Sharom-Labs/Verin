//! Newton lifts for small roots of positive exact rationals.

use verin_arithmetic::{ArithmeticError, Ball, Integer};
use verin_execution::Run;
use verin_kernel::{Ctx, Error, Value};

use super::complex::Complex;
use super::fixed::{Result, to_ball};

/// Floor of a single Newton iterate. The prefix has half the bits of the
/// result, and only a half-width quotient has to be found. If `prefix` is
/// the floor root of `n >> (degree * k)`, then `x=(prefix+1)*2^k` lies
/// strictly above the root, by at most `2^k`.
fn lift(
    n: &Integer,
    prefix: &Integer,
    degree: u32,
    k: u64,
    last: bool,
    run: &Run,
) -> Result<Integer> {
    let upper = prefix.add(&Integer::ONE);
    let power = upper.power(degree - 1, run)?;
    let divisor = power.multiply(&Integer::from_u64(u64::from(degree)), run)?;
    let high = n.shift_right_toward_zero(u64::from(degree - 1) * k);
    let deficit = power.multiply(&upper, run)?.shift_left(k).subtract(&high);
    if last {
        return Ok(upper
            .shift_left(k)
            .subtract(&super::fast_quotient::approximate(
                &deficit, &divisor, 0, run,
            )?));
    }
    // Floor of a negative correction is minus the ceiling of its absolute
    // value. Dropping low bits of n before this division preserves the floor.
    let (quotient, remainder) = super::fast_quotient::divide(&deficit, &divisor, run)?;
    let correction = if remainder.is_zero() {
        quotient
    } else {
        quotient.add(&Integer::ONE)
    };
    Ok(upper.shift_left(k).subtract(&correction))
}

/// The Newton excess over the true root is at most
/// `(degree-1)(x-root)^2 / (2*x)` (Taylor's theorem on `[root,x]`).
/// Choose `k` so that `(degree-1)*2^(2*k) <= 2^root_bits <= 2*x`.
/// The floored iterate lies at the exact floor or one above it.
fn split(root_bits: u64, degree: u32) -> u64 {
    (root_bits - u64::from((degree - 2).ilog2() + 1)) / 2
}

fn floor_root(n: &Integer, degree: u32, run: &Run) -> Result<Integer> {
    let length = n.bit_length();
    let root_bits = length.div_ceil(u64::from(degree));
    // A degree-16 prefix can still fit on the stack after k reaches
    // zero. Do not recurse on the unchanged radicand in that case.
    if length <= 64 || root_bits <= u64::from((degree - 2).ilog2() + 2) {
        let limbs = n.magnitude_limbs();
        let word = u128::from(limbs.first().copied().unwrap_or(0))
            | (u128::from(limbs.get(1).copied().unwrap_or(0)) << 64);
        let (mut lo, mut hi) = (0, 1u64 << root_bits);
        while hi - lo > 1 {
            let m = (lo + hi) / 2;
            if u128::from(m).pow(degree) <= word {
                lo = m;
            } else {
                hi = m;
            }
        }
        return Ok(Integer::from_u64(lo));
    }
    run.check()?;
    let k = split(root_bits, degree);
    let prefix = floor_root(
        &n.shift_right_toward_zero(u64::from(degree) * k),
        degree,
        run,
    )?;
    let y = lift(n, &prefix, degree, k, false, run)?;
    if y.power(degree, run)? > *n {
        Ok(y.subtract(&Integer::ONE))
    } else {
        Ok(y)
    }
}

/// Prefix floor cube root together with its exact remainder. This lets
/// the next Newton lift obtain the cube deficit without cubing its seed.
fn cube_prefix(n: &Integer, run: &Run) -> Result<(Integer, Integer)> {
    if n.bit_length() <= 64 {
        let root = floor_root(n, 3, run)?;
        let remainder = n.subtract(&root.power(3, run)?);
        return Ok((root, remainder));
    }
    CubeLift::new(n, run)?.exact(n, run)
}

struct CubeLift {
    x: Integer,
    three_t: Integer,
    divisor: Integer,
    deficit: Integer,
    high: Integer,
    k: u64,
}

impl CubeLift {
    fn new(n: &Integer, run: &Run) -> Result<Self> {
        run.check()?;
        let k = split(n.bit_length().div_ceil(3), 3);
        let top = n.shift_right_toward_zero(3 * k);
        let (s, r) = cube_prefix(&top, run)?;
        let t = s.add(&Integer::ONE);
        let three_t = t.multiply(&Integer::from_u64(3), run)?;
        let divisor = three_t.multiply(&t, run)?;
        let high = n.shift_right_toward_zero(2 * k);
        // With B=2^k and t=s+1, t³−s³=3t²−3t+1. The scaled cube
        // deficit is therefore (3t²−3t+1−r)B minus the next k input bits.
        let next = high.subtract(&top.shift_left(k));
        let deficit = divisor
            .subtract(&three_t)
            .add(&Integer::ONE)
            .subtract(&r)
            .shift_left(k)
            .subtract(&next);
        Ok(Self {
            x: t.shift_left(k),
            three_t,
            divisor,
            deficit,
            high,
            k,
        })
    }

    fn estimate(self, run: &Run) -> Result<Integer> {
        let q = super::fast_quotient::approximate(&self.deficit, &self.divisor, 0, run)?;
        Ok(self.x.subtract(&q))
    }

    fn exact(self, n: &Integer, run: &Run) -> Result<(Integer, Integer)> {
        let Self {
            x,
            three_t,
            divisor,
            deficit,
            high,
            k,
        } = self;
        let (q, rem) = super::fast_quotient::divide(&deficit, &divisor, run)?;
        let (q, offset) = if rem.is_zero() {
            (q, rem)
        } else {
            (q.add(&Integer::ONE), divisor.subtract(&rem))
        };
        let y = x.subtract(&q);
        let low = n.subtract(&high.shift_left(2 * k));
        // n−(x−q)³ = (3x²q−(x³−n)) − q²(3x−q). The first
        // parenthesis is the exact division offset and the discarded bits.
        let correction = q
            .multiply(&q, run)?
            .multiply(&three_t.shift_left(k).subtract(&q), run)?;
        let residual = offset.shift_left(2 * k).add(&low).subtract(&correction);
        if residual.is_negative() {
            let root = y.subtract(&Integer::ONE);
            let gap = y
                .multiply(&root, run)?
                .multiply(&Integer::from_u64(3), run)?
                .add(&Integer::ONE);
            Ok((root, residual.add(&gap)))
        } else {
            Ok((y, residual))
        }
    }
}

fn enclosure(
    numerator: &Integer,
    denominator: &Integer,
    degree: u32,
    bits: u64,
    run: &Run,
) -> Result<Ball> {
    let degree64 = i64::from(degree);
    let top = numerator.bit_length() as i64 - denominator.bit_length() as i64;
    let grid = top.div_euclid(degree64) - bits as i64 - 4;
    let scale = -degree64 * grid;
    let n = if scale >= 0 && denominator == &Integer::ONE {
        numerator.shift_left(scale as u64)
    } else if scale >= 0 {
        super::fast_quotient::quotient(numerator, denominator, scale as u64, run)?
    } else {
        super::fast_quotient::divide(numerator, &denominator.shift_left((-scale) as u64), run)?.0
    };
    let midpoint = if degree == 3 && bits >= 8_192 {
        CubeLift::new(&n, run)?.estimate(run)?
    } else {
        let k = split(n.bit_length().div_ceil(u64::from(degree)), degree);
        let prefix = floor_root(
            &n.shift_right_toward_zero(u64::from(degree) * k),
            degree,
            run,
        )?;
        lift(&n, &prefix, degree, k, true, run)?
    };
    // The omitted low bits of n shift the Newton iterate by < 1/divisor.
    // Its excess over the floor-radicand root was < 1, and the
    // approximate quotient adds < 2. The integer midpoint is thus within
    // four grid units of any root with the same floor (as the original
    // scaled radicand has: no integer d-th power lies in (n,n+1)).
    to_ball(midpoint, 4, grid)
}

pub(crate) fn rational_power(ctx: &Ctx<'_>, args: &[Value]) -> std::result::Result<Value, Error> {
    let [
        bits,
        Value::Integer(n),
        Value::Integer(d),
        Value::Integer(p),
        Value::Integer(q),
    ] = args
    else {
        return Err(super::invalid(
            "expected precision, rational base and rational exponent",
        ));
    };
    let bits = super::precision(Some(bits))?;
    let (Some(p), Some(q @ (3 | 4 | 5 | 7 | 8 | 16))) = (p.to_i64(), q.to_i64()) else {
        return Err(ArithmeticError::NotDetermined.into());
    };
    // At moderate precision, taking one even root of the exact rational
    // avoids several box operations. At higher precision the square-root
    // chain is cheaper than lifting an entire degree-four or higher power.
    if !(512..=1 << 20).contains(&bits)
        || (q % 2 == 0 && bits > 1_024)
        || !(1..=if q % 2 == 0 { 15 } else { 7 }).contains(&p.unsigned_abs())
        || n.signum() != 1
        || d.signum() != 1
        || n.bit_length().max(d.bit_length()) > 4096
    {
        return Err(ArithmeticError::NotDetermined.into());
    }
    let (n, d) = if p < 0 { (d, n) } else { (n, d) };
    let n = n.power(p.unsigned_abs() as u32, ctx.run())?;
    let d = d.power(p.unsigned_abs() as u32, ctx.run())?;
    Ok(super::encode(&Complex::real(enclosure(
        &n,
        &d,
        q as u32,
        bits,
        ctx.run(),
    )?)))
}
