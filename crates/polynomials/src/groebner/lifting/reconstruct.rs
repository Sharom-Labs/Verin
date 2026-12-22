//! Bounded extended Euclid with quotient batches on leading words.

use verin_arithmetic::{Integer, Rational};
use verin_execution::Run;

use crate::PolynomialError;

pub(in crate::groebner) fn fraction(
    value: &Integer,
    modulus: &Integer,
    bound: &Integer,
    run: &Run,
) -> Result<Option<Rational>, PolynomialError> {
    let (mut r0, mut r1) = (modulus.clone(), value.clone());
    let (mut s0, mut s1) = (Integer::ZERO, Integer::ONE);
    while &r1 >= bound {
        run.check()?;
        if r0.bit_length() > 64
            && let Some([a, b, c, d]) = batch(&r0, &r1)
        {
            let r = combine(&r0, c, &r1, d, run)?;
            if &r >= bound {
                (r0, r1) = (combine(&r0, a, &r1, b, run)?, r);
                (s0, s1) = (combine(&s0, a, &s1, b, run)?, combine(&s0, c, &s1, d, run)?);
                continue;
            }
        }
        let (q, r) = r0.divide_floor(&r1, run)?;
        (r0, r1) = (r1, r);
        let s = s0.subtract(&q.multiply(&s1, run)?);
        (s0, s1) = (s1, s);
    }
    if r1.is_zero() || s1.is_zero() || &s1.abs() >= bound {
        return Ok(None);
    }
    Ok(Some(Rational::new(r1, s1, run)?))
}

fn batch(larger: &Integer, smaller: &Integer) -> Option<[i64; 4]> {
    let offset = larger.bit_length() - 62;
    let mut x = prefix(larger, offset);
    let mut y = prefix(smaller, offset);
    // Knuth's endpoint test: the truncated prefixes give the same quotient
    // at both extremes allowed by the unresolved lower words. The matrix
    // records only those certain Euclidean steps.
    let (mut a, mut b, mut c, mut d) = (1, 0, 0, 1);
    while let (Some(xa), Some(xb), Some(yc), Some(yd)) = (
        x.checked_add(a),
        x.checked_add(b),
        y.checked_add(c),
        y.checked_add(d),
    ) {
        if yc <= 0 || yd <= 0 || xa < 0 || xb < 0 {
            break;
        }
        let q = xa / yc;
        if q == 0 || q != xb / yd {
            break;
        }
        let (Some(next_c), Some(next_d), Some(remainder)) = (
            q.checked_mul(c).and_then(|v| a.checked_sub(v)),
            q.checked_mul(d).and_then(|v| b.checked_sub(v)),
            q.checked_mul(y).and_then(|v| x.checked_sub(v)),
        ) else {
            break;
        };
        (a, b, c, d) = (c, d, next_c, next_d);
        (x, y) = (y, remainder);
    }
    (b != 0).then_some([a, b, c, d])
}

fn prefix(value: &Integer, shift: u64) -> i64 {
    let words = value.magnitude_limbs();
    let i = (shift / 64) as usize;
    let b = shift % 64;
    let low = words.get(i).copied().unwrap_or(0) >> b;
    let high = if b == 0 {
        0
    } else {
        words.get(i + 1).copied().unwrap_or(0) << (64 - b)
    };
    (low | high) as i64
}

fn combine(
    x: &Integer,
    a: i64,
    y: &Integer,
    b: i64,
    run: &Run,
) -> Result<Integer, PolynomialError> {
    Ok(x.multiply(&Integer::from_i64(a), run)?
        .add_owned(y.multiply(&Integer::from_i64(b), run)?))
}
