//! Unequal-degree and four-way Toom products for the portable wide path.

use verin_execution::{Interrupt, Run};

use super::{Integer, base, multiply, shr};

fn split<const N: usize>(limbs: &[u64], width: usize) -> [Integer; N] {
    std::array::from_fn(|i| {
        let from = (i * width).min(limbs.len());
        let to = ((i + 1) * width).min(limbs.len());
        Integer::from_sign_and_limbs(false, limbs[from..to].to_vec())
    })
}

fn assemble<const N: usize>(digits: [Integer; N], width: usize, len: usize) -> Vec<u64> {
    let mut limbs = vec![0; len];
    for (i, digit) in digits.iter().enumerate() {
        debug_assert!(!digit.is_negative());
        if !digit.is_zero() {
            let mut word = [0];
            base::add_at(&mut limbs, i * width, digit.words(&mut word));
        }
    }
    limbs
}

// For near-2:1 shapes a quadratic times a linear needs only four products
// instead of two balanced products of the full short width.
pub(super) fn three_by_two(
    a: &[u64],
    b: &[u64],
    width: usize,
    run: &Run,
) -> Result<Vec<u64>, Interrupt> {
    run.check()?;
    let [a0, a1, a2] = split(a, width);
    let [b0, b1] = split(b, width);
    let even = a0.add(&a2);
    let c0 = multiply(&a0, &b0, run)?;
    let c3 = multiply(&a2, &b1, run)?;
    let plus = multiply(&even.add(&a1), &b0.add(&b1), run)?;
    let minus = multiply(&even.subtract(&a1), &b0.subtract(&b1), run)?;
    let c1 = shr(&plus.subtract(&minus), 1).subtract(&c3);
    let c2 = shr(&plus.add(&minus), 1).subtract(&c0);
    Ok(assemble([c0, c1, c2, c3], width, a.len() + b.len()))
}

/// Near 2:1, use a cubic times a linear. Its quartic product uses the
/// same interpolation as a pair of quadratics, with smaller evaluations.
pub(super) fn four_by_two(
    a: &[u64],
    b: &[u64],
    width: usize,
    run: &Run,
) -> Result<Vec<u64>, Interrupt> {
    run.check()?;
    let [a0, a1, a2, a3] = split(a, width);
    let [b0, b1] = split(b, width);
    let even = a0.add(&a2);
    let odd = a1.add(&a3);
    let c0 = multiply(&a0, &b0, run)?;
    let c4 = multiply(&a3, &b1, run)?;
    let plus = multiply(&even.add(&odd), &b0.add(&b1), run)?;
    let minus = multiply(&even.subtract(&odd), &b0.subtract(&b1), run)?;
    let twice = multiply(
        &a0.add(&a1.shift_left(1))
            .add(&a2.shift_left(2))
            .add(&a3.shift_left(3)),
        &b0.add(&b1.shift_left(1)),
        run,
    )?;
    Ok(assemble(
        quartic(c0, c4, plus, minus, twice),
        width,
        a.len() + b.len(),
    ))
}

// Product coefficients from the values at 0, infinity, 1, -1 and 2.
fn quartic(
    c0: Integer,
    c4: Integer,
    plus: Integer,
    minus: Integer,
    twice: Integer,
) -> [Integer; 5] {
    let c2 = shr(&plus.add(&minus), 1).subtract(&c0).subtract(&c4);
    let odd = shr(&plus.subtract(&minus), 1);
    let at_two = shr(
        &twice
            .subtract(&c0)
            .subtract(&c2.shift_left(2))
            .subtract(&c4.shift_left(4)),
        1,
    );
    let c3 = divide_by_odd::<3>(&at_two.subtract(&odd));
    let c1 = odd.subtract(&c3);
    [c0, c1, c2, c3, c4]
}

fn points([a, b, c, d]: &[Integer; 4]) -> [Integer; 5] {
    let even1 = a.add(c);
    let odd1 = b.add(d);
    let even2 = a.add(&c.shift_left(2));
    let odd2 = b.add(&d.shift_left(2)).shift_left(1);
    // Reverse the coefficients to evaluate at 1/2 without fractions.
    let half = a
        .shift_left(3)
        .add(&b.shift_left(2))
        .add(&c.shift_left(1))
        .add(d);
    [
        even1.add(&odd1),
        even1.subtract(&odd1),
        even2.add(&odd2),
        even2.subtract(&odd2),
        half,
    ]
}

fn times_small<const N: u64>(a: &Integer) -> Integer {
    let mut word = [0];
    Integer::from_sign_and_limbs(
        a.is_negative(),
        crate::magnitude::multiply_limb(a.words(&mut word), N),
    )
}

pub(super) fn four_by_four(
    a: &[u64],
    b: &[u64],
    width: usize,
    square: bool,
    run: &Run,
) -> Result<Vec<u64>, Interrupt> {
    run.check()?;
    let a_parts = split(a, width);
    let b_parts = (!square).then(|| split(b, width));
    let b_parts = b_parts.as_ref().unwrap_or(&a_parts);
    let c0 = multiply(&a_parts[0], &b_parts[0], run)?;
    let c6 = multiply(&a_parts[3], &b_parts[3], run)?;
    let x = points(&a_parts);
    let y = (!square).then(|| points(b_parts));
    let y = y.as_ref().unwrap_or(&x);
    let p1 = multiply(&x[0], &y[0], run)?;
    let m1 = multiply(&x[1], &y[1], run)?;
    let p2 = multiply(&x[2], &y[2], run)?;
    let m2 = multiply(&x[3], &y[3], run)?;
    let phalf = multiply(&x[4], &y[4], run)?;

    // The even parts at ±1 and ±2 give c2+c4 and c2+4*c4.
    let e1 = shr(&p1.add(&m1), 1).subtract(&c0).subtract(&c6);
    let e2 = shr(
        &shr(&p2.add(&m2), 1)
            .subtract(&c0)
            .subtract(&c6.shift_left(6)),
        2,
    );
    let c4 = divide_by_odd::<3>(&e2.subtract(&e1));
    let c2 = e1.subtract(&c4);

    // After removing the even part and factoring out x, the odd
    // part is c1 + c3*x^2 + c5*x^4. The scaled half evaluation
    // gives 16*c1 + 4*c3 + c5 without a division by a large power.
    let o1 = shr(&p1.subtract(&m1), 1);
    let o2 = shr(&p2.subtract(&m2), 2);
    let r = shr(
        &phalf
            .subtract(&c0.shift_left(6))
            .subtract(&c2.shift_left(4))
            .subtract(&c4.shift_left(2))
            .subtract(&c6),
        1,
    );
    let d21 = divide_by_odd::<3>(&o2.subtract(&o1));
    let d1h = divide_by_odd::<3>(&o1.shift_left(4).subtract(&r));
    let c5 = divide_by_odd::<15>(&d21.shift_left(2).subtract(&d1h));
    let c3 = d21.subtract(&times_small::<5>(&c5));
    let c1 = o1.subtract(&c3).subtract(&c5);
    Ok(assemble(
        [c0, c1, c2, c3, c4, c5, c6],
        width,
        a.len() + b.len(),
    ))
}

pub(super) fn divide_by_odd<const D: u64>(value: &Integer) -> Integer {
    // The inverse recovers a quotient limb modulo 2^64. Propagate the
    // high word of quotient * D (including carry) to the next limb.
    // The last carry is zero because the dividend is exactly divisible.
    const fn inverse(d: u64) -> u64 {
        let mut x = 1u64;
        let mut rounds = 0;
        while rounds < 6 {
            rounds += 1;
            x = x.wrapping_mul(2u64.wrapping_sub(d.wrapping_mul(x)));
        }
        x
    }
    let inv = const {
        assert!(D % 2 == 1);
        inverse(D)
    };
    debug_assert!(!value.is_negative());
    let mut word = [0];
    let mut result = value.words(&mut word).to_vec();
    let mut carry = 0;
    for limb in &mut result {
        let (diff, borrow) = limb.overflowing_sub(carry);
        *limb = diff.wrapping_mul(inv);
        carry = ((u128::from(*limb) * u128::from(D)) >> 64) as u64 + u64::from(borrow);
    }
    debug_assert_eq!(carry, 0);
    Integer::from_sign_and_limbs(false, result)
}

pub(super) fn three_by_three(
    a: &[u64],
    b: &[u64],
    width: usize,
    square: bool,
    run: &Run,
) -> Result<Vec<u64>, Interrupt> {
    run.check()?;
    let a_parts = split(a, width);
    let b_parts = (!square).then(|| split(b, width));
    let b_parts = b_parts.as_ref().unwrap_or(&a_parts);
    let c0 = multiply(&a_parts[0], &b_parts[0], run)?;
    let c4 = multiply(&a_parts[2], &b_parts[2], run)?;
    let points = |[c0, c1, c2]: &[Integer; 3]| {
        let even = c0.add(c2);
        [
            even.add(c1),
            even.subtract(c1),
            c0.add(&c1.shift_left(1)).add(&c2.shift_left(2)),
        ]
    };
    let x = points(&a_parts);
    let y = (!square).then(|| points(b_parts));
    let y = y.as_ref().unwrap_or(&x);
    let p = multiply(&x[0], &y[0], run)?;
    let m = multiply(&x[1], &y[1], run)?;
    let t = multiply(&x[2], &y[2], run)?;
    Ok(assemble(quartic(c0, c4, p, m, t), width, a.len() + b.len()))
}
