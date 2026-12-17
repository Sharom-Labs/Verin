//! The strong Lucas probable-prime test with Selfridge's parameters
//! (Baillie and Wagstaff 1980, method A).

use cedar_arithmetic::Integer;
use cedar_execution::{Interrupt, Run};

use crate::integers;
use crate::residue::remainder_u64;

/// The strong Lucas test for odd `n` above 2^64 that is not a square and
/// has no factor below 100.
pub(crate) fn strong_lucas_probable_prime(n: &Integer, run: &Run) -> Result<bool, Interrupt> {
    // Selfridge: the first D in 5, -7, 9, -11, ... with Jacobi (D/n) = -1.
    let mut magnitude: u64 = 5;
    let mut negative = false;
    loop {
        run.check()?;
        let symbol = jacobi_of_small(magnitude, negative, n);
        if symbol == -1 {
            break;
        }
        // |D| < n, so a zero symbol means |D| shares a factor with n.
        if symbol == 0 {
            return Ok(false);
        }
        magnitude += 2;
        negative = !negative;
    }
    let d = if negative {
        Integer::from_i64(-(magnitude as i64))
    } else {
        Integer::from_i64(magnitude as i64)
    };
    // P = 1 and Q = (1 - D) / 4, an exact integer since D ≡ 1 mod 4.
    let q = Integer::from_i64((1 - d.to_i64().unwrap_or(0)) / 4);
    let q = integers::modulo(&q, n, run)?;
    let d = integers::modulo(&d, n, run)?;
    let n_plus_one = n.add(&Integer::ONE);
    let twos = integers::trailing_zero_bits(&n_plus_one);
    let odd = integers::shift_right(&n_plus_one, twos);

    // U_1 = 1, V_1 = P = 1, Q^1.
    let mut u = Integer::ONE;
    let mut v = Integer::ONE;
    let mut q_power = q.clone();
    let mut bit = odd.bit_length() - 1;
    while bit > 0 {
        bit -= 1;
        run.check()?;
        // Doubling: U_2k = U_k V_k, V_2k = V_k^2 - 2 Q^k, Q^2k = (Q^k)^2.
        u = integers::multiply_modulo(&u, &v, n, run)?;
        let v_squared = v.multiply(&v, run)?;
        v = integers::modulo(&v_squared.subtract(&q_power.add(&q_power)), n, run)?;
        q_power = integers::multiply_modulo(&q_power, &q_power, n, run)?;
        if integers::magnitude_bit(&odd, bit) {
            // Increment with P = 1: U_{k+1} = (U_k + V_k) / 2,
            // V_{k+1} = (D U_k + V_k) / 2.
            let next_u = half_modulo(&integers::modulo(&u.add(&v), n, run)?, n);
            let d_u = d.multiply(&u, run)?;
            let next_v = half_modulo(&integers::modulo(&d_u.add(&v), n, run)?, n);
            u = next_u;
            v = next_v;
            q_power = integers::multiply_modulo(&q_power, &q, n, run)?;
        }
    }
    if u.is_zero() || v.is_zero() {
        return Ok(true);
    }
    let mut step = 1;
    while step < twos {
        run.check()?;
        let v_squared = v.multiply(&v, run)?;
        v = integers::modulo(&v_squared.subtract(&q_power.add(&q_power)), n, run)?;
        if v.is_zero() {
            return Ok(true);
        }
        q_power = integers::multiply_modulo(&q_power, &q_power, n, run)?;
        step += 1;
    }
    Ok(false)
}

/// `value / 2 mod n` for a residue in `0..n` and odd `n`.
fn half_modulo(value: &Integer, n: &Integer) -> Integer {
    if integers::is_even(value) {
        integers::shift_right(value, 1)
    } else {
        integers::shift_right(&value.add(n), 1)
    }
}

/// The Jacobi symbol (D/n) for D = ±magnitude with odd magnitude and odd
/// positive n, through quadratic reciprocity on the small value.
fn jacobi_of_small(magnitude: u64, negative: bool, n: &Integer) -> i32 {
    let n_mod_four = remainder_u64(n, 4);
    let mut symbol = jacobi_u64(remainder_u64(n, magnitude), magnitude);
    // (|D|/n) = (n/|D|), negated when both are 3 mod 4.
    if magnitude % 4 == 3 && n_mod_four == 3 {
        symbol = -symbol;
    }
    // (-1/n) is -1 exactly when n is 3 mod 4.
    if negative && n_mod_four == 3 {
        symbol = -symbol;
    }
    symbol
}

/// The Jacobi symbol (a/m) for odd positive m.
pub(crate) fn jacobi_u64(a: u64, m: u64) -> i32 {
    let mut a = a % m;
    let mut m = m;
    let mut result = 1;
    while a != 0 {
        while a.is_multiple_of(2) {
            a /= 2;
            let residue = m % 8;
            if residue == 3 || residue == 5 {
                result = -result;
            }
        }
        std::mem::swap(&mut a, &mut m);
        if a % 4 == 3 && m % 4 == 3 {
            result = -result;
        }
        a %= m;
    }
    if m == 1 { result } else { 0 }
}
