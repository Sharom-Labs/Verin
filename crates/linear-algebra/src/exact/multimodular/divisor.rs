//! Shrink the CRT bound by a certified divisor of the determinant. An
//! entry of A⁻¹ is a cofactor divided by det(A), so the denominator of
//! that entry in lowest terms divides det(A).

use verin_execution::Run;
use verin_kernel::{Error, Integer};
use verin_number_theory::remainder_u64;

use super::word;

// The largest prime below 2^27. With at most 1024 columns, a whole
// unsigned modular dot product is bounded by 2^(27+27+10) = 2^64.
const PRIME: u32 = 134_217_689;

pub(super) fn determinant_divisor(
    n: usize,
    entries: &[Integer],
    bound_bits: u64,
    run: &Run,
) -> Result<Option<Integer>, Error> {
    if !(128..=1024).contains(&n) {
        return Ok(None);
    }
    let Some(a) = entries
        .iter()
        .map(|e| {
            let x = i32::try_from(e.to_i64()?).ok()?;
            (x.unsigned_abs() < 1 << 25).then_some(x)
        })
        .collect::<Option<Vec<_>>>()
    else {
        return Ok(None);
    };
    let p = i64::from(PRIME);
    let mut image: Vec<_> = a
        .iter()
        .map(|&x| i64::from(x).rem_euclid(p) as u32)
        .collect();
    let mut inverse = vec![0; n * n];
    for i in 0..n {
        inverse[i * n + i] = 1;
    }
    if word::solve(&mut image, &mut inverse, n, PRIME, run)?.is_none() {
        return Ok(None);
    }
    drop(image);

    // Solve A x = e₀ one base-p digit at a time. If A z ≡ b (mod p),
    // the next right-hand side is the exact integer (b − A z)/p.
    // Its ith magnitude stays <= 1 + ||a_i||₁, so all signed dot products
    // and both subtraction and division below fit in i64: n <= 2^10,
    // |a_ij| < 2^25, z_j < 2^27.
    let mut rhs = vec![0_i64; n];
    rhs[0] = 1;
    let mut rhs_mod = vec![0_u32; n];
    let mut digit = vec![0_u32; n];
    let prime = Integer::from_i64(p);
    let mut power = Integer::ONE;
    let mut residue = Integer::ZERO;
    // Every prime power contributes > 26 bits. The cofactor and
    // determinant both have magnitude < 2^bound_bits by Hadamard;
    // hence the rational reconstruction is unique above twice that
    // squared bound. Only the first component needs to be retained.
    let steps = (2 * bound_bits + 1).div_ceil(26);
    for step in 0..steps {
        run.check()?;
        for (x, &b) in rhs_mod.iter_mut().zip(&rhs) {
            *x = b.rem_euclid(p) as u32;
        }
        for (z, row) in digit.iter_mut().zip(inverse.chunks_exact(n)) {
            let dot: u64 = row
                .iter()
                .zip(&rhs_mod)
                .map(|(&a, &b)| u64::from(a) * u64::from(b))
                .sum();
            *z = (dot % u64::from(PRIME)) as u32;
        }
        residue = residue.add(&power.multiply(&Integer::from_u64(u64::from(digit[0])), run)?);
        power = power.multiply(&prime, run)?;
        if step + 1 != steps {
            for (b, row) in rhs.iter_mut().zip(a.chunks_exact(n)) {
                let dot: i64 = row
                    .iter()
                    .zip(&digit)
                    .map(|(&a, &b)| i64::from(a) * i64::from(b))
                    .sum();
                debug_assert_eq!((*b - dot) % p, 0);
                *b = (*b - dot) / p;
            }
        }
    }
    reconstruct_denominator(power, residue, bound_bits, run)
}

fn reconstruct_denominator(
    modulus: Integer,
    residue: Integer,
    bits: u64,
    run: &Run,
) -> Result<Option<Integer>, Error> {
    // Extended Euclid maintains numerator ≡ residue * denominator
    // (mod modulus). Two bounded fractions satisfying this congruence
    // would have cross difference of magnitude < 2^(2*bits+1), so must
    // denote the same rational number. The actual cofactor/determinant
    // ratio is one of them since A was invertible modulo the base prime.
    let (mut old, mut numerator) = (modulus, residue);
    let (mut previous, mut denominator) = (Integer::ZERO, Integer::ONE);
    while numerator.bit_length() > bits {
        let (quotient, next) = old.divide_floor(&numerator, run)?;
        (old, numerator) = (numerator, next);
        let next_denominator = previous.subtract(&quotient.multiply(&denominator, run)?);
        (previous, denominator) = (denominator, next_denominator);
    }
    let denominator = denominator.abs();
    Ok((!denominator.is_zero()
        && denominator.bit_length() <= bits
        && remainder_u64(&denominator, u64::from(PRIME)) != 0
        && numerator.gcd(&denominator, run)? == Integer::ONE)
        .then_some(denominator))
}
