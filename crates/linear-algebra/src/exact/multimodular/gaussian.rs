//! Exact Gaussian-integer determinants over split primes. For p ≡ 1
//! (mod 4), evaluate I at both square roots of −1 in F_p. Two ordinary
//! determinant images suffice to recover both components modulo p.

use verin_execution::{Interrupt, Run, map_in_order};
use verin_kernel::Integer;
use verin_number_theory::{Modulus, is_prime_u64, remainder_u64};

use super::{garner::Garner, word};

/// The two components of the determinant, or `None` when the coefficient
/// bound would need too many primes for inexpensive reconstruction.
pub(crate) fn determinant(
    n: usize,
    entries: &[(Integer, Integer)],
    run: &Run,
) -> Result<Option<(Integer, Integer)>, Interrupt> {
    // Complex Hadamard: each component's magnitude is at most the
    // product of the complex Euclidean row norms.
    let mut bits = 1; // the prime product must exceed twice the bound
    for row in entries.chunks_exact(n) {
        run.check()?;
        let mut squares = Integer::ZERO;
        for (re, im) in row {
            squares = squares
                .add(&re.multiply(re, run)?)
                .add(&im.multiply(im, run)?);
        }
        if squares.is_zero() {
            return Ok(Some((Integer::ZERO, Integer::ZERO)));
        }
        bits += squares.bit_length().div_ceil(2);
    }
    let count = bits.div_ceil(30) as usize;
    if count > 256 {
        return Ok(None);
    }
    let mut primes = Vec::with_capacity(count);
    for p in ((1u64 << 30)..=(i32::MAX as u64 - 2)).rev().step_by(4) {
        run.check()?;
        if is_prime_u64(p) {
            primes.push(p);
            if primes.len() == count {
                break;
            }
        }
    }
    if primes.len() != count {
        return Ok(None);
    }
    let images = map_in_order(run, &primes, |_, &p| image(n, entries, p, run))?;
    let crt = Garner::new(&primes, run)?;
    Ok(Some((
        crt.reconstruct(|i| images[i].0, run)?,
        crt.reconstruct(|i| images[i].1, run)?,
    )))
}

fn image(
    n: usize,
    entries: &[(Integer, Integer)],
    prime: u64,
    run: &Run,
) -> Result<(u64, u64), Interrupt> {
    let modulus = Modulus::new(prime).expect("odd prime");
    // F_p* is cyclic. A nonresidue raised to (p − 1)/4 has square −1.
    let mut a = 2;
    let root = loop {
        run.check()?;
        let candidate = modulus.power(a, (prime - 1) / 4);
        if modulus.multiply(candidate, candidate) == prime - 1 {
            break candidate;
        }
        a += 1;
    };
    let p = prime as u32;
    let scale = word::Multiplier::new(root as u32, p);
    let mut plus = Vec::with_capacity(entries.len());
    let mut minus = Vec::with_capacity(entries.len());
    for (re, im) in entries {
        let a = remainder_u64(re, prime) as u32;
        let b = scale.apply(remainder_u64(im, prime) as u32, p);
        plus.push(word::add(a, b, p));
        minus.push(word::subtract(a, b, p));
    }
    let d_plus = u64::from(word::determinant(&mut plus, n, p, run)?);
    let d_minus = u64::from(word::determinant(&mut minus, n, p, run)?);
    // Recover Re = (d+ + d−)/2 and Im = (d− − d+)·root/2.
    let half = prime.div_ceil(2);
    Ok((
        modulus.multiply(modulus.add(d_plus, d_minus), half),
        modulus.multiply(
            modulus.subtract(d_minus, d_plus),
            modulus.multiply(root, half),
        ),
    ))
}
