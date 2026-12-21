//! Digit lifting of the dependencies of graph columns. The same modular
//! echelon form can solve every residual instead of eliminating the whole
//! image at each new prime. Reconstruct and check each relation separately.

use verin_arithmetic::Integer;
use verin_number_theory::Modulus;

use super::{Image, IntegerPolynomial, Integers, MAX_PRIMES, PolynomialError, Sparse};

pub(super) fn basis(
    image: &Image,
    lifts: [&IntegerPolynomial; 2],
    modulus: Modulus,
    ring: &Integers<'_>,
) -> Result<Option<Vec<Sparse<Integer>>>, PolynomialError> {
    let prime = modulus.value();
    let p = i128::from(prime);
    // Leave small eliminations on the multi-prime path.
    if image.independent.len() < 128 {
        return Ok(None);
    }
    let columns = image.independent.iter().chain(
        image
            .relations
            .iter()
            .map(|r| <&[u32; 4]>::try_from(r.leading()).expect("four-column graph monomial")),
    );
    let mut powers = [
        vec![IntegerPolynomial::constant(Integer::ONE)],
        vec![IntegerPolynomial::constant(Integer::ONE)],
    ];
    let mut exact = Vec::new();
    // A residual after dividing a digit step is bounded by twice the
    // sum of the absolute column bounds (including the target). During
    // subtraction a digit costs at most another 31 bits. Keep a sign bit.
    let bits = 124 - prime.ilog2() - (image.independent.len() + 1).ilog2();
    for m in columns {
        ring.run.check()?;
        for (axis, powers) in powers.iter_mut().enumerate() {
            while powers.len() <= m[axis + 2] as usize {
                let next = powers.last().unwrap().multiply(lifts[axis], ring.run)?;
                powers.push(next);
            }
        }
        let poly = powers[0][m[2] as usize].multiply(&powers[1][m[3] as usize], ring.run)?;
        // A wide column outside the actual dependency is harmless. The
        // digit loop falls back to multi-prime lifting if it needs one.
        exact.push(
            poly.coefficients()
                .iter()
                .enumerate()
                .filter(|(_, c)| !c.is_zero())
                .map(|(i, c)| {
                    (c.bit_length() <= u64::from(bits))
                        .then(|| (i + m[1] as usize, c.to_i128().expect("bounded coefficient")))
                })
                .collect::<Option<Vec<_>>>(),
        );
    }
    let reciprocal = ((1u128 << 64) / u128::from(prime)) as u64;
    let base = Integer::from_u64(prime);
    let mut basis = Vec::with_capacity(image.relations.len());
    for (relation, target) in image
        .relations
        .iter()
        .zip(&exact[image.independent.len()..])
    {
        let leading = relation.leading();
        let count = image.independent.partition_point(|m| m[1..] < leading[1..]);
        let mut sum = Integer::ONE;
        let mut coefficients = vec![Integer::ZERO; count];
        let mut residual = vec![0; image.pivots.len()];
        let Some(target) = target else {
            return Ok(None);
        };
        for &(i, c) in target {
            residual[i] = c;
        }
        let mut found = None;
        for step in 1..=MAX_PRIMES {
            ring.run.check()?;
            let mut residues: Vec<_> = residual.iter().map(|r| r.rem_euclid(p) as u64).collect();
            let mut digits = vec![0; count];
            for (degree, pivot) in image.pivots.iter().enumerate().rev() {
                let value = residues[degree];
                if value == 0 {
                    continue;
                }
                let Some(pivot) = pivot.as_ref().filter(|pivot| pivot.column < count) else {
                    return Ok(None);
                };
                digits[pivot.column] = value;
                super::cancel(&mut residues, &pivot.coefficients, value, prime, reciprocal);
            }
            // Convert from monic pivot columns back to original columns.
            for (index, &degree) in image.pivot_degrees[..count].iter().enumerate().rev() {
                let pivot = image.pivots[degree].as_ref().expect("recorded pivot");
                let digit = digits[index] * pivot.inverse % prime;
                digits[index] = digit;
                for &(previous, scale) in &pivot.reductions {
                    digits[previous] = modulus.subtract(digits[previous], (digit * scale) % prime);
                }
            }
            for ((coefficient, column), digit) in coefficients.iter_mut().zip(&exact).zip(digits) {
                if digit == 0 {
                    continue;
                }
                let Some(column) = column else {
                    return Ok(None);
                };
                *coefficient =
                    coefficient.subtract(&sum.multiply(&Integer::from_u64(digit), ring.run)?);
                let digit = i128::from(digit);
                for &(i, c) in column {
                    residual[i] -= c * digit;
                }
            }
            for r in &mut residual {
                debug_assert_eq!(*r % p, 0);
                *r /= p;
            }
            sum = sum.multiply(&base, ring.run)?;
            if step < 4 || (step % 4 != 0 && step != MAX_PRIMES) {
                continue;
            }
            let mut row = Sparse::with_capacity(4, count + 1);
            row.push(leading, Integer::ONE);
            for (m, c) in image.independent.iter().zip(&coefficients).rev() {
                if !c.is_zero() {
                    row.push(m, sum.add(c));
                }
            }
            if let Some(candidate) = super::reconstruct(&[row], &sum, ring)?
                && super::vanishes_on_graph(&candidate, lifts, ring)?
            {
                found = candidate.into_iter().next().map(|entry| entry.polynomial);
                break;
            }
        }
        let Some(found) = found else { return Ok(None) };
        basis.push(found);
    }
    Ok(Some(basis))
}
