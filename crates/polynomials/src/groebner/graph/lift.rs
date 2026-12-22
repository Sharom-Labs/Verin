//! Digit lifting of the dependencies of graph columns. The same modular
//! echelon form can solve every residual instead of eliminating the whole
//! image at each new prime. Reconstruct and check each relation separately.

use std::collections::BTreeMap;

use verin_arithmetic::Integer;
use verin_number_theory::Modulus;

use super::{
    Image, IntegerPolynomial, Integers, MAX_PRIMES, MIN_SPARSE_PRODUCT_WEIGHT, PolynomialError,
    SPARSE_PRODUCT_TERMS, Sparse,
};

type ExactColumn = Vec<(usize, i128)>;
type ExactColumns = Vec<Option<ExactColumn>>;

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
    // A residual after dividing a digit step is bounded by twice the
    // sum of the absolute column bounds (including the target). During
    // subtraction a digit costs at most another 31 bits. Keep a sign bit.
    let bits = 124 - prime.ilog2() - (image.independent.len() + 1).ilog2();
    let exact = match sparse_columns(columns.clone(), lifts, bits, ring)? {
        Some(exact) => exact,
        None => integer_columns(columns, lifts, bits, ring)?,
    };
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
        let mut residues = vec![0; residual.len()];
        let mut digits = vec![0; count];
        for step in 1..=MAX_PRIMES {
            ring.run.check()?;
            for (residue, &value) in residues.iter_mut().zip(&residual) {
                *residue = value.rem_euclid(p) as u64;
            }
            digits.fill(0);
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
            super::back_substitute(&mut digits, &image.pivot_degrees, &image.pivots, modulus);
            for ((coefficient, column), &digit) in coefficients.iter_mut().zip(&exact).zip(&digits)
            {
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
                let digit_removed = *r / p;
                if digit_removed * p != *r {
                    return Ok(None);
                }
                *r = digit_removed;
            }
            sum = sum.multiply(&base, ring.run)?;
            if !step.is_multiple_of(4) && step != MAX_PRIMES {
                continue;
            }
            let mut row = Sparse::with_capacity(4, count + 1);
            row.push(leading, Integer::ONE);
            for (m, c) in image.independent.iter().zip(&coefficients).rev() {
                if !c.is_zero() {
                    row.push(m, sum.add(c));
                }
            }
            let wide = row.len() >= 64 && step > 8;
            if wide
                && let Some(polynomial) =
                    reconstruct_with_common_denominator(&row, &sum, bits, ring)?
            {
                found = Some(polynomial);
                break;
            }
            // An incomplete denominator is only a missed shortcut. Keep
            // the independent coefficient reconstruction as a fallback.
            if (!wide || step.is_multiple_of(16) || step == MAX_PRIMES)
                && let Some(candidate) = super::reconstruct(&[row], &sum, ring)?
                && let [entry] = candidate.as_slice()
                && vanishes_on_columns(
                    &entry.polynomial,
                    &image.independent[..count],
                    &exact[..count],
                    target,
                    residual.len(),
                    ring,
                )?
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

fn integer_columns<'a>(
    columns: impl Iterator<Item = &'a [u32; 4]>,
    lifts: [&IntegerPolynomial; 2],
    bits: u32,
    ring: &Integers<'_>,
) -> Result<ExactColumns, PolynomialError> {
    let mut powers = [
        vec![IntegerPolynomial::constant(Integer::ONE)],
        vec![IntegerPolynomial::constant(Integer::ONE)],
    ];
    let mut exact = Vec::new();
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
                .collect(),
        );
    }
    Ok(exact)
}

type Terms = Vec<(usize, i128)>;

/// Form exact digit-lift columns with bounded signed words. The product of
/// the generators' powered L1 norms bounds every intermediate partial sum.
fn sparse_columns<'a>(
    columns: impl Iterator<Item = &'a [u32; 4]> + Clone,
    lifts: [&IntegerPolynomial; 2],
    bits: u32,
    ring: &Integers<'_>,
) -> Result<Option<ExactColumns>, PolynomialError> {
    if lifts[0].degree().unwrap_or(0) * lifts[1].degree().unwrap_or(0) < MIN_SPARSE_PRODUCT_WEIGHT {
        return Ok(None);
    }
    let terms = lifts.map(|p| {
        p.coefficients()
            .iter()
            .enumerate()
            .filter(|(_, c)| !c.is_zero())
            .take(SPARSE_PRODUCT_TERMS + 1)
            .map(|(i, c)| c.to_i64().map(|c| (i, i128::from(c))))
            .collect::<Option<Terms>>()
    });
    let [Some(a), Some(b)] = terms else {
        return Ok(None);
    };
    if a.len() > SPARSE_PRODUCT_TERMS || b.len() > SPARSE_PRODUCT_TERMS {
        return Ok(None);
    }
    let log_bound = [&a, &b].map(|terms| {
        let norm: u128 = terms.iter().map(|(_, c)| c.unsigned_abs()).sum();
        128 - (norm - 1).leading_zeros()
    });
    if !columns
        .clone()
        .all(|m| m[2] * log_bound[0] + m[3] * log_bound[1] < 127)
    {
        return Ok(None);
    }
    let mut cache = BTreeMap::from([((0, 0), vec![1])]);
    let mut exact = Vec::new();
    for m in columns {
        let key = (m[2], m[3]);
        product(key, [&a, &b], &mut cache, ring)?;
        exact.push(
            cache[&key]
                .iter()
                .enumerate()
                .filter(|(_, c)| **c != 0)
                .map(|(i, &c)| (c.unsigned_abs() < 1u128 << bits).then_some((i + m[1] as usize, c)))
                .collect(),
        );
    }
    Ok(Some(exact))
}

fn product(
    key: (u32, u32),
    terms: [&[(usize, i128)]; 2],
    cache: &mut BTreeMap<(u32, u32), Vec<i128>>,
    ring: &Integers<'_>,
) -> Result<(), PolynomialError> {
    ring.run.check()?;
    if cache.contains_key(&key) {
        return Ok(());
    }
    let (prev, axis) = if key.1 > 0 {
        ((key.0, key.1 - 1), 1)
    } else {
        ((key.0 - 1, 0), 0)
    };
    product(prev, terms, cache, ring)?;
    let before = &cache[&prev];
    let terms = terms[axis];
    let mut value = vec![0; before.len() + terms.last().unwrap().0];
    for &(shift, factor) in terms {
        for (out, &coefficient) in value[shift..].iter_mut().zip(before) {
            *out += coefficient * factor;
        }
    }
    cache.insert(key, value);
    Ok(())
}

/// Verify a reconstructed relation on the same exact columns used to
/// lift the digits, without expanding the substituted powers a second time.
fn vanishes_on_columns(
    polynomial: &Sparse<Integer>,
    monomials: &[[u32; 4]],
    columns: &[Option<ExactColumn>],
    target: &[(usize, i128)],
    height: usize,
    ring: &Integers<'_>,
) -> Result<bool, PolynomialError> {
    let mut sum = vec![Integer::ZERO; height];
    for (j, factor) in polynomial.coefficients.iter().enumerate() {
        ring.run.check()?;
        let column = if j == 0 {
            target
        } else {
            let row = &polynomial.row(j)[1..];
            let index = monomials
                .binary_search_by(|monomial| monomial[1..].cmp(row))
                .expect("reconstruction preserves the column support");
            let Some(column) = &columns[index] else {
                return Ok(false);
            };
            column.as_slice()
        };
        for &(i, coefficient) in column {
            let contribution = factor.multiply(&Integer::from_i128(coefficient), ring.run)?;
            sum[i] = std::mem::replace(&mut sum[i], Integer::ZERO).add_owned(contribution);
        }
    }
    Ok(sum.iter().all(Integer::is_zero))
}

/// A dense relation often has the same large denominator in many
/// coefficients. Guess their common denominator from a few inexpensive
/// reconstructions instead of repeating extended Euclid across the row.
/// Check the resulting relation by a coefficient bound: exact digit
/// lifting already shows that substitution vanishes modulo `modulus`.
fn reconstruct_with_common_denominator(
    row: &Sparse<Integer>,
    modulus: &Integer,
    column_bits: u32,
    ring: &Integers<'_>,
) -> Result<Option<Sparse<Integer>>, PolynomialError> {
    let bound = Integer::ONE.shift_left((modulus.bit_length() - 1) / 2);
    let terms_bits = u64::from((row.len() - 1).ilog2() + 1);
    let max_bits = modulus.bit_length() - 1;
    let Some(coefficient_bits) = max_bits.checked_sub(u64::from(column_bits) + terms_bits) else {
        return Ok(None);
    };
    let midpoint = modulus.shift_right_toward_zero(1);
    let mut denominator = Integer::ONE;
    let mut polynomial = Sparse::with_capacity(4, row.len());
    // Use the first coefficient too large for the proof to refine the
    // denominator. In a dense row one refinement often suffices.
    for _ in 0..8 {
        if denominator.bit_length() > coefficient_bits {
            return Ok(None);
        }
        polynomial.exponents.clear();
        polynomial.coefficients.clear();
        polynomial.push(row.leading(), denominator.clone());
        let mut missing = None;
        for j in 1..row.len() {
            let product = denominator.multiply(&row.coefficients[j], ring.run)?;
            let (_, mut centered) = product.divide_floor(modulus, ring.run)?;
            if centered > midpoint {
                centered = centered.subtract(modulus);
            }
            if centered.is_zero() || centered.bit_length() > coefficient_bits {
                missing = Some(j);
                break;
            }
            polynomial.push(row.row(j), centered);
        }
        let Some(j) = missing else {
            // All coefficients of the substituted row are strictly below
            // 2^max_bits in magnitude and multiples of the modulus.
            super::super::reduction::remove_content(ring, &mut polynomial)?;
            return Ok(Some(polynomial));
        };
        let Some(coefficient) =
            super::reconstruct_coefficient(&row.coefficients[j], modulus, &bound, ring)?
        else {
            return Ok(None);
        };
        let divisor = denominator.gcd(coefficient.denominator(), ring.run)?;
        if &divisor == coefficient.denominator() {
            return Ok(None);
        }
        denominator = denominator
            .divide_floor(&divisor, ring.run)?
            .0
            .multiply(coefficient.denominator(), ring.run)?;
    }
    Ok(None)
}
