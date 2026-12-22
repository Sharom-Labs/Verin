//! Recover unweighted coordinates from the smaller derivative-weighted ones.
//! In a good prime image, `f'` is invertible modulo the elimination
//! polynomial `f`. Lift two coefficients of a linear projection first, then
//! use their common denominator to lift all coordinates as integers instead
//! of running rational reconstruction on each coefficient. Both the
//! projection and initial prime comparisons are only guesses. A coefficient
//! bound on the cleared Krylov residual proves the final relations exactly.

use verin_arithmetic::Integer;
use verin_execution::{Run, map_in_order};
use verin_number_theory::is_prime_u64;

use super::{Column, crt};
use crate::PolynomialError;
use crate::groebner::lifting::{reconstruct, word::WideField as Field};

const WITNESSES: usize = 2;
// A block of 64 products of 61-bit residues, plus one reduced carry,
// fits in u128 even when every residue is near the field modulus.
const PRODUCT_BLOCK: usize = 64;

struct Inverse {
    coefficients: Vec<u64>,
    reduction: Vec<u64>,
}

struct PrimeImage {
    field: Field,
    inverse: Inverse,
}

pub(super) fn undo_weighting(
    compact: &[Column],
    good_denominator: &Integer,
    matrix_bits: u64,
    n: usize,
    run: &Run,
) -> Result<Option<Vec<Column>>, PolynomialError> {
    let projected = project(&compact[1..], n, run)?;
    let mut primes = Primes::new();
    let mut combined = Integer::ONE;
    let mut residues = [Integer::ZERO; WITNESSES];
    let mut inverses = Vec::new();
    let mut next = 32;
    let mut trials = 0;
    let limit = if n > 64 { 2048 } else { 1024 };
    while trials < limit {
        run.check()?;
        // Don't speculate beyond the next denominator comparison. The
        // initial batch also detects a non-square-free eliminant cheaply.
        let remaining = if trials < 8 && inverses.is_empty() {
            8 - trials
        } else {
            next + 1 - inverses.len()
        };
        let count = remaining.min(limit - trials);
        let fields: Vec<_> = (0..count).map_while(|_| primes.next()).collect();
        if fields.is_empty() {
            break;
        }
        let count = fields.len();
        let make = |field| witness(field, compact, &projected, good_denominator, n, run);
        let images = if n >= 48 && count >= 8 && run.threads() > 1 {
            let blocks: Vec<_> = fields.chunks(4).collect();
            map_in_order(run, &blocks, |_, block| {
                block
                    .iter()
                    .copied()
                    .map(make)
                    .collect::<Result<Vec<_>, _>>()
            })?
            .into_iter()
            .flatten()
            .collect()
        } else {
            fields
                .into_iter()
                .map(make)
                .collect::<Result<Vec<_>, _>>()?
        };
        trials += count;
        for (PrimeImage { field, inverse }, image) in images.into_iter().flatten() {
            let p = field.modulus.value();
            if inverses.len() == next {
                next += if n > 64 { (next / 2).max(16) } else { 16 };
                let bound = Integer::ONE.shift_left((combined.bit_length() - 1) / 2);
                let mut d = Integer::ONE;
                let mut bits = 0;
                let mut matches = 0;
                for (value, &expected) in residues.iter().zip(&image) {
                    let r = if value.is_zero() {
                        verin_arithmetic::Rational::ZERO
                    } else {
                        let Some(r) = reconstruct::fraction(value, &combined, &bound, run)? else {
                            break;
                        };
                        r
                    };
                    let Some(inv) = field.modulus.inverse(field.residue(r.denominator())) else {
                        break;
                    };
                    if field.multiply(field.residue(r.numerator()), inv) != expected {
                        break;
                    }
                    d = super::lcm(&d, r.denominator(), run)?;
                    bits = bits.max(
                        r.numerator()
                            .bit_length()
                            .saturating_sub(r.denominator().bit_length()),
                    );
                    matches += 1;
                }
                if matches == WITNESSES {
                    // A projection may lose factors of the full denominator.
                    // Include the leading coefficient of the integral f, a
                    // common source of such factors when reducing modulo f.
                    // There is no requirement for this guess to succeed.
                    let d = d.multiply(&compact[0].denominator, run)?;
                    bits += d.bit_length();
                    let rows = vec![d; compact.len() - 1];
                    inverses.push(PrimeImage { field, inverse });
                    return complete(compact, matrix_bits, rows, bits, n, inverses, run);
                }
            }
            let m = field.modulus;
            let inv = m
                .inverse(field.residue(&combined))
                .expect("distinct primes");
            for (r, a) in residues.iter_mut().zip(image) {
                let delta = m.subtract(a, field.residue(r));
                let digit = field.multiply(delta, inv);
                if digit != 0 {
                    *r = std::mem::replace(r, Integer::ZERO)
                        .add_owned(combined.multiply(&Integer::from_u64(digit), run)?);
                }
            }
            combined.multiply_assign(&Integer::from_u64(p), run)?;
            inverses.push(PrimeImage { field, inverse });
        }
        if inverses.is_empty() && trials >= 8 {
            return Ok(None);
        }
    }
    Ok(None)
}

fn witness(
    field: Field,
    compact: &[Column],
    projected: &Column,
    good_denominator: &Integer,
    n: usize,
    run: &Run,
) -> Result<Option<(PrimeImage, [u64; WITNESSES])>, PolynomialError> {
    run.check()?;
    if field.residue(good_denominator) == 0 {
        return Ok(None);
    }
    let Some(scale) = field.inverse(field.residue(&projected.denominator)) else {
        return Ok(None);
    };
    let Some(inverse) = operator(&compact[0], n, &field, run)? else {
        return Ok(None);
    };
    let image = witness_image(projected, &inverse, scale, &field);
    Ok(Some((PrimeImage { field, inverse }, image)))
}

fn complete(
    compact: &[Column],
    matrix_bits: u64,
    denominators: Vec<Integer>,
    bits: u64,
    n: usize,
    inverses: Vec<PrimeImage>,
    run: &Run,
) -> Result<Option<Vec<Column>>, PolynomialError> {
    let mut samples = Vec::new();
    let residual_overhead = matrix_bits + u64::from((n + 1).ilog2() + 1);
    // The two projected coefficients estimate the scale, not the tallest
    // coefficient in the whole row. Leave room for growth across the
    // powers and for factors that were lost in the projection.
    let slack = if n > 64 { 8 * n as u64 } else { 16 };
    let mut next_check = (bits + residual_overhead + slack).div_ceil(61) as usize;
    let mut inverses = inverses.as_slice();
    while !inverses.is_empty() {
        // Keep the same image prefix and certificate regardless of thread
        // count. Most cases lift once; only a failed bound needs more images.
        let take = (next_check - samples.len()).min(inverses.len());
        let (prefix, rest) = inverses.split_at(take);
        inverses = rest;
        if n >= 48 && prefix.len() >= 16 && run.threads() > 1 {
            let chunks: Vec<_> = prefix.chunks(8).collect();
            let blocks = map_in_order(run, &chunks, |_, chunk| {
                let mut block = Vec::with_capacity(chunk.len());
                append_images(&mut block, chunk, compact, &denominators, run)?;
                Ok::<_, PolynomialError>(block)
            })?;
            samples.extend(blocks.into_iter().flatten());
        } else {
            append_images(&mut samples, prefix, compact, &denominators, run)?;
        }
        if samples.len() >= next_check {
            let lifted = crt::lift(&samples, run)?;
            if let Some(rows) =
                certify_unweighted(compact, &denominators, lifted, residual_overhead, n, run)?
            {
                return Ok(Some(rows));
            }
            // Try again if the projection underestimated coefficient
            // heights. A wider row is expensive to re-lift, so grow the
            // sample geometrically rather than repeating near-identical CRTs.
            next_check += if n > 64 { (next_check / 4).max(8) } else { 8 };
        }
    }
    Ok(None)
}

fn certify_unweighted(
    compact: &[Column],
    denominators: &[Integer],
    lifted: crt::Lift,
    residual_overhead: u64,
    n: usize,
    run: &Run,
) -> Result<Option<Vec<Column>>, PolynomialError> {
    let modulus_bits = lifted.modulus.bit_length() - 1;
    let Some(bits) = modulus_bits.checked_sub(residual_overhead) else {
        return Ok(None);
    };
    let half = lifted.modulus.shift_right_toward_zero(1);
    let mut rows = Vec::with_capacity(compact.len());
    rows.push(Column {
        numerators: compact[0].numerators.clone(),
        denominator: compact[0].denominator.clone(),
    });
    // The certified compact relations can be unweighted in each field,
    // where f' is invertible and the input maps specialize. Multiplying
    // both sides by another integer preserves all of those congruences.
    // The residual of the cleared Krylov equation is a sum of n+1
    // products. The height limit therefore makes it too small to be a
    // nonzero multiple of the product of the primes.
    for (denominator, values) in denominators.iter().zip(lifted.values.chunks_exact(n)) {
        let Some(row) = recover_row(denominator, values, &lifted.modulus, &half, bits, run)? else {
            return Ok(None);
        };
        rows.push(row);
    }
    Ok(Some(rows))
}

fn recover_row(
    denominator: &Integer,
    values: &[Integer],
    modulus: &Integer,
    half: &Integer,
    bits: u64,
    run: &Run,
) -> Result<Option<Column>, PolynomialError> {
    let bound = Integer::ONE.shift_left(bits);
    let mut denominator = denominator.clone();
    let mut scale = Integer::ONE;
    // The projection can cancel factors that individual coefficients still
    // need. Discover those factors from the outliers and rescale the same
    // CRT values instead of generating another set of prime images.
    let wide = values.len() > 64;
    'retry: for _ in 0..=4 {
        if denominator.bit_length() > bits {
            return Ok(None);
        }
        let mut numerators = Vec::with_capacity(values.len());
        for value in values.iter().rev() {
            let value = if scale == Integer::ONE {
                value.clone()
            } else {
                value.multiply(&scale, run)?.divide_floor(modulus, run)?.1
            };
            let centered = if &value > half {
                value.subtract(modulus)
            } else {
                value.clone()
            };
            if centered.bit_length() <= bits {
                numerators.push(centered);
                continue;
            }
            if wide
                && let Some(q) = reconstruct::fraction(&value, modulus, &bound, run)?
                && q.denominator() != &Integer::ONE
            {
                scale.multiply_assign(q.denominator(), run)?;
                denominator.multiply_assign(q.denominator(), run)?;
                continue 'retry;
            }
            return Ok(None);
        }
        numerators.reverse();
        return Ok(Some(Column {
            denominator,
            numerators,
        }));
    }
    Ok(None)
}

fn append_images(
    samples: &mut Vec<(u64, Vec<u64>)>,
    prefix: &[PrimeImage],
    compact: &[Column],
    denominators: &[Integer],
    run: &Run,
) -> Result<(), PolynomialError> {
    for PrimeImage { field, inverse } in prefix {
        run.check()?;
        if let Some(image) = complete_image(compact, denominators, inverse, field) {
            samples.push((field.modulus.value(), image));
        }
    }
    Ok(())
}

pub(super) struct Primes(u64);
impl Primes {
    pub(super) fn new() -> Self {
        Self(Field::BASE - 1)
    }
    pub(super) fn next(&mut self) -> Option<Field> {
        while self.0 > Field::BASE - Field::MAX_GAP {
            let p = self.0;
            self.0 -= 2;
            if is_prime_u64(p) {
                return Some(Field::new(p));
            }
        }
        None
    }
}

fn operator(
    power: &Column,
    n: usize,
    field: &Field,
    run: &Run,
) -> Result<Option<Inverse>, PolynomialError> {
    let m = field.modulus;
    let lead = field.residue(&power.denominator);
    let Some(lead_inverse) = m.inverse(lead) else {
        return Ok(None);
    };
    let mut f: Vec<_> = power
        .numerators
        .iter()
        .map(|v| m.negate(field.residue(v)))
        .collect();
    let mut g: Vec<_> = f
        .iter()
        .enumerate()
        .skip(1)
        .map(|(i, &v)| field.multiply(i as u64, v))
        .collect();
    f.push(lead);
    g.push(field.multiply(n as u64, lead));
    let Some(mut inverse) = bezout(&f, g, field, run)? else {
        return Ok(None);
    };
    // F = D*f, so undo G=F' and multiply by D to undo f'.
    let scale = lead;
    inverse
        .iter_mut()
        .for_each(|v| *v = field.multiply(*v, scale));
    inverse.resize(n, 0);
    let reduction = f[..n]
        .iter()
        .map(|&v| m.negate(field.multiply(v, lead_inverse)))
        .collect();
    Ok(Some(Inverse {
        coefficients: inverse,
        reduction,
    }))
}

fn project(rows: &[Column], n: usize, run: &Run) -> Result<Column, PolynomialError> {
    let denominator = rows
        .iter()
        .try_fold(Integer::ONE, |d, row| super::lcm(&d, &row.denominator, run))?;
    let mut numerators = vec![Integer::ZERO; n];
    for (j, row) in rows.iter().enumerate() {
        let scale = super::quotient(&denominator, &row.denominator, run)?
            .multiply(&Integer::from_u64(j as u64 + 1), run)?;
        for (v, x) in numerators.iter_mut().zip(&row.numerators) {
            *v = std::mem::replace(v, Integer::ZERO).add_owned(x.multiply(&scale, run)?);
        }
    }
    Ok(Column {
        denominator,
        numerators,
    })
}

fn witness_image(
    projected: &Column,
    inverse: &Inverse,
    scale: u64,
    field: &Field,
) -> [u64; WITNESSES] {
    let mut vector = inverse.coefficients.clone();
    let axes = [1, 3];
    let mut result = [0_u128; WITNESSES];
    for (i, value) in projected.numerators.iter().enumerate() {
        if i != 0 && i % PRODUCT_BLOCK == 0 {
            result
                .iter_mut()
                .for_each(|v| *v = u128::from(field.reduce(*v)));
        }
        let coeff = field.residue(value);
        for (entry, axis) in result.iter_mut().zip(axes) {
            *entry += u128::from(coeff) * u128::from(vector[axis]);
        }
        advance(&mut vector, &inverse.reduction, field);
    }

    result.map(|v| field.multiply(field.reduce(v), scale))
}

fn complete_image(
    compact: &[Column],
    denominators: &[Integer],
    inverse: &Inverse,
    field: &Field,
) -> Option<Vec<u64>> {
    let mut vector = inverse.coefficients.clone();
    let n = vector.len();
    let scales: Option<Vec<_>> = compact[1..]
        .iter()
        .zip(denominators)
        .map(|(row, d)| {
            field
                .modulus
                .inverse(field.residue(&row.denominator))
                .map(|v| field.multiply(v, field.residue(d)))
        })
        .collect();
    let scales = scales?;
    let rows: Vec<Vec<_>> = compact[1..]
        .iter()
        .zip(scales)
        .map(|(row, scale)| {
            row.numerators
                .iter()
                .map(|v| field.multiply(field.residue(v), scale))
                .collect()
        })
        .collect();
    let mut result = vec![0_u128; n * rows.len()];
    for i in 0..n {
        if i != 0 && i % PRODUCT_BLOCK == 0 {
            result
                .iter_mut()
                .for_each(|v| *v = u128::from(field.reduce(*v)));
        }
        for (out, row) in result.chunks_exact_mut(n).zip(&rows) {
            let c = u128::from(row[i]);
            if c != 0 {
                for (v, &x) in out.iter_mut().zip(&vector) {
                    *v += c * u128::from(x);
                }
            }
        }
        advance(&mut vector, &inverse.reduction, field);
    }
    Some(result.into_iter().map(|v| field.reduce(v)).collect())
}

fn bezout(
    f: &[u64],
    mut b: Vec<u64>,
    field: &Field,
    run: &Run,
) -> Result<Option<Vec<u64>>, PolynomialError> {
    let m = field.modulus;
    let mut a = f.to_vec();
    let mut s = Vec::new();
    let mut t = vec![1];
    while let Some(&head) = b.last() {
        run.check()?;
        let inverse = field.inverse(head).expect("nonzero field element");
        if b.len() == 1 {
            for x in &mut t {
                *x = field.multiply(*x, inverse);
            }
            return Ok(Some(t));
        }
        let a_degree = a.len() - 1;
        let b_degree = b.len() - 1;
        let gap = a_degree - b_degree;
        s.resize(s.len().max(t.len() + gap), 0);
        if gap == 1 {
            let q1 = m.negate(field.multiply(a[b_degree + 1], inverse));
            let top = field.multiply_add(q1, b[b_degree - 1], a[b_degree]);
            let q0 = m.negate(field.multiply(top, inverse));
            linear_remainder(&mut a[..b_degree], &b, q0, q1, field);
            linear_remainder(&mut s, &t, q0, q1, field);
        } else {
            for i in (0..=gap).rev() {
                let q = m.negate(field.multiply(a[i + b_degree], inverse));
                if q != 0 {
                    add_scaled(&mut a[i..i + b_degree], &b[..b_degree], q, field);
                    add_scaled(&mut s[i..], &t, q, field);
                }
            }
        }
        a.truncate(b_degree);
        trim(&mut a);
        if a.is_empty() {
            return Ok(None);
        }
        trim(&mut s);
        std::mem::swap(&mut a, &mut b);
        std::mem::swap(&mut s, &mut t);
    }
    Ok(None)
}

fn trim(row: &mut Vec<u64>) {
    row.truncate(row.iter().rposition(|&v| v != 0).map_or(0, |i| i + 1));
}

// The typical Euclidean step has a linear quotient. Combine its two
// updates before reducing; the 61-bit field leaves carry space for both.
fn linear_remainder(left: &mut [u64], right: &[u64], q0: u64, q1: u64, field: &Field) {
    let q0 = u128::from(q0);
    let q1 = u128::from(q1);
    let common = left.len().min(right.len());
    let mut previous = 0;
    for (v, &c) in left[..common].iter_mut().zip(right) {
        *v = field.reduce(u128::from(*v) + q0 * u128::from(c) + q1 * u128::from(previous));
        previous = c;
    }
    if let Some(v) = left.get_mut(common) {
        *v = field.reduce(u128::from(*v) + q1 * u128::from(previous));
    }
}

fn add_scaled(left: &mut [u64], right: &[u64], factor: u64, field: &Field) {
    for (v, &c) in left.iter_mut().zip(right) {
        *v = field.multiply_add(factor, c, *v);
    }
}

fn advance(vector: &mut [u64], reduction: &[u64], field: &Field) {
    let h = vector[vector.len() - 1];
    for i in (1..vector.len()).rev() {
        vector[i] = field.multiply_add(h, reduction[i], vector[i - 1]);
    }
    vector[0] = field.multiply(h, reduction[0]);
}
