//! Van Hoeij-style modular trace knapsack for large square-free images.
//! Floating-point LLL is heuristic; exact integer bounds and divisions
//! are the only decisions used to accept a recombination.

mod reduction;

use verin_arithmetic::Integer;
use verin_execution::Run;

use super::{Piece, evidence};
use crate::{IntegerPolynomial, ModularPolynomial, PolynomialError};

const Q_BITS: u64 = 37;
const Q: i128 = 1 << Q_BITS;
const MAX_WIDTH: usize = 40;

fn applicable(input: &IntegerPolynomial, count: usize) -> bool {
    let degree = input.coefficients().len() - 1;
    let minimum = if degree > 512 { 17 } else { 33 };
    // Lattice dimension depends on the number of leaves, not the degree.
    // Bound lift and reconstruction work separately from that dimension.
    (minimum..=144).contains(&count)
        && degree <= 1536
        && input.leading_coefficient() == Integer::ONE
}

pub(super) fn partition(
    input: &IntegerPolynomial,
    factors: &[ModularPolynomial],
    primes: &[u64],
    run: &Run,
) -> Result<Option<Vec<Piece>>, PolynomialError> {
    let n = input.coefficients().len() - 1;
    let r = factors.len();
    if !applicable(input, r) {
        return Ok(None);
    }
    // For a monic polynomial, |a_(n−i)| < (R/2)^i for every nonzero
    // lower coefficient gives |root| < R by the geometric sum bound.
    let radius_bits = 1
        + (1..=n)
            .map(|i| input.coefficient(n - i).bit_length().div_ceil(i as u64))
            .max()
            .unwrap_or(0);
    let bound = Integer::from_u64(n as u64).shift_left(radius_bits * MAX_WIDTH as u64 + Q_BITS);
    let (modulus, leaves) = super::lift::lift_above(input, factors, &bound, run)?;
    let all = leaves
        .iter()
        .map(|leaf| scaled_traces(leaf, &modulus, run))
        .collect::<Result<Vec<_>, _>>()?;
    // A zero column gives no information (e.g. odd traces of even leaves).
    let informative: Vec<_> = (0..MAX_WIDTH)
        .filter(|&j| all.iter().any(|row| row[j] != 0))
        .collect();
    for width in [10, 22, MAX_WIDTH] {
        let width = width.min(informative.len());
        if width == 0 {
            return Ok(None);
        }
        // Let v be the 0/1 indicator of an integral factor's leaves, A
        // the matrix of rounded scaled traces, and t the centered residue
        // of A v modulo Q. Newton sums add under multiplication, so each
        // coordinate of t has magnitude at most 1 + r/2: under one unit
        // from the true trace and at most half a unit per rounded leaf.
        // The initial dual rows [Q I, 0; −A, weight I] pair with
        // (v, t/weight) to give integer multiples of Q.
        let mut rows = vec![vec![0; r + width]; r + width];
        let weight = 1 + (r as i128 + 1) / 2;
        for (i, row) in rows[..r].iter_mut().enumerate() {
            row[i] = Q;
        }
        for (j, &k) in informative[..width].iter().enumerate() {
            let row = &mut rows[r + j];
            for (value, traces) in row.iter_mut().zip(&all) {
                *value = -traces[k];
            }
            row[r + j] = weight;
        }
        let mut basis = reduction::Basis::new(rows, r);
        if basis.reduce(run)? {
            let groups = groups(basis, r, run)?;
            if groups.len() < r {
                let prime = factors[0].modulus().value();
                if groups.len() == 1 {
                    return Ok(Some(vec![(input.clone(), evidence(prime, r, primes))]));
                }
                // A group cannot split, but it could be only part of a
                // true factor. Accept only if every group reconstructs
                // an exact divisor and the quotients exhaust the input.
                // Insufficient lift precision safely falls back as well.
                let mut result = Vec::with_capacity(groups.len());
                let mut rest = input.clone();
                for group in &groups {
                    run.check()?;
                    let mut divisor = IntegerPolynomial::constant(Integer::ONE);
                    for &i in group {
                        divisor = super::lift::reduce(
                            &divisor.multiply(&leaves[i], run)?,
                            &modulus,
                            run,
                        )?;
                    }
                    match rest.divide_exact(&divisor, run) {
                        Ok(q) => rest = q,
                        Err(PolynomialError::NotDivisible) => break,
                        Err(error) => return Err(error),
                    }
                    result.push((divisor, evidence(prime, group.len(), primes)));
                }
                if result.len() == groups.len()
                    && rest.degree() == Some(0)
                    && rest.leading_coefficient() == Integer::ONE
                {
                    return Ok(Some(result));
                }
            }
        }
        if width == informative.len() {
            break;
        }
    }
    Ok(None)
}

fn scaled_traces(
    leaf: &IntegerPolynomial,
    modulus: &Integer,
    run: &Run,
) -> Result<Vec<i128>, PolynomialError> {
    let coeff = leaf.coefficients();
    let d = coeff.len() - 1;
    let mut sums: Vec<Integer> = Vec::with_capacity(MAX_WIDTH);
    let mut rounded = Vec::with_capacity(MAX_WIDTH);
    let half = modulus.shift_right_toward_zero(1);
    for k in 1..=MAX_WIDTH {
        run.check()?;
        let mut x = if k <= d {
            coeff[d - k].multiply(&Integer::from_u64(k as u64), run)?
        } else {
            Integer::ZERO
        };
        for j in 1..=d.min(k - 1) {
            x = x.add(&coeff[d - j].multiply(&sums[k - j - 1], run)?);
        }
        let rem = super::lift::centered(&x.negate(), modulus, run)?;
        let a = rem
            .shift_left(Q_BITS)
            .add(&half)
            .divide_floor(modulus, run)?
            .0;
        rounded.push(a.to_i128().expect("rounded residue fits the scale"));
        sums.push(rem);
    }
    Ok(rounded)
}

fn groups(
    basis: reduction::Basis,
    r: usize,
    run: &Run,
) -> Result<Vec<Vec<usize>>, PolynomialError> {
    let mut kept = Vec::new();
    for (j, row) in basis.rows.iter().enumerate() {
        run.check()?;
        if !excluded(row, r).unwrap_or(false) {
            kept.push(j);
        }
    }
    // Every row removed above pairs to exactly zero: the bound is
    // strict and the pairing is still a multiple of Q. Apply the exact
    // inverse row operations to recover the original pairings Q*v_i
    // from the kept ones. Equal inverse rows on those columns force
    // equal membership in every integral factor.
    let mut parts: Vec<Vec<usize>> = Vec::new();
    for i in 0..r {
        run.check()?;
        if let Some(group) = parts.iter_mut().find(|group| {
            kept.iter()
                .all(|&j| basis.inverse_columns[j][i] == basis.inverse_columns[j][group[0]])
        }) {
            group.push(i);
        } else {
            parts.push(vec![i]);
        }
    }
    Ok(parts)
}

fn excluded(row: &[i128], r: usize) -> Option<bool> {
    let uncertainty = row[r..]
        .iter()
        .try_fold(0i128, |s, &x| s.checked_add(x.checked_abs()?))?;
    let (mut lo, mut hi) = (uncertainty.checked_neg()?, uncertainty);
    for &v in &row[..r] {
        lo = lo.checked_add(v.min(0))?;
        hi = hi.checked_add(v.max(0))?;
    }
    Some(lo > -Q && hi < Q)
}
