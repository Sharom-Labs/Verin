//! Find promising subsets by matching their constant coefficients to
//! divisors of lc(F)*F(0). With unit constants modulo the lift precision,
//! subset products can be matched in two halves instead of tried in
//! increasing cardinality. This is only a reconstruction heuristic at
//! short precision; every resulting polynomial still needs exact division.

use verin_arithmetic::Integer;

use verin_execution::Run;
use verin_number_theory::{Modulus, remainder_u64};

use super::{Search, TrialSplit};
use crate::{IntegerPolynomial, ModularPolynomial, PolynomialError};

pub(super) fn applicable(
    input: &IntegerPolynomial,
    factors: &[ModularPolynomial],
    run: &Run,
) -> Result<bool, PolynomialError> {
    if !(8..=26).contains(&factors.len()) || factors.iter().any(|f| f.coefficient(0) == 0) {
        return Ok(false);
    }
    Ok(scaled_constant(input, run)?.is_some())
}

fn scaled_constant(input: &IntegerPolynomial, run: &Run) -> Result<Option<i64>, PolynomialError> {
    Ok(input
        .coefficient(0)
        .multiply(&input.leading_coefficient(), run)?
        .abs()
        .to_i64()
        .filter(|&n| (1..=1 << 24).contains(&n)))
}

/// Every proper integral divisor has lc(G) dividing lc(F), and its
/// constant divides F(0). Its scaled constant is therefore one of the
/// signed divisors of lc(F)*F(0), *even at short lift precision*.
/// Compare all subset residues to that complete set, not to guesses
/// about the size of the lifted coefficients.
pub(super) fn excludes_split(
    input: &IntegerPolynomial,
    precision: &Integer,
    leaves: &[IntegerPolynomial],
    possible: &[bool],
    run: &Run,
) -> Result<bool, PolynomialError> {
    let Some(modulus) = precision.to_i64().and_then(|m| Modulus::new(m as u64)) else {
        return Ok(false);
    };
    if !(2..=16).contains(&leaves.len()) {
        return Ok(false);
    }
    let Some(value) = scaled_constant(input, run)? else {
        return Ok(false);
    };
    let m = modulus.value();
    let mut residues = signed_divisors(value as u64, modulus, run)?;
    residues.sort_unstable();
    let constants: Vec<_> = leaves
        .iter()
        .map(|f| remainder_u64(&f.coefficient(0), m))
        .collect();
    let degrees: Vec<_> = leaves
        .iter()
        .map(|f| f.degree().expect("nonconstant leaf"))
        .collect();
    let whole = input.degree().expect("nonconstant child");
    let leading = remainder_u64(&input.leading_coefficient(), m);
    let mut partial = vec![(leading, 0); 1 << (leaves.len() - 1)];
    // Every split has a side not containing the last leaf.
    for mask in 1..partial.len() {
        if mask.is_multiple_of(128) {
            run.check()?;
        }
        let i = mask.trailing_zeros() as usize;
        let (r, d) = partial[mask & (mask - 1)];
        let (r, d) = (modulus.multiply(r, constants[i]), d + degrees[i]);
        if possible[d] && possible[whole - d] && residues.binary_search(&r).is_ok() {
            return Ok(false);
        }
        partial[mask] = (r, d);
    }
    Ok(true)
}

fn signed_divisors(value: u64, modulus: Modulus, run: &Run) -> Result<Vec<u64>, PolynomialError> {
    let mut residues = Vec::new();
    let mut d = 1;
    while d * d <= value {
        run.check()?;
        if value.is_multiple_of(d) {
            for c in [d, value / d] {
                let residue = modulus.reduce(c);
                residues.extend([residue, modulus.negate(residue)]);
            }
        }
        d += 1;
    }
    Ok(residues)
}

pub(super) fn split(
    mut search: Search<'_>,
    factors: &[ModularPolynomial],
    run: &Run,
) -> Result<Option<TrialSplit>, PolynomialError> {
    let count = factors.len();
    if !(8..=26).contains(&count) {
        return Ok(None);
    }
    let leading = search.remaining.leading_coefficient();
    let Some(value) = scaled_constant(&search.remaining, run)? else {
        return Ok(None);
    };
    let Some(modulus) = search.modulus.to_i64().and_then(|m| Modulus::new(m as u64)) else {
        return Ok(None);
    };
    let m = modulus.value();
    let Some(inv_leading) = modulus.inverse(remainder_u64(&leading, m)) else {
        return Ok(None);
    };
    let residues: Vec<_> = search
        .leaves
        .iter()
        .map(|p| remainder_u64(&p.coefficient(0), m))
        .collect();
    let Some(inverses) = residues
        .iter()
        .map(|&c| modulus.inverse(c))
        .collect::<Option<Vec<_>>>()
    else {
        return Ok(None);
    };
    // Every proper factor has a complementary factor. Only look at subsets
    // containing the first leaf, so we consider each partition once.
    let middle = count / 2;
    let first = subset_products(&inverses[1..middle], modulus, run)?;
    let mut second: Vec<_> = subset_products(&residues[middle..], modulus, run)?
        .into_iter()
        .enumerate()
        .map(|(mask, product)| (product, mask))
        .collect();
    second.sort_unstable();
    let scale = modulus.multiply(inv_leading, inverses[0]);
    let mut targets = signed_divisors(value as u64, modulus, run)?;
    for target in &mut targets {
        *target = modulus.multiply(scale, *target);
    }
    targets.sort_unstable();
    targets.dedup();
    // Bound work on very composite constants. The ordinary trial and
    // certified fallbacks are unchanged if this probe cannot help.
    if targets.len() * first.len() > 1 << 20 {
        return Ok(None);
    }
    let full_mask = (1 << count) - 1;
    let whole = search.remaining.degree().expect("positive degree");
    let degrees: Vec<_> = factors
        .iter()
        .map(|f| f.degree().expect("monic leaf"))
        .collect();
    let heads: Vec<[u64; 3]> = search
        .leaves
        .iter()
        .map(|leaf| {
            let degree = leaf.degree().expect("monic leaf");
            std::array::from_fn(|j| {
                degree
                    .checked_sub(j + 1)
                    .map_or(0, |i| remainder_u64(&leaf.coefficient(i), m))
            })
        })
        .collect();
    let leading = remainder_u64(&leading, m);
    let mut promising = Vec::new();
    'targets: for target in targets {
        for (a, &inverse) in first.iter().enumerate() {
            run.check()?;
            let product = modulus.multiply(target, inverse);
            let start = second.partition_point(|&(v, _)| v < product);
            for &(_, b) in second[start..].iter().take_while(|&&(v, _)| v == product) {
                let mask = (b << middle) | (a << 1) | 1;
                if mask == full_mask {
                    continue;
                }
                let degree: usize = degrees
                    .iter()
                    .enumerate()
                    .filter(|&(i, _)| mask & (1 << i) != 0)
                    .map(|(_, degree)| degree)
                    .sum();
                let first = if degree > whole - degree {
                    full_mask ^ mask
                } else {
                    mask
                };
                let other = full_mask ^ first;
                // A short lift is most likely to reconstruct a small
                // factor. Rate a subset by the size of its top few lifted
                // coefficients before multiplying out the whole candidate.
                // This orders guesses only; it excludes no subset.
                let score = |subset: usize| {
                    let mut row = [0; 3];
                    for (i, [x, y, z]) in heads.iter().copied().enumerate() {
                        if subset & (1 << i) != 0 {
                            row = [
                                modulus.add(row[0], x),
                                modulus.add(modulus.add(row[1], y), modulus.multiply(row[0], x)),
                                modulus.add(
                                    modulus.add(row[2], z),
                                    modulus.add(
                                        modulus.multiply(row[1], x),
                                        modulus.multiply(row[0], y),
                                    ),
                                ),
                            ];
                        }
                    }
                    row.into_iter()
                        .map(|r| {
                            let s = modulus.multiply(leading, r);
                            s.min(m - s)
                        })
                        .max()
                        .expect("three coefficients")
                };
                promising.push((
                    score(first).min(score(other)),
                    degree.min(whole - degree),
                    first,
                ));
                if promising.len() == 256 {
                    break 'targets;
                }
            }
        }
    }
    promising.sort_unstable();
    for (_, _, first) in promising {
        // The lower-degree candidate is cheaper to reconstruct. If its
        // coefficients do not fit the short lift, try the other orientation.
        for subset in [first, full_mask ^ first] {
            let indices: Vec<_> = (0..count).filter(|&i| subset & (1 << i) != 0).collect();
            if let Some(split) = TrialSplit::extract(&mut search, factors, &indices, run)? {
                return Ok(Some(split));
            }
        }
    }
    Ok(None)
}

// At each stage append the existing subsets with the next leaf included.
// The position within the array is the corresponding subset mask.
fn subset_products(
    values: &[u64],
    modulus: Modulus,
    run: &Run,
) -> Result<Vec<u64>, PolynomialError> {
    let mut result = Vec::with_capacity(1 << values.len());
    result.push(1);
    for &value in values {
        run.check()?;
        for i in 0..result.len() {
            result.push(modulus.multiply(result[i], value));
        }
    }
    Ok(result)
}
