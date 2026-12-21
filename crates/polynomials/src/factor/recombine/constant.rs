//! Find promising subsets by matching their constant coefficients to
//! divisors of lc(F)*F(0). With unit constants modulo the lift precision,
//! subset products can be matched in two halves instead of tried in
//! increasing cardinality. This is only a reconstruction heuristic at
//! short precision; every resulting polynomial still needs exact division.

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
    let mut targets = Vec::new();
    let value = value as u64;
    let mut d = 1;
    while d * d <= value {
        run.check()?;
        if value.is_multiple_of(d) {
            for c in [d, value / d] {
                let target = modulus.multiply(scale, c % m);
                targets.extend([target, modulus.negate(target)]);
            }
        }
        d += 1;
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
            if let Some(left) = search.extract(&indices, run)? {
                return Ok(Some(TrialSplit::new(
                    left,
                    search.remaining,
                    factors,
                    &indices,
                )));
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
