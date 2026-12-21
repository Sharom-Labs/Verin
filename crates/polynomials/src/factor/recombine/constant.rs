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
    let mut attempts = 0;
    for target in targets {
        for (a, &inverse) in first.iter().enumerate() {
            run.check()?;
            let product = modulus.multiply(target, inverse);
            let start = second.partition_point(|&(v, _)| v < product);
            for &(_, b) in second[start..].iter().take_while(|&&(v, _)| v == product) {
                let mask = (b << middle) | (a << 1) | 1;
                if mask == (1 << count) - 1 {
                    continue;
                }
                attempts += 1;
                if attempts > 256 {
                    return Ok(None);
                }
                let indices: Vec<_> = (0..count).filter(|&i| mask & (1 << i) != 0).collect();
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
