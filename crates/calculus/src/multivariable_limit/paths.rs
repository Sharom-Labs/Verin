//! Nonexistence of a limit by two paths.
//!
//! A path is `xᵢ = aᵢ + pᵢ(t)`, `pᵢ` a polynomial without constant term,
//! `t → 0⁺`. Along it a quotient of polynomials is a quotient of polynomials
//! in `t`, whose limit its lowest terms give. Two paths with different
//! limits prove that there is none.
//!
//! In Lean: `tendsto_nhds_unique` after `Filter.Tendsto.comp` with the two
//! paths, which tend to the point inside the domain.

use std::cmp::Ordering;

use verin_kernel::{Ctx, Rational};

use super::polynomial::{Fraction, Polynomial, Refusal, whole};

/// Paths that are tried.
const LARGEST_COUNT: usize = 3_000;
/// Terms of the fraction, over all paths, that are substituted into.
const LARGEST_WORK: usize = 120_000;

/// A limit along a path, for `t → 0⁺`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PathLimit {
    Finite(Rational),
    PositiveInfinity,
    NegativeInfinity,
}

/// Terms `(coefficient, exponent)` of `t` for each variable.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Path {
    pub coordinates: Vec<Vec<(Rational, u32)>>,
    pub limit: PathLimit,
}

/// The limit of `fraction` along `coordinates`; `None` where the path is not
/// one (constant, or with a constant term) or leaves the domain.
pub(super) fn limit_along(
    ctx: &Ctx<'_>,
    fraction: &Fraction,
    coordinates: &[Vec<(Rational, u32)>],
) -> Result<Option<PathLimit>, Refusal> {
    let mut values = Vec::with_capacity(coordinates.len());
    for terms in coordinates {
        let mut value = Polynomial::zero(1);
        for (coefficient, exponent) in terms {
            if *exponent == 0 {
                return Ok(None);
            }
            let term = Polynomial::term(vec![*exponent], coefficient.clone());
            value = value.add(&term, ctx)?;
        }
        values.push(value);
    }
    if values.iter().all(Polynomial::is_zero) {
        return Ok(None);
    }
    let denominator = fraction.denominator.substitute(&values, ctx)?;
    // Nonzero for small t > 0 because it is a nonzero polynomial.
    let Some((low, bottom)) = denominator.terms.first_key_value() else {
        return Ok(None);
    };
    let numerator = fraction.numerator.substitute(&values, ctx)?;
    let Some((high, top)) = numerator.terms.first_key_value() else {
        return Ok(Some(PathLimit::Finite(Rational::ZERO)));
    };
    let ratio = top
        .divide(bottom, ctx.run())
        .map_err(verin_kernel::Error::from)?;
    Ok(Some(match high.cmp(low) {
        Ordering::Greater => PathLimit::Finite(Rational::ZERO),
        Ordering::Equal => PathLimit::Finite(ratio),
        Ordering::Less if ratio.signum() > 0 => PathLimit::PositiveInfinity,
        Ordering::Less => PathLimit::NegativeInfinity,
    }))
}

/// Two paths with different limits, if the search meets some.
pub(super) fn find(
    ctx: &Ctx<'_>,
    fraction: &Fraction,
    weights: Option<Vec<u32>>,
) -> Result<Option<[Path; 2]>, Refusal> {
    let count = fraction.denominator.count;
    let mut first: Option<Path> = None;
    let mut tried = 0;
    let size = fraction.numerator.terms.len() + fraction.denominator.terms.len();
    let largest_tried = LARGEST_COUNT.min(LARGEST_WORK / size.max(1));
    let mut visit = |coordinates: Vec<Vec<(Rational, u32)>>| -> Result<Option<[Path; 2]>, Refusal> {
        ctx.check()?;
        let limit = match limit_along(ctx, fraction, &coordinates) {
            Ok(Some(limit)) => limit,
            Ok(None) | Err(Refusal::Unsupported(_)) => return Ok(None),
            Err(error) => return Err(error),
        };
        let path = Path { coordinates, limit };
        match &first {
            Some(known) if known.limit != path.limit => Ok(Some([known.clone(), path])),
            Some(_) => Ok(None),
            None => {
                first = Some(path);
                Ok(None)
            }
        }
    };
    let coefficients = [
        whole(0),
        whole(1),
        whole(-1),
        whole(2),
        whole(-2),
        whole(1)
            .divide(&whole(2), ctx.run())
            .map_err(verin_kernel::Error::from)?,
    ];
    // Lines, then curves with the weights of the denominator, then others.
    let mut all_weights = vec![vec![1; count]];
    all_weights.extend(weights);
    let largest: u32 = if count <= 3 { 4 } else { 1 };
    for combination in combinations(count, largest as usize, LARGEST_COUNT) {
        all_weights.push(combination.iter().map(|w| *w as u32 + 1).collect());
    }
    for weights in all_weights {
        for choice in combinations(count, coefficients.len(), LARGEST_COUNT) {
            tried += 1;
            if tried > largest_tried {
                return Ok(None);
            }
            let coordinates = choice
                .iter()
                .zip(&weights)
                .map(|(c, w)| vec![(coefficients[*c].clone(), *w)])
                .collect();
            if let Some(found) = visit(coordinates)? {
                return Ok(Some(found));
            }
        }
        if tried == coefficients.len().pow(count.min(4) as u32) && count == 2 {
            // Curves that touch a line on which the denominator vanishes.
            for c in &coefficients[1..] {
                for bend in 2..=5 {
                    for side in [1, -1] {
                        let line = vec![(Rational::ONE, 1)];
                        let curve = vec![(c.clone(), 1), (whole(side), bend)];
                        for coordinates in [vec![line.clone(), curve.clone()], vec![curve, line]] {
                            if let Some(found) = visit(coordinates)? {
                                return Ok(Some(found));
                            }
                        }
                    }
                }
            }
        }
    }
    Ok(None)
}

/// All vectors of `count` digits below `base`, at most `largest` of them.
fn combinations(count: usize, base: usize, largest: usize) -> Vec<Vec<usize>> {
    let mut result = Vec::new();
    let mut digits = vec![0; count];
    loop {
        result.push(digits.clone());
        if result.len() >= largest {
            return result;
        }
        let mut position = 0;
        loop {
            if position == count {
                return result;
            }
            digits[position] += 1;
            if digits[position] < base {
                break;
            }
            digits[position] = 0;
            position += 1;
        }
    }
}
