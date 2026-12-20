//! Output-sensitive powering for affinely independent monomial supports.

use verin_arithmetic::Integer;
use verin_execution::Run;

use super::{Monomial, MultivariateIntegerPolynomial, PolynomialError};

type Term = (Monomial, Integer);

impl MultivariateIntegerPolynomial {
    /// The nonnegative integer power. A support with no affine dependencies
    /// has exactly one composition of multiplicities per output monomial;
    /// enumerate those coefficients directly instead of convolving powers.
    pub fn power(&self, exponent: u64, run: &Run) -> Result<Self, PolynomialError> {
        run.check()?;
        let terms = &self.terms;
        if let [(monomial, coefficient)] = terms.as_slice() {
            if let Ok(exponent) = u32::try_from(exponent) {
                let exponents = monomial
                    .exponents()
                    .iter()
                    .map(|&e| {
                        e.checked_mul(exponent)
                            .ok_or(PolynomialError::ExponentOverflow)
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                return Ok(self.with_terms(vec![(
                    Monomial::new(exponents),
                    coefficient.power(exponent, run)?,
                )]));
            }
            if monomial.total_degree() != 0 {
                return Err(PolynomialError::ExponentOverflow);
            }
            // The exponent limit is on variable degrees, not on raising
            // a constant to a power. Use the full-width binary fallback.
        }
        // Small powers won't repay the rank and coefficient-table setup.
        // Bound the rank preflight and the depth of the enumeration stack.
        if exponent >= 8
            && (2..=32).contains(&terms.len())
            && terms.len() - 1 <= self.variable_count
            && independent(terms, run)?
        {
            let exponent =
                u32::try_from(exponent).map_err(|_| PolynomialError::ExponentOverflow)?;
            if terms.iter().any(|(monomial, _)| {
                monomial
                    .exponents()
                    .iter()
                    .any(|&e| e.checked_mul(exponent).is_none())
            }) {
                return Err(PolynomialError::ExponentOverflow);
            }
            let result = multinomial(terms, self.variable_count, exponent, run)?;
            return Self::new(self.variable_count, self.order, result);
        }
        let mut result = None::<Self>;
        let mut square = self.clone();
        let mut remaining = exponent;
        while remaining != 0 {
            if remaining & 1 != 0 {
                result = Some(match result {
                    Some(product) => product.multiply(&square, run)?,
                    None => square.clone(),
                });
            }
            remaining >>= 1;
            if remaining != 0 {
                square = square.multiply(&square, run)?;
            }
        }
        Ok(result.unwrap_or_else(|| Self::constant(self.variable_count, self.order, Integer::ONE)))
    }
}

/// Full row rank of exponent differences over this prime implies full row
/// rank over the rationals. A lost pivot only rules out the fast path.
fn independent(terms: &[Term], run: &Run) -> Result<bool, PolynomialError> {
    const PRIME: u32 = 65_521;
    let (anchor, _) = &terms[0];
    let mut rows: Vec<Vec<u32>> = terms[1..]
        .iter()
        .map(|(m, _)| {
            m.exponents()
                .iter()
                .zip(anchor.exponents())
                .map(|(&a, &b)| (a % PRIME + PRIME - b % PRIME) % PRIME)
                .collect()
        })
        .collect();
    let mut rank = 0;
    for column in 0..anchor.variable_count() {
        run.check()?;
        let Some(pivot) = (rank..rows.len()).find(|&row| rows[row][column] != 0) else {
            continue;
        };
        rows.swap(rank, pivot);
        let (done, rest) = rows.split_at_mut(rank + 1);
        let top = &done[rank];
        for row in rest {
            let factor = row[column];
            if factor == 0 {
                continue;
            }
            for (value, &leading) in row[column..].iter_mut().zip(&top[column..]) {
                *value = (*value * top[column] % PRIME + PRIME - factor * leading % PRIME) % PRIME;
            }
        }
        rank += 1;
        if rank == rows.len() {
            return Ok(true);
        }
    }
    Ok(false)
}

fn multinomial(
    terms: &[Term],
    variables: usize,
    exponent: u32,
    run: &Run,
) -> Result<Vec<Term>, PolynomialError> {
    let mut bases = Vec::with_capacity(terms.len());
    for (monomial, coefficient) in terms {
        let mut powers = vec![Integer::ONE];
        // Unit coefficients do not need an exponent-sized table.
        if coefficient.abs() != Integer::ONE {
            for i in 0..exponent as usize {
                powers.push(powers[i].multiply(coefficient, run)?);
            }
        }
        bases.push(Base {
            exponents: monomial.exponents(),
            powers,
            negative: coefficient.is_negative(),
        });
    }
    let mut scratch = vec![vec![0; variables]; terms.len() + 1];
    let mut output = Vec::new();
    enumerate(
        run,
        &bases,
        &Integer::ONE,
        exponent,
        &mut scratch,
        &mut output,
    )?;
    Ok(output)
}

struct Base<'a> {
    exponents: &'a [u32],
    powers: Vec<Integer>,
    negative: bool,
}

impl Base<'_> {
    fn scale(
        &self,
        coefficient: &Integer,
        power: u32,
        run: &Run,
    ) -> Result<Integer, PolynomialError> {
        if self.powers.len() == 1 {
            return Ok(if self.negative && !power.is_multiple_of(2) {
                coefficient.negate()
            } else {
                coefficient.clone()
            });
        }
        Ok(coefficient.multiply(&self.powers[power as usize], run)?)
    }
}

fn enumerate(
    run: &Run,
    bases: &[Base<'_>],
    prefix: &Integer,
    remaining: u32,
    scratch: &mut [Vec<u32>],
    terms: &mut Vec<Term>,
) -> Result<(), PolynomialError> {
    let (base, rest) = bases.split_first().expect("at least one base");
    let (offset, next) = scratch.split_at_mut(1);
    let offset = &offset[0];
    if rest.is_empty() {
        run.check()?;
        for ((out, &old), &step) in next[0].iter_mut().zip(offset).zip(base.exponents) {
            *out = old + remaining * step;
        }
        terms.push((
            Monomial::from_slice(&next[0]),
            base.scale(prefix, remaining, run)?,
        ));
        return Ok(());
    }
    let mut coefficient = prefix.clone();
    for j in 0..=remaining {
        // coefficient = prefix · binomial(remaining, j), always an integer.
        for ((out, &old), &step) in next[0].iter_mut().zip(offset).zip(base.exponents) {
            *out = old + j * step;
        }
        enumerate(
            run,
            rest,
            &base.scale(&coefficient, j, run)?,
            remaining - j,
            next,
            terms,
        )?;
        if j < remaining {
            coefficient = coefficient
                .multiply(&Integer::from_u64(u64::from(remaining - j)), run)?
                .divide_floor(&Integer::from_u64(u64::from(j) + 1), run)?
                .0;
        }
    }
    Ok(())
}
