//! Lift the smaller, derivative-weighted coefficients with wider primes
//! and batch CRT, then use the same exact Krylov residual certificate.

use verin_arithmetic::Integer;
use verin_execution::{Run, map_in_order};

use super::{
    Column, certify, cleared, crt, derivative, lcm, matches_image, reconstruct, solve_image,
    verifies,
};
use crate::PolynomialError;
use crate::groebner::{lifting::word::WideField, reduction::Element};

const TRIAL_LIMIT: usize = 256;

pub(in crate::groebner::shape) fn solve(
    columns: &[Column],
    operator_columns: &[Column],
    operator_denominator: &Integer,
    staircase: &[Vec<u32>],
    source: &[Element<Integer>],
    run: &Run,
) -> Result<Option<Vec<Column>>, PolynomialError> {
    let n = staircase.len();
    let operator = Operator::new(operator_columns, operator_denominator);
    let variables = &columns[n + 1..];
    let mut primes = derivative::Primes::new();
    let mut trials = 0;
    let mut samples = Vec::new();
    let mut next = 16;
    let mut candidate: Option<Vec<Column>> = None;
    while trials < TRIAL_LIMIT {
        let count = if candidate.is_some() {
            1
        } else if samples.is_empty() {
            4
        } else {
            next - samples.len()
        };
        let fields: Vec<_> = (0..count.min(TRIAL_LIMIT - trials))
            .map_while(|_| primes.next())
            .collect();
        if fields.is_empty() {
            break;
        }
        trials += fields.len();
        let make = |field: &WideField| Ok((*field, operator.image(variables, field, run)?));
        let images = if fields.len() >= 8 && run.threads() > 1 {
            let blocks: Vec<_> = fields.chunks(4).collect();
            map_in_order(run, &blocks, |_, block| {
                block
                    .iter()
                    .map(make)
                    .collect::<Result<Vec<_>, PolynomialError>>()
            })?
            .into_iter()
            .flatten()
            .collect()
        } else {
            fields
                .iter()
                .map(make)
                .collect::<Result<Vec<_>, PolynomialError>>()?
        };
        for (field, observed) in images {
            let Some(observed) = observed else {
                continue;
            };
            if let Some(rows) = candidate.take()
                && matches_image(&rows, &observed, &field)
            {
                let certificate = cleared(columns, run)?;
                if !verifies(&rows[..1], &certificate, n, run)? {
                    continue;
                }
                if rows.len() == 1 {
                    return Ok(Some(rows));
                }
                if certify::weighted(&rows, columns, staircase, source, run)? {
                    let bits = certificate
                        .iter()
                        .flatten()
                        .map(Integer::bit_length)
                        .max()
                        .unwrap_or(0);
                    let denominators = columns[n + 1..]
                        .iter()
                        .try_fold(operator_denominator.clone(), |d, col| {
                            lcm(&d, &col.denominator, run)
                        })?;
                    return derivative::undo_weighting(&rows, &denominators, bits, n, run);
                }
            }
            samples.push((field.modulus.value(), observed));
            if samples.len() == next {
                next += next / 2;
                let lift = crt::lift(&samples, run)?;
                let mut rows = Vec::with_capacity(columns.len() - n);
                for rhs in lift.values.chunks_exact(n) {
                    let Some(row) = reconstruct(rhs, &lift.modulus, run)? else {
                        break;
                    };
                    rows.push(row);
                }
                if rows.len() == columns.len() - n {
                    candidate = Some(rows);
                }
            }
        }
        if samples.is_empty() && trials >= 8 {
            break;
        }
    }
    Ok(None)
}

/// A singular prime image is a reason to try general exact FGLM first,
/// not evidence that the last variable fails to span over the rationals.
pub(in crate::groebner::shape) fn likely_singular(
    columns: &[Column],
    denominator: &Integer,
    run: &Run,
) -> Result<bool, PolynomialError> {
    let field = WideField::new(WideField::BASE - 1);
    if field.residue(denominator) == 0 {
        return Ok(false);
    }
    let operator = Operator::new(columns, denominator);
    Ok(operator.image(&[], &field, run)?.is_none())
}

/// Specialize multiplication by the last variable before taking its powers.
/// This reduces the few coefficients of the quotient map once per prime,
/// instead of reducing every limb of every growing exact Krylov column.
/// The separately computed exact columns are still used by the certificate.
struct Operator<'a> {
    columns: Vec<Vec<(usize, &'a Integer)>>,
    denominator: &'a Integer,
}

impl<'a> Operator<'a> {
    fn new(columns: &'a [Column], denominator: &'a Integer) -> Self {
        let columns = columns
            .iter()
            .map(|col| {
                col.numerators
                    .iter()
                    .enumerate()
                    .filter(|(_, value)| !value.is_zero())
                    .collect()
            })
            .collect();
        Self {
            columns,
            denominator,
        }
    }

    fn image(
        &self,
        variables: &[Column],
        field: &WideField,
        run: &Run,
    ) -> Result<Option<Vec<u64>>, PolynomialError> {
        let n = self.columns.len();
        let Some(inverse) = field.inverse(field.residue(self.denominator)) else {
            return Ok(None);
        };
        let columns: Vec<Vec<(usize, u64)>> = self
            .columns
            .iter()
            .map(|col| {
                col.iter()
                    .map(|&(i, c)| (i, field.multiply(field.residue(c), inverse)))
                    .collect()
            })
            .collect();
        let mut matrix = vec![vec![0; n + 1 + variables.len()]; n];
        let mut power = vec![0; n];
        power[0] = 1;
        let mut next = vec![0; n];
        for k in 0..=n {
            run.check()?;
            for (row, &value) in matrix.iter_mut().zip(&power) {
                row[k] = value;
            }
            if k == n {
                break;
            }
            next.fill(0);
            for (&factor, column) in power.iter().zip(&columns) {
                if factor != 0 {
                    for &(i, value) in column {
                        next[i] = field.multiply_add(factor, value, next[i]);
                    }
                }
            }
            std::mem::swap(&mut power, &mut next);
        }
        for (j, variable) in variables.iter().enumerate() {
            let Some(scale) = field.inverse(field.residue(&variable.denominator)) else {
                return Ok(None);
            };
            for (row, value) in matrix.iter_mut().zip(&variable.numerators) {
                row[n + 1 + j] = field.multiply(field.residue(value), scale);
            }
        }
        solve_image(matrix, n, field, run)
    }
}
