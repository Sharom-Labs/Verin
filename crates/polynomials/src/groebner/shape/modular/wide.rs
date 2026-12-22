//! Lift the smaller, derivative-weighted coefficients with wider primes
//! and batch CRT, then use the same exact Krylov residual certificate.

use verin_arithmetic::Integer;
use verin_execution::{Run, map_in_order};

use super::{
    Column, certify, cleared, crt, derivative, image, lcm, matches_image, reconstruct, verifies,
};
use crate::PolynomialError;
use crate::groebner::{lifting::word::WideField, reduction::Element};

const TRIAL_LIMIT: usize = 256;

pub(in crate::groebner::shape) fn solve(
    columns: &[Column],
    operator_denominator: &Integer,
    staircase: &[Vec<u32>],
    source: &[Element<Integer>],
    run: &Run,
) -> Result<Option<Vec<Column>>, PolynomialError> {
    let n = staircase.len();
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
        let make = |field: &WideField| Ok((*field, image(columns, n, field, run)?));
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
