//! Evaluate long univariate coordinates of a triangular solution modulo a
//! short exact annihilator of the projection value. This avoids expanding
//! high powers of a radical separately for every coordinate.

use verin_checking::checkers::roots::quotient::bounded_annihilator;
use verin_kernel::{Ctx, Error, ErrorKind, Expr, Rational};

use crate::build;
use crate::polynomial::Polynomial;

const MAX_RELATION_DEGREE: usize = 4;
const MAX_COORDINATE_DEGREE: usize = 256;

/// Avoid setting up a quotient for a low-degree substitution or a row
/// too large for the bounded Horner pass.
pub(super) fn worth_reducing(row: &Polynomial, axis: usize) -> bool {
    (6..=MAX_COORDINATE_DEGREE).contains(&degree(row, axis))
}

fn degree(row: &Polynomial, axis: usize) -> usize {
    row.terms.iter().map(|(e, _)| e[axis]).max().unwrap_or(0) as usize
}

pub(super) struct Relation {
    // r^degree = sum(rewrite[k] * r^k). The polynomial need not be minimal.
    rewrite: Vec<Rational>,
}

impl Relation {
    pub(super) fn of(ctx: &Ctx<'_>, root: Expr) -> Result<Option<Self>, Error> {
        if let Some(value) = build::rational_value(ctx, root)? {
            return Ok(Some(Self {
                rewrite: vec![value],
            }));
        }
        let polynomial = match bounded_annihilator(ctx, root, MAX_RELATION_DEGREE) {
            Ok(polynomial) => polynomial,
            Err(error) if matches!(error.kind, ErrorKind::Interrupted { .. }) => return Err(error),
            Err(_) => return Ok(None),
        };
        let Some((lead, tail)) = polynomial.coefficients().split_last() else {
            return Ok(None);
        };
        if tail.is_empty() {
            return Ok(None);
        }
        let lead = Rational::from_integer(lead.negate());
        let rewrite = tail
            .iter()
            .map(|c| Rational::from_integer(c.clone()).divide(&lead, ctx.run()))
            .collect::<Result<_, _>>()?;
        Ok(Some(Self { rewrite }))
    }

    pub(super) fn coordinate(
        &self,
        ctx: &Ctx<'_>,
        root: Expr,
        row: &Polynomial,
        pivot: usize,
        last: usize,
        lead: Expr,
    ) -> Result<Option<Expr>, Error> {
        let degree = degree(row, last);
        if degree < self.rewrite.len() || degree > MAX_COORDINATE_DEGREE {
            return Ok(None);
        }
        let mut coefficients = vec![Rational::ZERO; degree + 1];
        for (exponents, coefficient) in &row.terms {
            if exponents[pivot] != 0 {
                continue;
            }
            let Some(coefficient) = build::rational_value(ctx, *coefficient)? else {
                return Ok(None);
            };
            coefficients[exponents[last] as usize] = coefficient;
        }
        let Some(lead) = build::rational_value(ctx, lead)? else {
            return Ok(None);
        };
        let lead = lead.negate();
        let run = ctx.run();
        let mut result = vec![Rational::ZERO; self.rewrite.len()];
        for coefficient in coefficients.into_iter().rev() {
            run.check()?;
            result.rotate_right(1);
            let top = std::mem::replace(&mut result[0], coefficient);
            if !top.is_zero() {
                for (value, rule) in result.iter_mut().zip(&self.rewrite) {
                    if !rule.is_zero() {
                        *value = value.add(&top.multiply(rule, run)?, run)?;
                    }
                }
            }
        }
        let mut terms = Vec::with_capacity(result.len());
        for (power, coefficient) in result.into_iter().enumerate() {
            if coefficient.is_zero() {
                continue;
            }
            let coefficient = ctx.rational(coefficient.divide(&lead, run)?)?;
            if power == 0 {
                terms.push(coefficient);
            } else {
                let power = if power == 1 {
                    root
                } else {
                    ctx.power(root, build::integer(ctx, power as i64)?)?
                };
                terms.push(ctx.multiply(coefficient, power)?);
            }
        }
        let value = build::add(ctx, &terms)?;
        Ok(Some(build::simplify_value(ctx, value)?))
    }
}
