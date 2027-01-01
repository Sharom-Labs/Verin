//! Polynomials over the rationals in the distances from the point, small
//! and sparse: what the certificates here are made of, so that checking one
//! needs nothing but this file.

use std::collections::BTreeMap;

use verin_execution::Interrupt;
use verin_kernel::{BuiltinFunction as F, Ctx, Error, Expr, Integer, NodeView, Rational};

/// Terms of one polynomial; larger inputs are refused before they are built.
const LARGEST_LENGTH: usize = 2_000;
const LARGEST_EXPONENT: u64 = 64;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Polynomial {
    pub(crate) count: usize,
    /// By exponents; no zero coefficients.
    pub(crate) terms: BTreeMap<Vec<u32>, Rational>,
}

/// Why a polynomial could not be built.
pub(crate) enum Refusal {
    Error(Error),
    Unsupported(&'static str),
}

impl From<Error> for Refusal {
    fn from(error: Error) -> Refusal {
        Refusal::Error(error)
    }
}

impl From<Interrupt> for Refusal {
    fn from(interrupt: Interrupt) -> Refusal {
        Refusal::Error(interrupt.into())
    }
}

impl Polynomial {
    pub(crate) fn zero(count: usize) -> Polynomial {
        Polynomial {
            count,
            terms: BTreeMap::new(),
        }
    }

    pub(crate) fn constant(count: usize, value: Rational) -> Polynomial {
        Polynomial::term(vec![0; count], value)
    }

    pub(crate) fn term(exponents: Vec<u32>, value: Rational) -> Polynomial {
        let mut polynomial = Polynomial::zero(exponents.len());
        if !value.is_zero() {
            polynomial.terms.insert(exponents, value);
        }
        polynomial
    }

    pub(crate) fn variable(count: usize, index: usize) -> Polynomial {
        let mut exponents = vec![0; count];
        exponents[index] = 1;
        Polynomial::term(exponents, Rational::ONE)
    }

    pub fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    /// The value where all variables are 0.
    pub(crate) fn at_zero(&self) -> Rational {
        self.terms
            .get(&vec![0; self.count])
            .cloned()
            .unwrap_or(Rational::ZERO)
    }

    pub(crate) fn add(&self, other: &Polynomial, ctx: &Ctx<'_>) -> Result<Polynomial, Refusal> {
        let mut terms = self.terms.clone();
        for (exponents, value) in &other.terms {
            let sum = match terms.get(exponents) {
                Some(known) => known.add(value, ctx.run())?,
                None => value.clone(),
            };
            if sum.is_zero() {
                terms.remove(exponents);
            } else {
                terms.insert(exponents.clone(), sum);
            }
        }
        Ok(Polynomial {
            count: self.count,
            terms,
        })
    }

    pub(crate) fn scale(&self, factor: &Rational, ctx: &Ctx<'_>) -> Result<Polynomial, Refusal> {
        let mut terms = BTreeMap::new();
        if !factor.is_zero() {
            for (exponents, value) in &self.terms {
                terms.insert(exponents.clone(), value.multiply(factor, ctx.run())?);
            }
        }
        Ok(Polynomial {
            count: self.count,
            terms,
        })
    }

    pub(crate) fn multiply(
        &self,
        other: &Polynomial,
        ctx: &Ctx<'_>,
    ) -> Result<Polynomial, Refusal> {
        if self.terms.len().saturating_mul(other.terms.len()) > 16 * LARGEST_LENGTH {
            return Err(Refusal::Unsupported("the polynomials are too large"));
        }
        let mut terms: BTreeMap<Vec<u32>, Rational> = BTreeMap::new();
        for (a, x) in &self.terms {
            ctx.check()?;
            for (b, y) in &other.terms {
                let exponents: Vec<u32> =
                    a.iter().zip(b).map(|(p, q)| p.saturating_add(*q)).collect();
                let product = x.multiply(y, ctx.run())?;
                let sum = match terms.get(&exponents) {
                    Some(known) => known.add(&product, ctx.run())?,
                    None => product,
                };
                terms.insert(exponents, sum);
            }
        }
        terms.retain(|_, value| !value.is_zero());
        if terms.len() > LARGEST_LENGTH {
            return Err(Refusal::Unsupported("the polynomials are too large"));
        }
        Ok(Polynomial {
            count: self.count,
            terms,
        })
    }

    pub(crate) fn power(&self, exponent: u32, ctx: &Ctx<'_>) -> Result<Polynomial, Refusal> {
        if let Some((exponents, value)) = self.terms.first_key_value()
            && self.terms.len() == 1
        {
            let exponents = exponents
                .iter()
                .map(|e| e.saturating_mul(exponent))
                .collect();
            let value = value
                .power(i64::from(exponent), ctx.run())
                .map_err(verin_kernel::Error::from)?;
            return Ok(Polynomial::term(exponents, value));
        }
        let mut result = Polynomial::constant(self.count, Rational::ONE);
        for _ in 0..exponent {
            result = result.multiply(self, ctx)?;
        }
        Ok(result)
    }

    /// The polynomial with `values[i]` for variable `i`.
    pub(crate) fn substitute(
        &self,
        values: &[Polynomial],
        ctx: &Ctx<'_>,
    ) -> Result<Polynomial, Refusal> {
        let count = values.first().map_or(0, |value| value.count);
        let mut total = Polynomial::zero(count);
        for (exponents, coefficient) in &self.terms {
            let mut product = Polynomial::constant(count, coefficient.clone());
            for (value, exponent) in values.iter().zip(exponents) {
                if *exponent == 0 {
                    continue;
                }
                product = product.multiply(&value.power(*exponent, ctx)?, ctx)?;
            }
            total = total.add(&product, ctx)?;
        }
        Ok(total)
    }
}

/// A quotient of polynomials, defined where the denominator is not 0; the
/// expression it was read from is defined nowhere else.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Fraction {
    pub numerator: Polynomial,
    pub denominator: Polynomial,
}

/// Reads `e` as a fraction in `variables`, each replaced by its value at the
/// point plus a new variable.
pub(crate) fn read(
    ctx: &Ctx<'_>,
    e: Expr,
    variables: &[(Expr, Rational)],
    depth: u32,
) -> Result<Fraction, Refusal> {
    ctx.check()?;
    if depth > 200 {
        return Err(Refusal::Unsupported("the expression is nested too deeply"));
    }
    let count = variables.len();
    let one = || Polynomial::constant(count, Rational::ONE);
    let whole = |numerator: Polynomial| Fraction {
        numerator,
        denominator: one(),
    };
    if let Some(index) = variables.iter().position(|(variable, _)| *variable == e) {
        let shift = Polynomial::constant(count, variables[index].1.clone());
        return Ok(whole(Polynomial::variable(count, index).add(&shift, ctx)?));
    }
    let (function, arguments) = match ctx.view(e)? {
        NodeView::Integer(n) => {
            let value = Rational::from_integer(n.clone());
            return Ok(whole(Polynomial::constant(count, value)));
        }
        NodeView::Rational(q) => return Ok(whole(Polynomial::constant(count, q.clone()))),
        // The conditions of a guard are denominators canceled before. A
        // limit over the larger domain is one over the smaller, but a path
        // must stay in the domain: the caller reads those itself.
        NodeView::Guarded { value, .. } => return read(ctx, value, variables, depth + 1),
        NodeView::Call {
            function,
            arguments,
        } => (function, arguments),
        _ => {
            return Err(Refusal::Unsupported(
                "only quotients of polynomials with rational coefficients are read",
            ));
        }
    };
    if function == F::Add.id() {
        let mut total = whole(Polynomial::zero(count));
        for &term in arguments {
            let term = read(ctx, term, variables, depth + 1)?;
            total = if total.denominator == term.denominator {
                Fraction {
                    numerator: total.numerator.add(&term.numerator, ctx)?,
                    denominator: total.denominator,
                }
            } else {
                Fraction {
                    numerator: total
                        .numerator
                        .multiply(&term.denominator, ctx)?
                        .add(&term.numerator.multiply(&total.denominator, ctx)?, ctx)?,
                    denominator: total.denominator.multiply(&term.denominator, ctx)?,
                }
            };
        }
        return Ok(total);
    }
    if function == F::Multiply.id() {
        let mut total = whole(one());
        for &factor in arguments {
            let factor = read(ctx, factor, variables, depth + 1)?;
            total = Fraction {
                numerator: total.numerator.multiply(&factor.numerator, ctx)?,
                denominator: total.denominator.multiply(&factor.denominator, ctx)?,
            };
        }
        return Ok(total);
    }
    if function == F::Power.id()
        && let NodeView::Integer(n) = ctx.view(arguments[1])?
    {
        let Some(n) = n.to_i64().filter(|n| n.unsigned_abs() <= LARGEST_EXPONENT) else {
            return Err(Refusal::Unsupported("an exponent is too large"));
        };
        let base = read(ctx, arguments[0], variables, depth + 1)?;
        let size = n.unsigned_abs() as u32;
        let numerator = base.numerator.power(size, ctx)?;
        let denominator = base.denominator.power(size, ctx)?;
        if n >= 0 {
            return Ok(Fraction {
                numerator,
                denominator,
            });
        }
        if numerator.is_zero() {
            return Err(Refusal::Unsupported("the expression divides by zero"));
        }
        // 1/(p/q) = q²/(p·q), still undefined where q = 0.
        return Ok(Fraction {
            numerator: denominator.multiply(&denominator, ctx)?,
            denominator: numerator.multiply(&denominator, ctx)?,
        });
    }
    Err(Refusal::Unsupported(
        "only quotients of polynomials with rational coefficients are read",
    ))
}

pub(crate) fn whole(n: i64) -> Rational {
    Rational::from_integer(Integer::from_i64(n))
}
