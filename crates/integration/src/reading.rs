//! Reading an integrand as a rational function of the variable `x` over
//! `ℚ(p₁, …, pₖ)`: the parameters are the parts free of `x` that are not
//! numbers, sums, products, or integer powers (symbols, `sin(a)`,
//! `√a`), each an independent indeterminate. An identity in independent
//! indeterminates holds for every value of them, so the reading is valid
//! whatever the parameters are.

use std::collections::HashMap;

use cedar_kernel::{BuiltinFunction, Ctx, Error, ErrorKind, Expr, NodeView};

use crate::dependence::Dependence;
use crate::field::{Field, ParameterField, ParameterFraction};
use crate::polynomial::{self, Polynomial};

/// The parameters of an integrand that is a rational function of `x`, in
/// canonical order; `None` when some part depending on `x` is not one
/// (`sin(x)`, `√x`, `x^n`).
pub(crate) fn parameters(
    ctx: &Ctx<'_>,
    dependence: &mut Dependence,
    e: Expr,
) -> Result<Option<Vec<Expr>>, Error> {
    let mut found = Vec::new();
    let mut seen = HashMap::new();
    if !collect(ctx, dependence, e, &mut found, &mut seen)? {
        return Ok(None);
    }
    found.sort_by(|a, b| ctx.compare(*a, *b));
    found.dedup();
    Ok(Some(found))
}

fn collect(
    ctx: &Ctx<'_>,
    dependence: &mut Dependence,
    e: Expr,
    found: &mut Vec<Expr>,
    seen: &mut HashMap<Expr, bool>,
) -> Result<bool, Error> {
    if let Some(&known) = seen.get(&e) {
        return Ok(known);
    }
    let readable = match ctx.view(e)? {
        NodeView::Integer(_) | NodeView::Rational(_) => true,
        _ if e == dependence.variable() => true,
        NodeView::Call {
            function,
            arguments,
        } if function == BuiltinFunction::Add.id()
            || function == BuiltinFunction::Multiply.id() =>
        {
            let mut all = true;
            for &argument in arguments {
                all &= collect(ctx, dependence, argument, found, seen)?;
            }
            all
        }
        NodeView::Call {
            function,
            arguments: &[base, exponent],
        } if function == BuiltinFunction::Power.id()
            && integer_exponent(ctx, exponent)?.is_some() =>
        {
            collect(ctx, dependence, base, found, seen)?
        }
        _ if !dependence.mentions(ctx, e)? => {
            found.push(e);
            true
        }
        _ => false,
    };
    seen.insert(e, readable);
    Ok(readable)
}

/// An exponent that is an integer small enough to expand.
pub(crate) fn integer_exponent(ctx: &Ctx<'_>, e: Expr) -> Result<Option<i64>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Integer(value) => value.to_i64().filter(|n| n.unsigned_abs() <= 1 << 16),
        _ => None,
    })
}

/// A rational function `numerator / denominator` in `x`.
#[derive(Clone, Debug)]
pub(crate) struct Fraction {
    pub(crate) numerator: Polynomial<ParameterFraction>,
    pub(crate) denominator: Polynomial<ParameterFraction>,
}

/// Reads `e` (rational in `x`, with these `parameters`) over `field`.
pub(crate) fn read(
    field: &ParameterField<'_, '_>,
    dependence: &Dependence,
    parameters: &[Expr],
    e: Expr,
) -> Result<Fraction, Error> {
    Reader {
        field,
        variable: dependence.variable(),
        parameters,
        memo: HashMap::new(),
    }
    .read(e)
}

struct Reader<'a, 'c, 'w> {
    field: &'a ParameterField<'c, 'w>,
    variable: Expr,
    parameters: &'a [Expr],
    memo: HashMap<Expr, Fraction>,
}

impl Reader<'_, '_, '_> {
    fn constant(&self, value: ParameterFraction) -> Fraction {
        Fraction {
            numerator: Polynomial::constant(self.field, value),
            denominator: Polynomial::constant(self.field, self.field.one()),
        }
    }

    fn read(&mut self, e: Expr) -> Result<Fraction, Error> {
        if let Some(known) = self.memo.get(&e) {
            return Ok(known.clone());
        }
        let k = self.field;
        k.check()?;
        let ctx = k.ctx;
        let result = match ctx.view(e)? {
            NodeView::Integer(value) => {
                self.constant(k.rational(&cedar_kernel::Rational::from_integer(value.clone())))
            }
            NodeView::Rational(value) => self.constant(k.rational(value)),
            _ if e == self.variable => Fraction {
                numerator: Polynomial::monomial(k, k.one(), 1),
                denominator: Polynomial::constant(k, k.one()),
            },
            NodeView::Call {
                function,
                arguments,
            } if function == BuiltinFunction::Add.id() => {
                let mut sum = self.constant(k.zero());
                for &argument in arguments {
                    let term = self.read(argument)?;
                    sum = add(k, &sum, &term)?;
                }
                sum
            }
            NodeView::Call {
                function,
                arguments,
            } if function == BuiltinFunction::Multiply.id() => {
                let mut product = self.constant(k.one());
                for &argument in arguments {
                    let factor = self.read(argument)?;
                    product = multiply(k, &product, &factor)?;
                }
                product
            }
            NodeView::Call {
                function,
                arguments: &[base, exponent],
            } if function == BuiltinFunction::Power.id()
                && integer_exponent(ctx, exponent)?.is_some() =>
            {
                let n = integer_exponent(ctx, exponent)?.unwrap_or(0);
                let base = self.read(base)?;
                power(k, &base, n)?
            }
            _ => match self.parameters.binary_search_by(|p| ctx.compare(*p, e)) {
                Ok(index) => self.constant(k.parameter(index)?),
                Err(_) => return Err(crate::internal("an integrand part was not collected")),
            },
        };
        self.memo.insert(e, result.clone());
        Ok(result)
    }
}

pub(crate) fn add(
    k: &ParameterField<'_, '_>,
    a: &Fraction,
    b: &Fraction,
) -> Result<Fraction, Error> {
    if a.denominator == b.denominator {
        return Ok(Fraction {
            numerator: polynomial::add(k, &a.numerator, &b.numerator)?,
            denominator: a.denominator.clone(),
        });
    }
    Ok(Fraction {
        numerator: polynomial::add(
            k,
            &polynomial::multiply(k, &a.numerator, &b.denominator)?,
            &polynomial::multiply(k, &b.numerator, &a.denominator)?,
        )?,
        denominator: polynomial::multiply(k, &a.denominator, &b.denominator)?,
    })
}

fn multiply(k: &ParameterField<'_, '_>, a: &Fraction, b: &Fraction) -> Result<Fraction, Error> {
    Ok(Fraction {
        numerator: polynomial::multiply(k, &a.numerator, &b.numerator)?,
        denominator: polynomial::multiply(k, &a.denominator, &b.denominator)?,
    })
}

fn power(k: &ParameterField<'_, '_>, base: &Fraction, n: i64) -> Result<Fraction, Error> {
    let (numerator, denominator) = if n >= 0 {
        (&base.numerator, &base.denominator)
    } else {
        if base.numerator.is_zero() {
            return Err(Error::new(
                ErrorKind::Undefined { condition: None },
                "division by zero: a denominator of the integrand is identically zero",
            ));
        }
        (&base.denominator, &base.numerator)
    };
    let exponent = n.unsigned_abs() as u32;
    Ok(Fraction {
        numerator: polynomial::power(k, numerator, exponent)?,
        denominator: polynomial::power(k, denominator, exponent)?,
    })
}
