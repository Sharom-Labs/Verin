//! Second pass, polynomial reading: an expression as one sparse polynomial.

use std::collections::HashMap;

use cedar_kernel::{BuiltinFunction, Ctx, Error, Expr, NodeView, Rational};
use cedar_polynomials::{Monomial, MonomialOrder, MultivariateRationalPolynomial as Polynomial};

use super::{Exponent, Generators, Mode, exponent};
use crate::error::{from_polynomial, internal};

/// `e` (guards stripped) as a polynomial in `generators`, which must have
/// been collected from `e` in [`Mode::Polynomial`] or [`Mode::Strict`].
pub(crate) fn to_polynomial(
    ctx: &Ctx<'_>,
    generators: &Generators,
    e: Expr,
) -> Result<Polynomial, Error> {
    if generators.mode == Mode::Fraction {
        return Err(internal("a fraction reading was used as a polynomial"));
    }
    Reader {
        ctx,
        generators,
        memo: HashMap::new(),
    }
    .read(e)
}

struct Reader<'a, 'w> {
    ctx: &'a Ctx<'w>,
    generators: &'a Generators,
    memo: HashMap<Expr, Polynomial>,
}

impl Reader<'_, '_> {
    fn read(&mut self, e: Expr) -> Result<Polynomial, Error> {
        if let Some(known) = self.memo.get(&e) {
            return Ok(known.clone());
        }
        self.ctx.check()?;
        let count = self.generators.count();
        let run = self.ctx.run();
        let result = match self.ctx.view(e)? {
            NodeView::Integer(value) => constant(count, Rational::from_integer(value.clone())),
            NodeView::Rational(value) => constant(count, value.clone()),
            NodeView::Call {
                function,
                arguments,
            } if function == BuiltinFunction::Add.id() => {
                let mut sum = Polynomial::zero(count, MonomialOrder::Lexicographic);
                for &argument in arguments {
                    let term = self.read(argument)?;
                    sum = sum.add(&term, run).map_err(from_polynomial)?;
                }
                sum
            }
            NodeView::Call {
                function,
                arguments,
            } if function == BuiltinFunction::Multiply.id() => {
                let mut product = constant(count, Rational::ONE);
                for &argument in arguments {
                    let factor = self.read(argument)?;
                    product = product.multiply(&factor, run).map_err(from_polynomial)?;
                }
                product
            }
            NodeView::Call {
                function,
                arguments: &[base, power],
            } if function == BuiltinFunction::Power.id() => self.read_power(e, base, power)?,
            _ => self.variable(e, false, 1, 1)?,
        };
        self.memo.insert(e, result.clone());
        Ok(result)
    }

    fn read_power(&mut self, whole: Expr, base: Expr, power: Expr) -> Result<Polynomial, Error> {
        match exponent(self.ctx, power)? {
            Exponent::Natural(n) => {
                let base = self.read(base)?;
                power_of(self.ctx, &base, n)
            }
            Exponent::NegativeInteger(n) => self.variable(base, true, n, 1),
            Exponent::Root {
                numerator,
                denominator,
                negative,
            } => self.variable(base, negative, numerator, denominator),
            Exponent::Other => self.variable(whole, false, 1, 1),
        }
    }

    fn variable(
        &self,
        base: Expr,
        negative: bool,
        numerator: u64,
        denominator: u64,
    ) -> Result<Polynomial, Error> {
        let (index, power) = self
            .generators
            .lookup(base, negative, numerator, denominator)?;
        monomial(self.ctx, self.generators.count(), index, power)
    }
}

pub(crate) fn constant(count: usize, value: Rational) -> Polynomial {
    Polynomial::constant(count, MonomialOrder::Lexicographic, value)
}

/// `x_index ** power`.
pub(crate) fn monomial(
    ctx: &Ctx<'_>,
    count: usize,
    index: usize,
    power: u32,
) -> Result<Polynomial, Error> {
    let mut exponents = vec![0; count];
    exponents[index] = power;
    let terms = vec![(Monomial::new(exponents), Rational::ONE)];
    Polynomial::new(count, MonomialOrder::Lexicographic, terms, ctx.run()).map_err(from_polynomial)
}

/// `base ** n` by repeated squaring.
pub(crate) fn power_of(ctx: &Ctx<'_>, base: &Polynomial, n: u64) -> Result<Polynomial, Error> {
    let run = ctx.run();
    let mut result = constant(base.variable_count(), Rational::ONE);
    let mut square = base.clone();
    let mut remaining = n;
    while remaining > 0 {
        if remaining & 1 == 1 {
            result = result.multiply(&square, run).map_err(from_polynomial)?;
        }
        remaining >>= 1;
        if remaining > 0 {
            square = square.multiply(&square, run).map_err(from_polynomial)?;
        }
    }
    Ok(result)
}
