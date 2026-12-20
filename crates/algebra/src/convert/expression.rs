//! Back from polynomials to canonical expressions.
//!
//! Construction sorts a sum's terms and a product's factors into canonical
//! order; given them in that order, its sort makes one comparison per
//! neighbor. When every generator is a symbol, the builder gives them in
//! that order, as the kernel's structural order puts them: numbers first,
//! then symbols (generators are sorted already), then calls by function
//! name, then arguments; so a product's factors are its plain symbols by
//! index, then its powers `x_i**k` by index and exponent, and products
//! compare by coefficient, then factor by factor. A wrong prediction costs
//! only time: construction still sorts.

use std::cmp::Ordering;

use verin_kernel::{
    BuiltinFunction, CanonicalPolynomialCalls, Ctx, Error, Expr, FactBits, Integer, NodeKind,
    NodeView, Rational,
};
use verin_polynomials::{
    Monomial, MultivariateIntegerPolynomial as IntegerPolynomial,
    MultivariateRationalPolynomial as Polynomial,
};

use super::Generators;

/// The expanded sum of `polynomial`'s terms over `generators`.
pub(crate) fn to_expression(
    ctx: &Ctx<'_>,
    generators: &Generators,
    polynomial: &Polynomial,
) -> Result<Expr, Error> {
    Builder::new(ctx, generators)?.rational(polynomial)
}

/// Builds expressions over one set of generators, remembering the powers
/// it has built.
pub(crate) struct Builder<'a, 'w> {
    ctx: &'a Ctx<'w>,
    generators: &'a Generators,
    /// Whether every generator is a symbol (the order is predicted).
    symbols: bool,
    /// `powers[i][k]`: `x_i**k`, once built.
    powers: Vec<Vec<Option<Expr>>>,
}

/// A built term and its place class: numbers, lone factors before every
/// product, products, lone factors after them.
struct Term<'p, 'w> {
    class: u8,
    coefficient: Option<Expr>,
    integer_coefficient: Option<&'w Integer>,
    factors_key: Option<u128>,
    monomial: &'p Monomial,
    expression: Expr,
}

impl<'a, 'w> Builder<'a, 'w> {
    pub fn new(ctx: &'a Ctx<'w>, generators: &'a Generators) -> Result<Builder<'a, 'w>, Error> {
        let mut symbols = true;
        for &generator in &generators.expressions {
            symbols &= ctx.node_kind(generator)? == NodeKind::Symbol;
        }
        Ok(Builder {
            ctx,
            generators,
            symbols,
            powers: vec![Vec::new(); generators.count()],
        })
    }

    pub fn ctx(&self) -> &'a Ctx<'w> {
        self.ctx
    }

    /// A polynomial over the rationals.
    pub fn rational(&mut self, polynomial: &Polynomial) -> Result<Expr, Error> {
        let mut terms = Vec::with_capacity(polynomial.terms().len());
        for (monomial, coefficient) in polynomial.terms() {
            let coefficient = if *coefficient == Rational::ONE {
                None
            } else {
                Some(self.ctx.rational(coefficient.clone())?)
            };
            terms.push(self.term(monomial, coefficient, None)?);
        }
        self.sum(terms, None)
    }

    /// `scale * polynomial` for a polynomial over the integers.
    pub fn integer(
        &mut self,
        scale: &Rational,
        polynomial: &IntegerPolynomial,
    ) -> Result<Expr, Error> {
        let run = self.ctx.run();
        let canonical = if self.symbols && polynomial.terms().len() >= 16 && *scale == Rational::ONE
        {
            let mut finite = true;
            for &symbol in &self.generators.expressions {
                let facts = self.ctx.facts(symbol)?;
                finite &= facts.is_finite_scalar() && !facts.bits.contains(FactBits::ZERO);
            }
            finite
                .then(|| self.ctx.canonical_polynomial_calls())
                .flatten()
        } else {
            None
        };
        let mut terms = Vec::with_capacity(polynomial.terms().len());
        for (monomial, coefficient) in polynomial.terms() {
            let coefficient = if *scale == Rational::ONE {
                if *coefficient == Integer::ONE {
                    None
                } else {
                    Some(self.ctx.integer(coefficient.clone())?)
                }
            } else {
                let value = scale.multiply(&Rational::from_integer(coefficient.clone()), run)?;
                if value == Rational::ONE {
                    None
                } else {
                    Some(self.ctx.rational(value)?)
                }
            };
            terms.push(self.term(monomial, coefficient, canonical.as_ref())?);
        }
        self.sum(terms, canonical.as_ref())
    }

    /// `coefficient * monomial`, its factors in predicted order.
    fn term<'p>(
        &mut self,
        monomial: &'p Monomial,
        coefficient: Option<Expr>,
        canonical: Option<&CanonicalPolynomialCalls<'_, 'w>>,
    ) -> Result<Term<'p, 'w>, Error> {
        self.ctx.check()?;
        let exponents = monomial.exponents();
        let mut local = [Expr::from_bits(0); 8];
        let mut heap = Vec::new();
        let factors = if exponents.len() < local.len() {
            &mut local[..]
        } else {
            heap.resize(exponents.len() + 1, Expr::from_bits(0));
            &mut heap[..]
        };
        let mut len = 0;
        let mut push = |factor| {
            factors[len] = factor;
            len += 1;
        };
        if let Some(coefficient) = coefficient {
            push(coefficient);
        }
        if self.symbols {
            // Plain symbols, then powers.
            for (index, &exponent) in exponents.iter().enumerate() {
                if exponent == 1 {
                    push(self.generators.expressions[index]);
                }
            }
            for (index, &exponent) in exponents.iter().enumerate() {
                if exponent > 1 {
                    push(self.power(index, exponent)?);
                }
            }
        } else {
            for (index, &exponent) in exponents.iter().enumerate() {
                if exponent > 0 {
                    push(self.power(index, exponent)?);
                }
            }
        }
        let class = match (coefficient, len) {
            (Some(_), 1) | (None, 0) => 0,
            (None, 1) => 1,
            _ => 2,
        };
        Ok(Term {
            class,
            coefficient,
            integer_coefficient: match coefficient.map(|c| self.ctx.view(c)).transpose()? {
                Some(NodeView::Integer(c)) => Some(c),
                _ => None,
            },
            factors_key: if self.symbols {
                pack_factor_order(monomial)
            } else {
                None
            },
            monomial,
            expression: match canonical {
                Some(calls) if len > 1 => calls.call(BuiltinFunction::Multiply, &factors[..len])?,
                _ => product(self.ctx, &factors[..len])?,
            },
        })
    }

    /// `x_index ** exponent`, built once.
    fn power(&mut self, index: usize, exponent: u32) -> Result<Expr, Error> {
        let generator = self.generators.expressions[index];
        if exponent == 1 {
            return Ok(generator);
        }
        let slot = exponent as usize;
        let powers = &mut self.powers[index];
        if let Some(Some(known)) = powers.get(slot) {
            return Ok(*known);
        }
        let power = self.ctx.power(
            generator,
            self.ctx.integer(Integer::from_i64(i64::from(exponent)))?,
        )?;
        if powers.len() <= slot {
            powers.resize(slot + 1, None);
        }
        powers[slot] = Some(power);
        Ok(power)
    }

    /// The sum of `terms`, in predicted order.
    fn sum(
        &mut self,
        mut terms: Vec<Term<'_, '_>>,
        canonical: Option<&CanonicalPolynomialCalls<'_, '_>>,
    ) -> Result<Expr, Error> {
        let ctx = self.ctx;
        if self.symbols && terms.len() > 1 {
            // A lone factor's place among products: before or after all of
            // them (a product compares to another kind by kind and name
            // only).
            if let Some(product) = terms.iter().find(|term| term.class == 2) {
                let product = product.expression;
                for term in &mut terms {
                    if term.class == 1 && ctx.compare(term.expression, product) == Ordering::Greater
                    {
                        term.class = 3;
                    }
                }
            }
            terms.sort_unstable_by(|left, right| {
                left.class.cmp(&right.class).then_with(|| match left.class {
                    0 => ctx.compare(left.expression, right.expression),
                    _ => compare_products(ctx, left, right),
                })
            });
        }
        let mut expressions = Vec::with_capacity(terms.len());
        for term in &terms {
            expressions.push(term.expression);
        }
        match canonical {
            Some(calls) => calls.call(BuiltinFunction::Add, &expressions),
            None => sum(ctx, &expressions),
        }
    }
}

/// Two terms with factors in the kernel's order: a product's arguments
/// lexicographically (a number before any factor, numbers by the kernel),
/// a lone factor as itself.
fn compare_products(ctx: &Ctx<'_>, left: &Term<'_, '_>, right: &Term<'_, '_>) -> Ordering {
    match (left.coefficient, right.coefficient) {
        (Some(a), Some(b)) => {
            let order = match (left.integer_coefficient, right.integer_coefficient) {
                (Some(a), Some(b)) => a.cmp(b),
                _ => ctx.compare(a, b),
            };
            if order != Ordering::Equal {
                return order;
            }
        }
        (Some(_), None) => return Ordering::Less,
        (None, Some(_)) => return Ordering::Greater,
        (None, None) => {}
    }
    match (left.factors_key, right.factors_key) {
        (Some(a), Some(b)) => a.cmp(&b),
        _ => factor_keys(left.monomial).cmp(factor_keys(right.monomial)),
    }
}

/// A fixed-width, zero-padded key for lexicographic order on short
/// factor lists. Every token is positive, so a proper prefix sorts first.
fn pack_factor_order(monomial: &Monomial) -> Option<u128> {
    if monomial.exponents().len() > 7 {
        return None;
    }
    let mut key = 0;
    let mut shift = 112;
    for (kind, index, power) in factor_keys(monomial) {
        if power >= 1 << 12 {
            return None;
        }
        let token = (u128::from(kind) << 15) | ((index as u128) << 12) | u128::from(power);
        key |= token << shift;
        shift -= 16;
    }
    Some(key)
}

/// A monomial's factors in canonical order, over symbol generators: each
/// plain symbol `(0, index, 1)`, then each power `(1, index, exponent)`.
fn factor_keys(monomial: &Monomial) -> impl Iterator<Item = (u8, usize, u32)> + '_ {
    let exponents = monomial.exponents().iter().enumerate();
    let plain = exponents
        .clone()
        .filter(|&(_, &exponent)| exponent == 1)
        .map(|(index, _)| (0, index, 1));
    let powers = exponents
        .filter(|&(_, &exponent)| exponent > 1)
        .map(|(index, &exponent)| (1, index, exponent));
    plain.chain(powers)
}

pub(crate) fn product(ctx: &Ctx<'_>, factors: &[Expr]) -> Result<Expr, Error> {
    match factors {
        [] => ctx.integer(Integer::ONE),
        [single] => Ok(*single),
        _ => ctx.construct_builtin(BuiltinFunction::Multiply, factors),
    }
}

pub(crate) fn sum(ctx: &Ctx<'_>, terms: &[Expr]) -> Result<Expr, Error> {
    match terms {
        [] => ctx.integer(Integer::ZERO),
        [single] => Ok(*single),
        _ => ctx.construct_builtin(BuiltinFunction::Add, terms),
    }
}
