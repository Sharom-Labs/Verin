//! Back from polynomials to canonical expressions.
//!
//! Construction sorts a sum's terms and a product's factors into canonical
//! order; given them in that order, its sort makes one comparison per
//! neighbor. When every generator is a symbol, the builder gives them in
//! that order, as the kernel's structural order puts them: numbers first,
//! then symbols (generators are sorted already), then calls by function
//! name, then arguments; so a product's factors are its plain symbols by
//! index, then its powers `x_i**k` by index and exponent, and products
//! compare by coefficient, then factor by factor. General construction
//! sorts again; the kernel's canonical polynomial capability can skip that
//! sort when standard scalar rules and finite symbol generators are known.

use std::cmp::Ordering;
use std::collections::HashMap;

use verin_kernel::{
    BuiltinFunction, CanonicalPolynomialCalls, ComplexProducts, Ctx, Error, Expr, FactBits,
    Integer, NodeKind, NodeView, Rational,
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

/// Powers below this exponent are remembered by position. A larger one is
/// built where it is used: the table's size must not follow an exponent,
/// which can be anything up to 2^32 in `x**4000000000`.
const REMEMBERED_POWERS: usize = 1 << 12;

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

#[derive(Clone, Copy)]
struct FactorFormat {
    power_bits: u32,
    token_bits: u32,
    weighted_count: usize,
}

struct CompactCalls<'a, 'w> {
    ordinary: &'a CanonicalPolynomialCalls<'a, 'w>,
    prepared: Option<&'a ComplexProducts<'a, 'w>>,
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
        if polynomial.terms().len() >= 1024
            && let Some(calls) = &canonical
            && let Some(sum) = self.compact_integer(polynomial, calls)?
        {
            return Ok(sum);
        }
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

    /// Sort wide integer sums without following coefficient or monomial pointers.
    fn compact_integer(
        &mut self,
        polynomial: &IntegerPolynomial,
        calls: &CanonicalPolynomialCalls<'a, 'w>,
    ) -> Result<Option<Expr>, Error> {
        // Decline before interning any terms, so a late outlier cannot make
        // the general builder repeat earlier construction work.
        if self.generators.count() > 7 {
            return Ok(None);
        }
        let mut highest_power = 1u32;
        let mut weighted_count = 0;
        let mut wide = false;
        for chunk in polynomial.terms().chunks(4096) {
            self.ctx.check()?;
            for (monomial, coefficient) in chunk {
                wide |= coefficient.to_i128().is_none();
                weighted_count += usize::from(*coefficient != Integer::ONE);
                for &power in monomial.exponents() {
                    highest_power = highest_power.max(power);
                }
            }
            if highest_power >= 1 << 12 {
                return Ok(None);
            }
        }
        let variables = self.generators.count();
        let power_bits = u32::BITS - highest_power.leading_zeros();
        let index_bits = usize::BITS - variables.saturating_sub(1).leading_zeros();
        let token_bits = power_bits + index_bits + 1;
        let format = FactorFormat {
            power_bits,
            token_bits,
            weighted_count,
        };
        let compact = token_bits * variables as u32 <= u64::BITS;
        // Preparing a factor table and computing facts in bulk pays off
        // only when many terms share it. Smaller expansions use the
        // existing constructor and allocate no table.
        let prepared = if polynomial.terms().len() >= 1 << 15 {
            self.prepare_complex_products(polynomial, highest_power, calls)?
        } else {
            None
        };
        let calls = CompactCalls {
            ordinary: calls,
            prepared: prepared.as_ref(),
        };
        let sum = if wide {
            // Rank each distinct integer once. Wide, repeated coefficients
            // then use simple numeric keys in the per-monomial sort, and
            // their expression handles are created only once.
            let mut ids = HashMap::new();
            let mut coefficient_ids = Vec::with_capacity(weighted_count);
            let mut distinct = Vec::new();
            for chunk in polynomial.terms().chunks(4096) {
                self.ctx.check()?;
                for (_, c) in chunk {
                    if *c != Integer::ONE {
                        let id = *ids.entry(c).or_insert_with(|| {
                            let id = distinct.len();
                            distinct.push((c, id));
                            id
                        });
                        coefficient_ids.push(id);
                    }
                }
            }
            drop(ids);
            distinct.sort_unstable_by_key(|&(coefficient, _)| coefficient);
            let mut ranked = vec![(0, Expr::from_bits(0)); distinct.len()];
            for (rank, (value, id)) in distinct.into_iter().enumerate() {
                self.ctx.check()?;
                ranked[id] = (rank, self.ctx.integer(value.clone())?);
            }
            let mut coefficient_ids = coefficient_ids.into_iter();
            let coefficient =
                |_: &Integer| Ok(ranked[coefficient_ids.next().expect("one id per weighted term")]);
            if compact {
                self.sorted_integer(
                    polynomial,
                    &calls,
                    format,
                    coefficient,
                    |key| key as u64,
                    |terms| rank_sort(terms, ranked.len()),
                )
            } else {
                self.sorted_integer(
                    polynomial,
                    &calls,
                    format,
                    coefficient,
                    |key| key,
                    |terms| rank_sort(terms, ranked.len()),
                )
            }
        } else {
            // A bounded direct-mapped cache avoids repeated interning while
            // keeping the inexpensive machine-width path allocation-light.
            let slots = (polynomial.terms().len() / 8).min(4096).next_power_of_two();
            let mut cache = vec![(0i128, None); slots];
            let index_shift = u64::BITS - slots.ilog2();
            let ctx = self.ctx;
            let coefficient = |c: &Integer| {
                let number = c.to_i128().expect("checked coefficient width");
                let word = number as u64 ^ (number >> 64) as u64;
                let mixed = (word ^ (word >> 32)).wrapping_mul(0x9e3779b97f4a7c15);
                let slot = &mut cache[(mixed >> index_shift) as usize];
                let expr = match *slot {
                    (previous, Some(handle)) if previous == number => handle,
                    _ => {
                        let handle = ctx.integer(c.clone())?;
                        *slot = (number, Some(handle));
                        handle
                    }
                };
                Ok((number, expr))
            };
            if compact {
                self.sorted_integer(
                    polynomial,
                    &calls,
                    format,
                    coefficient,
                    |key| key as u64,
                    |terms| weighted_sort(terms),
                )
            } else {
                self.sorted_integer(
                    polynomial,
                    &calls,
                    format,
                    coefficient,
                    |key| key,
                    |terms| weighted_sort(terms),
                )
            }
        };
        sum.map(Some)
    }

    fn prepare_complex_products(
        &mut self,
        polynomial: &IntegerPolynomial,
        highest_power: u32,
        calls: &CanonicalPolynomialCalls<'a, 'w>,
    ) -> Result<Option<ComplexProducts<'a, 'w>>, Error> {
        let mut used = vec![vec![false; highest_power as usize + 1]; self.generators.count()];
        for chunk in polynomial.terms().chunks(4096) {
            self.ctx.check()?;
            for (monomial, _) in chunk {
                for (axis, &exponent) in monomial.exponents().iter().enumerate() {
                    used[axis][exponent as usize] = true;
                }
            }
        }
        let mut factors = Vec::with_capacity(used.len());
        for (axis, used) in used.into_iter().enumerate() {
            let mut table = vec![None; used.len()];
            for (exponent, used) in used.into_iter().enumerate().skip(1) {
                if used {
                    table[exponent] = Some(self.power(axis, exponent as u32)?);
                }
            }
            factors.push(table);
        }
        calls.complex_products(&factors)
    }

    fn sorted_integer<K: Copy + Ord, C: Copy + Ord>(
        &mut self,
        polynomial: &IntegerPolynomial,
        calls: &CompactCalls<'_, 'w>,
        format: FactorFormat,
        mut coefficient_key: impl FnMut(&Integer) -> Result<(C, Expr), Error>,
        store_key: impl Fn(u128) -> K,
        order_products: impl FnOnce(&mut Vec<(C, K, Expr)>),
    ) -> Result<Expr, Error> {
        let FactorFormat {
            power_bits,
            token_bits,
            weighted_count,
        } = format;
        let width = token_bits * self.generators.count() as u32;
        let mut constant = None;
        let mut lone = Vec::new();
        let mut weighted = Vec::with_capacity(weighted_count);
        let mut unweighted = Vec::with_capacity(polynomial.terms().len() - weighted_count);
        for (monomial, coefficient) in polynomial.terms() {
            self.ctx.check()?;
            let number = if *coefficient == Integer::ONE {
                None
            } else {
                Some(coefficient_key(coefficient)?)
            };
            let coefficient = number.map(|(_, expr)| expr);
            let number = number.map(|(rank, _)| rank);
            let mut powers = [(0, 0); 7];
            let mut len = 0;
            // The same factor traversal both constructs the arguments and
            // encodes their order in the final sum. Tokens start at one;
            // padding with zeroes makes a proper prefix sort first.
            let mut shift = width;
            let mut key = 0u128;
            for (kind, index, power) in factor_keys(monomial) {
                shift -= token_bits;
                let token = (u128::from(kind) << (token_bits - 1))
                    | ((index as u128) << power_bits)
                    | u128::from(power);
                key |= token << shift;
                powers[len] = (index, power);
                len += 1;
            }
            let key = store_key(key);
            let powers = &powers[..len];
            let expression = if let Some(prepared) = calls.prepared {
                prepared.product(coefficient, powers)?
            } else if let [(index, power)] = powers
                && coefficient.is_none()
            {
                self.power(*index, *power)?
            } else if powers.is_empty() {
                match coefficient {
                    Some(coefficient) => coefficient,
                    None => self.ctx.integer(Integer::ONE)?,
                }
            } else {
                let mut factors = [Expr::from_bits(0); 8];
                let start = usize::from(coefficient.is_some());
                if let Some(coefficient) = coefficient {
                    factors[0] = coefficient;
                }
                for (slot, &(index, power)) in factors[start..].iter_mut().zip(powers) {
                    *slot = self.power(index, power)?;
                }
                calls
                    .ordinary
                    .call(BuiltinFunction::Multiply, &factors[..start + len])?
            };
            match (len, number) {
                (0, _) => constant = Some(expression),
                (1, None) => lone.push((key, expression)),
                (_, Some(number)) => weighted.push((number, key, expression)),
                (_, None) => unweighted.push((key, expression)),
            }
        }
        // All products follow numbers and plain symbols. A lone power's
        // place relative to the products depends only on the two heads.
        let product = weighted
            .first()
            .map(|t| t.2)
            .or_else(|| unweighted.first().map(|t| t.1));
        lone.sort_unstable_by_key(|t| t.0);
        order_products(&mut weighted);
        unweighted.sort_unstable_by_key(|t| t.0);
        let middle = lone.partition_point(|&(_, expr)| {
            product.is_none_or(|p| self.ctx.compare(expr, p) == Ordering::Less)
        });
        let mut expressions = Vec::with_capacity(polynomial.terms().len());
        expressions.extend(constant);
        expressions.extend(lone[..middle].iter().map(|t| t.1));
        expressions.extend(weighted.into_iter().map(|t| t.2));
        expressions.extend(unweighted.into_iter().map(|t| t.1));
        expressions.extend(lone[middle..].iter().map(|t| t.1));
        calls.ordinary.call(BuiltinFunction::Add, &expressions)
    }

    /// `coefficient * monomial`, its factors in predicted order.
    fn term<'p>(
        &mut self,
        monomial: &'p Monomial,
        coefficient: Option<Expr>,
        canonical: Option<&CanonicalPolynomialCalls<'_, 'w>>,
    ) -> Result<Term<'p, 'w>, Error> {
        let (class, expression) = self.term_expression(monomial, coefficient, canonical)?;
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
            expression,
        })
    }

    fn term_expression(
        &mut self,
        monomial: &Monomial,
        coefficient: Option<Expr>,
        canonical: Option<&CanonicalPolynomialCalls<'_, 'w>>,
    ) -> Result<(u8, Expr), Error> {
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
        let expression = match canonical {
            Some(calls) if len > 1 => calls.call(BuiltinFunction::Multiply, &factors[..len])?,
            _ => product(self.ctx, &factors[..len])?,
        };
        Ok((class, expression))
    }

    /// `x_index ** exponent`, built once when the exponent is small.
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
        if slot < REMEMBERED_POWERS {
            if powers.len() <= slot {
                powers.resize(slot + 1, None);
            }
            powers[slot] = Some(power);
        }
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

fn weighted_sort<C: Copy + Ord, K: Copy + Ord>(terms: &mut [(C, K, Expr)]) {
    terms.sort_unstable_by_key(|t| (t.0, t.1));
}

/// A small rank domain is cheaper to group by counting than to sort all
/// products together. Only products with equal coefficients need factor
/// comparisons after the scatter.
fn rank_sort<K: Copy + Ord>(terms: &mut Vec<(usize, K, Expr)>, ranks: usize) {
    if ranks >= terms.len() / 4 || terms.len() < 2048 {
        weighted_sort(terms);
        return;
    }
    let mut ends = vec![0; ranks];
    for &(rank, _, _) in terms.iter() {
        ends[rank] += 1;
    }
    let mut offset = 0;
    for end in &mut ends {
        let length = *end;
        *end = offset;
        offset += length;
    }
    let mut ordered = vec![terms[0]; terms.len()];
    for &term in terms.iter() {
        let end = &mut ends[term.0];
        ordered[*end] = term;
        *end += 1;
    }
    let mut start = 0;
    for end in ends {
        ordered[start..end].sort_unstable_by_key(|t| t.1);
        start = end;
    }
    *terms = ordered;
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
