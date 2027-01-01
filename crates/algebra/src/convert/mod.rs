//! The bridge between expressions and polynomials.
//!
//! An expression is read as a polynomial (or a ratio of polynomials) over
//! the rationals in *generators*: symbols, and every part that is not
//! polynomial, such as `sin(x)` or `x**y`, treated as an indeterminate.
//! Rational powers of one base share a generator: `x` and `x**(1/2)` are
//! read as `g**2` and `g` with `g = x**(1/2)`, so `x - 1` and
//! `x**(1/2) - 1` have a common factor. Every reading is valid because
//! `(b**(1/L))**k = b**(k/L)` holds for integer `k`.
//!
//! Generators are sorted canonically, so the first generator is the main
//! variable of the lexicographic order. Converting back builds canonical
//! expressions through construction, which may combine generators again
//! (`x**(1/2) * x**(1/2)` is `x`) and keeps any definedness it removes as a
//! guard.

mod collect;
mod expression;
mod fraction;
mod polynomial;

use verin_kernel::{Ctx, Error, Expr, IdHasher, IdMap, IdSet, Integer, Rational};

pub(crate) use expression::{Builder, product, sum, to_expression};
pub(crate) use fraction::{Fraction, to_fraction};
pub(crate) use polynomial::{
    expanded_integer_sum, to_integer_polynomials, to_polynomial, to_polynomials,
};

/// `expressions` (guards stripped) each read as `c * P` with `c > 0`
/// rational and `P` a primitive integer polynomial (see
/// [`primitive_form`](crate::ring::primitive_form)), parts they share read
/// once.
pub(crate) fn read_primitive(
    ctx: &Ctx<'_>,
    generators: &Generators,
    expressions: &[Expr],
) -> Result<Vec<(Rational, verin_polynomials::MultivariateIntegerPolynomial)>, Error> {
    let mut parts = Vec::with_capacity(expressions.len());
    if let Some(polynomials) = to_integer_polynomials(ctx, generators, expressions)? {
        for polynomial in polynomials {
            parts.push(crate::ring::integer_primitive_form(ctx, polynomial)?);
        }
        return Ok(parts);
    }
    for polynomial in to_polynomials(ctx, generators, expressions)? {
        parts.push(crate::ring::primitive_form(ctx, &polynomial)?);
    }
    Ok(parts)
}

/// `e` (guards stripped) read and built back: its expanded form.
pub(crate) fn expanded(ctx: &Ctx<'_>, generators: &Generators, e: Expr) -> Result<Expr, Error> {
    if let Some(mut polynomials) = to_integer_polynomials(ctx, generators, &[e])? {
        let polynomial = polynomials.remove(0);
        return Builder::new(ctx, generators)?.integer(&Rational::ONE, &polynomial);
    }
    to_expression(ctx, generators, &to_polynomial(ctx, generators, e)?)
}

/// How negative powers are read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Mode {
    /// A negative power `b**(-n)` is the generator `b**(-1)` to the `n`
    /// (expand: `1/(x + 1)` stays a unit).
    Polynomial,
    /// A negative power is a denominator (cancel, together, factor).
    Fraction,
    /// A negative power is not allowed (gcd): `NotPolynomial`.
    Strict,
    /// Like `Strict`, but reciprocal roots of nonzero rational numbers
    /// are allowed as coefficients with an exact power relation.
    NumericRoots,
}

/// A generator key: a base and whether the generator is a negative root
/// (`b**(-1/L)`) rather than a positive one (`b**(1/L)`).
type Key = (Expr, bool);

/// The generators of one or more expressions, in canonical order.
pub(crate) struct Generators {
    /// The generator expressions; index `i` is variable `x_i`.
    pub expressions: Vec<Expr>,
    /// Each key's variable index and root order `L`.
    keys: IdMap<Key, (usize, u32)>,
    pub mode: Mode,
    /// Whether every number outside the generators is an integer, so the
    /// expressions read over the integers.
    pub integral: bool,
}

impl Generators {
    /// Finds the generators of `expressions` (guards already stripped).
    pub fn of(ctx: &Ctx<'_>, expressions: &[Expr], mode: Mode) -> Result<Generators, Error> {
        let (roots, integral) = collect::collect(ctx, expressions, mode)?;
        let mut entries = Vec::with_capacity(roots.len());
        for ((base, negative), order) in roots {
            entries.push((
                (base, negative),
                order,
                generator(ctx, base, negative, order)?,
            ));
        }
        entries.sort_by(|left, right| ctx.compare(left.2, right.2));
        let mut keys = IdMap::with_capacity_and_hasher(entries.len(), IdHasher);
        let mut expressions = Vec::with_capacity(entries.len());
        for (index, (key, order, expression)) in entries.into_iter().enumerate() {
            keys.insert(key, (index, order));
            expressions.push(expression);
        }
        Ok(Generators {
            expressions,
            keys,
            mode,
            integral,
        })
    }

    pub fn count(&self) -> usize {
        self.expressions.len()
    }

    /// A root generator's index, base, reciprocal flag and order. Keep the
    /// relation even if construction rewrites `base**(±1/order)`.
    pub fn root_generators(&self) -> impl Iterator<Item = (usize, Expr, bool, u32)> + '_ {
        self.keys
            .iter()
            .filter_map(|(&(base, reciprocal), &(index, order))| {
                (order > 1).then_some((index, base, reciprocal, order))
            })
    }

    /// The index of the generator that is exactly `e`, if one is.
    pub fn index_of(&self, e: Expr) -> Option<usize> {
        // A generator `b` (positive, order 1) is keyed by its base.
        match self.keys.get(&(e, false)) {
            Some(&(index, 1)) => Some(index),
            _ => self
                .expressions
                .iter()
                .position(|&generator| generator == e),
        }
    }

    /// The variable and its exponent for `base**(numerator/denominator)`
    /// (a positive exponent; `negative` selects the negative-root key).
    fn lookup(
        &self,
        base: Expr,
        negative: bool,
        numerator: u64,
        denominator: u64,
    ) -> Result<(usize, u32), Error> {
        let Some(&(index, order)) = self.keys.get(&(base, negative)) else {
            return Err(crate::error::internal("a generator was not collected"));
        };
        // `order` is a multiple of `denominator` by construction.
        let exponent = numerator * (u64::from(order) / denominator);
        let exponent = u32::try_from(exponent).map_err(|_| {
            crate::error::from_polynomial(verin_polynomials::PolynomialError::ExponentOverflow)
        })?;
        Ok((index, exponent))
    }
}

impl Generators {
    /// Refuses a reading in which another generator depends on one of the
    /// `variables`, which are the generators at `indices` or do not occur
    /// as one (`sin(x)` as a coefficient while `x` is the variable): such
    /// an expression is not a polynomial in the variables. Only symbol
    /// variables are looked for.
    pub fn check_independent(
        &self,
        ctx: &Ctx<'_>,
        indices: &[usize],
        variables: &[Expr],
        operation: &str,
    ) -> Result<(), Error> {
        let mut targets = Vec::new();
        for &variable in variables {
            if matches!(ctx.view(variable)?, verin_kernel::NodeView::Symbol(_)) {
                targets.push(variable);
            }
        }
        if targets.is_empty() {
            return Ok(());
        }
        for (index, &generator) in self.expressions.iter().enumerate() {
            if indices.contains(&index) {
                continue;
            }
            if mentions(ctx, generator, &targets)? {
                return Err(Error::new(
                    verin_kernel::ErrorKind::NotPolynomial,
                    format!(
                        "{operation} needs polynomials in its variables, but a non-polynomial part of the expression depends on them (such as sin(x) when x is a variable)"
                    ),
                ));
            }
        }
        Ok(())
    }
}

/// Whether `e` contains one of the symbols `targets`.
fn mentions(ctx: &Ctx<'_>, e: Expr, targets: &[Expr]) -> Result<bool, Error> {
    use verin_kernel::NodeView;
    let mut pending = vec![e];
    let mut seen: IdSet<Expr> = Default::default();
    while let Some(next) = pending.pop() {
        if !seen.insert(next) {
            continue;
        }
        match ctx.view(next)? {
            NodeView::Symbol(_) => {
                if targets.contains(&next) {
                    return Ok(true);
                }
            }
            NodeView::Call { arguments, .. } => pending.extend_from_slice(arguments),
            NodeView::Apply { head, arguments } => {
                pending.push(head);
                pending.extend_from_slice(arguments);
            }
            NodeView::Guarded { value, conditions } => {
                pending.push(value);
                pending.extend_from_slice(conditions);
            }
            NodeView::Lambda { body, .. } | NodeView::Operator { formula: body, .. } => {
                pending.push(body)
            }
            _ => {}
        }
    }
    Ok(false)
}

/// `b**(1/L)` or `b**(-1/L)`; `b` itself for `L = 1` and positive.
fn generator(ctx: &Ctx<'_>, base: Expr, negative: bool, order: u32) -> Result<Expr, Error> {
    if order == 1 && !negative {
        return Ok(base);
    }
    let numerator = Integer::from_i64(if negative { -1 } else { 1 });
    let exponent = Rational::new(numerator, Integer::from_i64(i64::from(order)), ctx.run())?;
    ctx.power(base, ctx.rational(exponent)?)
}

/// How an exponent reads.
pub(crate) enum Exponent {
    /// A nonnegative integer that fits in `u64`.
    Natural(u64),
    /// A negative integer, as its magnitude.
    NegativeInteger(u64),
    /// A non-integer rational `numerator/denominator` (magnitudes) and its sign.
    Root {
        numerator: u64,
        denominator: u64,
        negative: bool,
    },
    /// Symbolic, or too large to read.
    Other,
}

pub(crate) fn exponent(ctx: &Ctx<'_>, e: Expr) -> Result<Exponent, Error> {
    use verin_kernel::NodeView;
    Ok(match ctx.view(e)? {
        NodeView::Integer(value) => match value.to_i64() {
            Some(n) if n >= 0 => Exponent::Natural(n as u64),
            Some(n) => Exponent::NegativeInteger(n.unsigned_abs()),
            None => Exponent::Other,
        },
        NodeView::Rational(value) => {
            match (value.numerator().to_i64(), value.denominator().to_i64()) {
                (Some(numerator), Some(denominator)) if denominator <= i64::from(u32::MAX) => {
                    Exponent::Root {
                        numerator: numerator.unsigned_abs(),
                        denominator: denominator as u64,
                        negative: numerator < 0,
                    }
                }
                _ => Exponent::Other,
            }
        }
        _ => Exponent::Other,
    })
}
