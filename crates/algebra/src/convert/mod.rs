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

use std::collections::HashMap;

use cedar_kernel::{Ctx, Error, Expr, Integer, Rational};

pub(crate) use expression::{product, sum, to_expression};
pub(crate) use fraction::{Fraction, to_fraction};
pub(crate) use polynomial::to_polynomial;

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
}

/// A generator key: a base and whether the generator is a negative root
/// (`b**(-1/L)`) rather than a positive one (`b**(1/L)`).
type Key = (Expr, bool);

/// The generators of one or more expressions, in canonical order.
pub(crate) struct Generators {
    /// The generator expressions; index `i` is variable `x_i`.
    pub expressions: Vec<Expr>,
    /// Each key's variable index and root order `L`.
    keys: HashMap<Key, (usize, u32)>,
    pub mode: Mode,
}

impl Generators {
    /// Finds the generators of `expressions` (guards already stripped).
    pub fn of(ctx: &Ctx<'_>, expressions: &[Expr], mode: Mode) -> Result<Generators, Error> {
        let roots = collect::collect(ctx, expressions, mode)?;
        let mut entries = Vec::with_capacity(roots.len());
        for ((base, negative), order) in roots {
            entries.push((
                (base, negative),
                order,
                generator(ctx, base, negative, order)?,
            ));
        }
        entries.sort_by(|left, right| ctx.compare(left.2, right.2));
        let mut keys = HashMap::with_capacity(entries.len());
        let mut expressions = Vec::with_capacity(entries.len());
        for (index, (key, order, expression)) in entries.into_iter().enumerate() {
            keys.insert(key, (index, order));
            expressions.push(expression);
        }
        Ok(Generators {
            expressions,
            keys,
            mode,
        })
    }

    pub fn count(&self) -> usize {
        self.expressions.len()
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
            crate::error::from_polynomial(cedar_polynomials::PolynomialError::ExponentOverflow)
        })?;
        Ok((index, exponent))
    }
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
    use cedar_kernel::NodeView;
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
