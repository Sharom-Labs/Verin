//! Reading an expression as an element of a tower of roots.
//!
//! Each radicand that occurs under a fractional power is one root
//! `f^(1/q)`, `q` the least common multiple of the denominators of its
//! exponents. Every `f^(p/q')` is then a power of it, which is an identity
//! of principal powers. Roots of different radicands stay different
//! functions, whatever relations they have: nothing is split or merged, so
//! the reading needs no condition.
//!
//! Parts free of the variable that are not arithmetic of numbers are letters:
//! symbols, `√2`, `π`, `sin(a)`. An identity between independent letters holds
//! for any values of them, so this is right for integrals. A proof that there
//! is none needs letters that are independent, which only symbols are.

use verin_algebraic_functions::{
    Algebra, AlgebraicIntegrand, Extension, Field, Fraction, MonomialCoordinates, Polynomial,
};
use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, IdMap, IdSet, NodeView, Rational};

use super::checked;
use super::constants::Constants;
use crate::dependence::Dependence;

/// Larger exponents are left alone: they would be expanded.
const LARGEST_EXPONENT: u64 = 64;

pub(super) struct Root {
    pub(super) base: Expr,
    pub(super) index: usize,
}

/// The functions and constants that occur in an expression.
pub(super) struct Survey {
    /// In an order in which each radicand has only earlier roots.
    pub(super) roots: Vec<Root>,
    /// The letters, in canonical order.
    pub(super) letters: Vec<Expr>,
}

impl Survey {
    /// The degree of the functions over the rational functions.
    pub(super) fn degree(&self) -> usize {
        self.roots
            .iter()
            .fold(1_usize, |degree, root| degree.saturating_mul(root.index))
    }

    /// Whether the letters are all symbols.
    pub(super) fn has_independent_letters(&self, ctx: &Ctx<'_>) -> Result<bool, Error> {
        for &letter in &self.letters {
            if !matches!(ctx.view(letter)?, NodeView::Symbol(_)) {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// `None` when `e` is not an algebraic function of the variable.
pub(super) fn survey(ctx: &Ctx<'_>, variable: Expr, e: Expr) -> Result<Option<Survey>, Error> {
    let mut collector = Collector {
        ctx,
        dependence: Dependence::new(variable),
        seen: IdSet::default(),
        roots: Vec::new(),
        letters: Vec::new(),
    };
    if !collector.collect(e)? {
        return Ok(None);
    }
    let mut letters = collector.letters;
    letters.sort_by(|a, b| ctx.compare(*a, *b));
    Ok(Some(Survey {
        roots: collector.roots,
        letters,
    }))
}

/// `None` when a part divides by zero or by a zero divisor.
pub(super) fn read<K: Constants>(
    ctx: &Ctx<'_>,
    k: &K,
    variable: Expr,
    survey: &Survey,
    e: Expr,
) -> Result<Option<AlgebraicIntegrand<K::Element>>, Error> {
    let mut extensions = Vec::with_capacity(survey.roots.len());
    for (position, root) in survey.roots.iter().enumerate() {
        let algebra = checked(Algebra::new(k, &extensions))?;
        let reader = Reader::new(ctx, k, variable, survey, position, &algebra);
        let Some(radicand) = reader.read(root.base)? else {
            return Ok(None);
        };
        if checked(algebra.inverse(k, &radicand))?.is_none() {
            return Ok(None);
        }
        extensions.push(Extension::root(k, root.index, radicand));
    }
    let algebra = checked(Algebra::new(k, &extensions))?;
    let reader = Reader::new(ctx, k, variable, survey, survey.roots.len(), &algebra);
    Ok(reader.read(e)?.map(|coefficients| AlgebraicIntegrand {
        extensions,
        coefficients,
    }))
}

/// A numerator and a denominator that are small enough, for an exponent
/// that is a rational number.
fn small_exponent(ctx: &Ctx<'_>, e: Expr) -> Result<Option<(i64, usize)>, Error> {
    let (numerator, denominator) = match ctx.view(e)? {
        NodeView::Integer(value) => (value.to_i64(), Some(1)),
        NodeView::Rational(value) => (value.numerator().to_i64(), value.denominator().to_i64()),
        _ => return Ok(None),
    };
    Ok(numerator
        .filter(|n| n.unsigned_abs() <= LARGEST_EXPONENT)
        .zip(denominator.and_then(|d| usize::try_from(d).ok())))
}

struct Collector<'c, 'w> {
    ctx: &'c Ctx<'w>,
    dependence: Dependence,
    seen: IdSet<Expr>,
    roots: Vec<Root>,
    letters: Vec<Expr>,
}

impl Collector<'_, '_> {
    /// Adds the roots in `e`, innermost first; `false` when `e` has a part
    /// that is not read.
    fn collect(&mut self, e: Expr) -> Result<bool, Error> {
        self.ctx.check()?;
        // A part that is not read ends the whole reading, so a part seen
        // before was read.
        if e == self.dependence.variable() || !self.seen.insert(e) {
            return Ok(true);
        }
        match self.ctx.view(e)? {
            NodeView::Integer(_) | NodeView::Rational(_) => Ok(true),
            NodeView::Call {
                function,
                arguments,
            } if function == B::Add.id() || function == B::Multiply.id() => {
                for &argument in arguments {
                    if !self.collect(argument)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            NodeView::Call {
                function,
                arguments: &[base, exponent],
            } if function == B::Power.id() => {
                let free = !self.dependence.mentions(self.ctx, e)?;
                let Some((_, denominator)) = small_exponent(self.ctx, exponent)? else {
                    return Ok(free && self.add_letter(e));
                };
                // The root of a constant is a constant.
                if denominator != 1 && free {
                    return Ok(self.add_letter(e));
                }
                if !self.collect(base)? {
                    return Ok(false);
                }
                if denominator == 1 {
                    return Ok(true);
                }
                match self.roots.iter_mut().find(|root| root.base == base) {
                    Some(root) => root.index = least_common_multiple(root.index, denominator),
                    None => self.roots.push(Root {
                        base,
                        index: denominator,
                    }),
                }
                Ok(true)
            }
            _ => Ok(!self.dependence.mentions(self.ctx, e)? && self.add_letter(e)),
        }
    }

    /// Each part is seen once, so there are no repetitions.
    fn add_letter(&mut self, e: Expr) -> bool {
        self.letters.push(e);
        true
    }
}

fn least_common_multiple(a: usize, b: usize) -> usize {
    let (mut common, mut rest) = (a, b);
    while rest != 0 {
        (common, rest) = (rest, common % rest);
    }
    (a / common).saturating_mul(b)
}

type Coordinates<K> = MonomialCoordinates<<K as Field>::Element>;

struct Reader<'a, 'c, 'w, K: Constants> {
    ctx: &'c Ctx<'w>,
    k: &'a K,
    variable: Expr,
    letters: &'a [Expr],
    roots: &'a [Root],
    algebra: &'a Algebra<K::Element>,
    memo: std::cell::RefCell<IdMap<Expr, Coordinates<K>>>,
}

impl<'a, 'c, 'w, K: Constants> Reader<'a, 'c, 'w, K> {
    /// `algebra` has the first `count` roots.
    fn new(
        ctx: &'c Ctx<'w>,
        k: &'a K,
        variable: Expr,
        survey: &'a Survey,
        count: usize,
        algebra: &'a Algebra<K::Element>,
    ) -> Self {
        Reader {
            ctx,
            k,
            variable,
            letters: &survey.letters,
            roots: &survey.roots[..count],
            algebra,
            memo: Default::default(),
        }
    }

    fn polynomial(&self, coefficients: Vec<K::Element>) -> Coordinates<K> {
        let mut coordinates = self.algebra.zero(self.k);
        coordinates[0] = Fraction::from_polynomial(self.k, Polynomial::new(self.k, coefficients));
        coordinates
    }

    /// The coordinates of `e`; `None` for a division by zero or by a zero
    /// divisor.
    fn read(&self, e: Expr) -> Result<Option<Coordinates<K>>, Error> {
        if let Some(known) = self.memo.borrow().get(&e) {
            return Ok(Some(known.clone()));
        }
        self.ctx.check()?;
        if let Some(index) = self.letters.iter().position(|letter| *letter == e) {
            return Ok(Some(self.polynomial(vec![self.k.letter_at(index)?])));
        }
        let result = match self.ctx.view(e)? {
            _ if e == self.variable => self.polynomial(vec![self.k.zero(), self.k.one()]),
            NodeView::Integer(value) => {
                let value = Rational::from_integer(value.clone());
                self.polynomial(vec![self.k.constant(&value)])
            }
            NodeView::Rational(value) => self.polynomial(vec![self.k.constant(value)]),
            NodeView::Call {
                function,
                arguments,
            } if function == B::Add.id() => {
                let mut sum = self.algebra.zero(self.k);
                for &argument in arguments {
                    let Some(term) = self.read(argument)? else {
                        return Ok(None);
                    };
                    for (slot, c) in sum.iter_mut().zip(&term) {
                        *slot = checked(slot.add(c, self.k))?;
                    }
                }
                sum
            }
            NodeView::Call {
                function,
                arguments,
            } if function == B::Multiply.id() => {
                let mut product = self.algebra.monomial(self.k, 0);
                for &argument in arguments {
                    let Some(factor) = self.read(argument)? else {
                        return Ok(None);
                    };
                    product = checked(self.algebra.multiply(self.k, &product, &factor))?;
                }
                product
            }
            NodeView::Call {
                function,
                arguments: &[base, exponent],
            } if function == B::Power.id() => {
                let Some((numerator, denominator)) = small_exponent(self.ctx, exponent)? else {
                    return Err(crate::internal("an exponent was not collected"));
                };
                let (value, power) = if denominator == 1 {
                    let Some(value) = self.read(base)? else {
                        return Ok(None);
                    };
                    (value, numerator)
                } else {
                    let (monomial, index) = self.root(base)?;
                    let steps = i64::try_from(index / denominator)
                        .map_err(|_| crate::internal("the index of a root is too large"))?;
                    (self.algebra.monomial(self.k, monomial), numerator * steps)
                };
                let Some(value) = self.power(value, power)? else {
                    return Ok(None);
                };
                value
            }
            _ => return Err(crate::internal("an integrand part was not collected")),
        };
        self.memo.borrow_mut().insert(e, result.clone());
        Ok(Some(result))
    }

    /// The index of the monomial of the root of `base`, and the root's
    /// index.
    fn root(&self, base: Expr) -> Result<(usize, usize), Error> {
        let mut monomial = 1;
        for root in self.roots {
            if root.base == base {
                return Ok((monomial, root.index));
            }
            monomial *= root.index;
        }
        Err(crate::internal("a root was not collected"))
    }

    fn power(&self, value: Coordinates<K>, exponent: i64) -> Result<Option<Coordinates<K>>, Error> {
        let mut square = if exponent < 0 {
            match checked(self.algebra.inverse(self.k, &value))? {
                Some(inverse) => inverse,
                None => return Ok(None),
            }
        } else {
            value
        };
        let mut result = self.algebra.monomial(self.k, 0);
        let mut remaining = exponent.unsigned_abs();
        while remaining > 0 {
            if remaining % 2 == 1 {
                result = checked(self.algebra.multiply(self.k, &result, &square))?;
            }
            remaining /= 2;
            if remaining > 0 {
                square = checked(self.algebra.multiply(self.k, &square, &square))?;
            }
        }
        Ok(Some(result))
    }
}
