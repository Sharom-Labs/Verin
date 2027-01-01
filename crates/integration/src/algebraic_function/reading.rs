//! Reading an expression as an element of a tower of roots.
//!
//! Each radicand that occurs under a fractional power is one root
//! `f^(1/q)`, `q` the least common multiple of the denominators of its
//! exponents. Every `f^(p/q')` is then a power of it, which is an identity
//! of principal powers. Roots of different radicands stay different
//! functions, whatever relations they have: nothing is split or merged, so
//! the reading needs no condition.

use verin_algebraic_functions::{
    Algebra, AlgebraicIntegrand, Extension, Fraction, MonomialCoordinates, Polynomial,
    RationalField,
};
use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, IdMap, IdSet, NodeView, Rational};

use super::checked;
use crate::dependence::Dependence;

/// Larger exponents are left alone: they would be expanded.
const LARGEST_EXPONENT: u64 = 64;

pub(super) struct Root {
    pub(super) base: Expr,
    pub(super) index: usize,
}

pub(super) struct Reading {
    /// In an order in which each radicand has only earlier roots.
    pub(super) roots: Vec<Root>,
    pub(super) integrand: AlgebraicIntegrand,
}

pub(super) enum Outcome {
    Read(Reading),
    /// The functions have this degree over ℚ(x), above the limit.
    TooLarge(usize),
    NotAlgebraic,
}

pub(super) fn read(
    ctx: &Ctx<'_>,
    k: &RationalField<'_>,
    variable: Expr,
    e: Expr,
    largest_degree: usize,
) -> Result<Outcome, Error> {
    let mut collector = Collector {
        ctx,
        dependence: Dependence::new(variable),
        seen: IdSet::default(),
        roots: Vec::new(),
    };
    if !collector.collect(e)? {
        return Ok(Outcome::NotAlgebraic);
    }
    let roots = collector.roots;
    let degree = roots
        .iter()
        .fold(1_usize, |degree, root| degree.saturating_mul(root.index));
    if degree > largest_degree {
        return Ok(Outcome::TooLarge(degree));
    }
    let mut extensions = Vec::with_capacity(roots.len());
    for (position, root) in roots.iter().enumerate() {
        let algebra = checked(Algebra::new(k, &extensions))?;
        let reader = Reader::new(ctx, k, variable, &roots[..position], &algebra);
        let Some(radicand) = reader.read(root.base)? else {
            return Ok(Outcome::NotAlgebraic);
        };
        if checked(algebra.inverse(k, &radicand))?.is_none() {
            return Ok(Outcome::NotAlgebraic);
        }
        extensions.push(Extension::root(k, root.index, radicand));
    }
    let algebra = checked(Algebra::new(k, &extensions))?;
    let reader = Reader::new(ctx, k, variable, &roots, &algebra);
    let Some(coefficients) = reader.read(e)? else {
        return Ok(Outcome::NotAlgebraic);
    };
    Ok(Outcome::Read(Reading {
        roots,
        integrand: AlgebraicIntegrand {
            extensions,
            coefficients,
        },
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
                let Some((_, denominator)) = small_exponent(self.ctx, exponent)? else {
                    return Ok(false);
                };
                if !self.collect(base)? {
                    return Ok(false);
                }
                if denominator == 1 {
                    return Ok(true);
                }
                // The root of a number is a constant outside ℚ.
                if !self.dependence.mentions(self.ctx, base)? {
                    return Ok(false);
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
            _ => Ok(false),
        }
    }
}

fn least_common_multiple(a: usize, b: usize) -> usize {
    let (mut common, mut rest) = (a, b);
    while rest != 0 {
        (common, rest) = (rest, common % rest);
    }
    (a / common).saturating_mul(b)
}

type Coordinates = MonomialCoordinates<Rational>;

struct Reader<'a, 'c, 'w, 'r> {
    ctx: &'c Ctx<'w>,
    k: &'a RationalField<'r>,
    variable: Expr,
    roots: &'a [Root],
    algebra: &'a Algebra<Rational>,
    memo: std::cell::RefCell<IdMap<Expr, Coordinates>>,
}

impl<'a, 'c, 'w, 'r> Reader<'a, 'c, 'w, 'r> {
    fn new(
        ctx: &'c Ctx<'w>,
        k: &'a RationalField<'r>,
        variable: Expr,
        roots: &'a [Root],
        algebra: &'a Algebra<Rational>,
    ) -> Self {
        Reader {
            ctx,
            k,
            variable,
            roots,
            algebra,
            memo: Default::default(),
        }
    }

    fn polynomial(&self, coefficients: Vec<Rational>) -> Coordinates {
        let mut coordinates = self.algebra.zero(self.k);
        coordinates[0] = Fraction::from_polynomial(self.k, Polynomial::new(self.k, coefficients));
        coordinates
    }

    /// The coordinates of `e`; `None` for a division by zero or by a zero
    /// divisor.
    fn read(&self, e: Expr) -> Result<Option<Coordinates>, Error> {
        if let Some(known) = self.memo.borrow().get(&e) {
            return Ok(Some(known.clone()));
        }
        self.ctx.check()?;
        let result = match self.ctx.view(e)? {
            _ if e == self.variable => self.polynomial(vec![Rational::ZERO, Rational::ONE]),
            NodeView::Integer(value) => {
                self.polynomial(vec![Rational::from_integer(value.clone())])
            }
            NodeView::Rational(value) => self.polynomial(vec![value.clone()]),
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

    fn power(&self, value: Coordinates, exponent: i64) -> Result<Option<Coordinates>, Error> {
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
