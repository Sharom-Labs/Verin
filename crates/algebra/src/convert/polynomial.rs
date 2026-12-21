//! Second pass, polynomial reading: an expression as one sparse polynomial,
//! over the rationals, or over the integers when every number in it is an
//! integer (whose products then pack exponents and keep coefficients in
//! machine words).

use std::rc::Rc;

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, IdMap, Integer, NodeView, Rational};
use verin_polynomials::{
    Monomial, MonomialOrder, MultivariateIntegerPolynomial as IntegerPolynomial,
    MultivariateRationalPolynomial as Polynomial,
};

use super::{Exponent, Generators, Mode, exponent};
use crate::error::{from_polynomial, internal};

/// `e` (guards stripped) as a polynomial in `generators`, which must have
/// been collected from `e` in [`Mode::Polynomial`] or [`Mode::Strict`].
pub(crate) fn to_polynomial(
    ctx: &Ctx<'_>,
    generators: &Generators,
    e: Expr,
) -> Result<Polynomial, Error> {
    match read::<Polynomial>(ctx, generators, &[e])? {
        Some(mut polynomials) => Ok(polynomials.remove(0)),
        None => Err(internal("a rational polynomial reading failed")),
    }
}

/// `expressions` as polynomials over the rationals, reading parts they
/// share once.
pub(crate) fn to_polynomials(
    ctx: &Ctx<'_>,
    generators: &Generators,
    expressions: &[Expr],
) -> Result<Vec<Polynomial>, Error> {
    read::<Polynomial>(ctx, generators, expressions)?
        .ok_or_else(|| internal("a rational polynomial reading failed"))
}

/// `expressions` as polynomials over the integers, reading parts they
/// share once, or `None` when a number in them is not an integer (read
/// them with [`to_polynomials`] then).
pub(crate) fn to_integer_polynomials(
    ctx: &Ctx<'_>,
    generators: &Generators,
    expressions: &[Expr],
) -> Result<Option<Vec<IntegerPolynomial>>, Error> {
    if !generators.integral {
        return Ok(None);
    }
    read::<IntegerPolynomial>(ctx, generators, expressions)
}

/// A flat integer sum with no denominators or root-generator changes.
/// The fraction caller can retain the exact integer coefficients without
/// constructing a rational polynomial with unit denominator for each term.
pub(crate) fn expanded_integer_sum(
    ctx: &Ctx<'_>,
    generators: &Generators,
    e: Expr,
) -> Result<Option<IntegerPolynomial>, Error> {
    if !generators.integral || generators.root_generators().next().is_some() {
        return Ok(None);
    }
    match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if function == BuiltinFunction::Add.id() => {
            IntegerPolynomial::flat_sum(ctx, generators, arguments)
        }
        _ => Ok(None),
    }
}

fn read<P: Readable>(
    ctx: &Ctx<'_>,
    generators: &Generators,
    expressions: &[Expr],
) -> Result<Option<Vec<P>>, Error> {
    if generators.mode == Mode::Fraction {
        return Err(internal("a fraction reading was used as a polynomial"));
    }
    let mut reader = Reader {
        ctx,
        generators,
        memo: IdMap::default(),
    };
    let mut shared = Vec::with_capacity(expressions.len());
    for &e in expressions {
        match reader.read(e)? {
            Some(polynomial) => shared.push(polynomial),
            None => return Ok(None),
        }
    }
    // Without the memo, each result not read twice is the only copy.
    drop(reader);
    Ok(Some(shared.into_iter().map(Rc::unwrap_or_clone).collect()))
}

/// A coefficient ring the reader can read into.
trait Readable: Clone + Sized {
    fn constant(count: usize, value: Integer) -> Self;
    /// `None` when the ring has no such element (a fraction, over the
    /// integers).
    fn rational(count: usize, value: &Rational) -> Option<Self>;
    fn variable(ctx: &Ctx<'_>, count: usize, index: usize, power: u32) -> Result<Self, Error>;
    fn sum(&self, other: &Self, ctx: &Ctx<'_>) -> Result<Self, Error>;
    fn product(&self, other: &Self, ctx: &Ctx<'_>) -> Result<Self, Error>;
    fn power(&self, n: u64, count: usize, ctx: &Ctx<'_>) -> Result<Self, Error> {
        power_in(ctx, self, n, count)
    }
    fn flat_sum(
        _ctx: &Ctx<'_>,
        _generators: &Generators,
        _terms: &[Expr],
    ) -> Result<Option<Self>, Error> {
        Ok(None)
    }
    fn sum_many(mut terms: Vec<Rc<Self>>, ctx: &Ctx<'_>, count: usize) -> Result<Self, Error> {
        while terms.len() > 1 {
            let mut next = Vec::with_capacity(terms.len().div_ceil(2));
            let mut iter = terms.into_iter();
            while let Some(a) = iter.next() {
                next.push(if let Some(b) = iter.next() {
                    Rc::new(a.sum(&b, ctx)?)
                } else {
                    a
                });
            }
            terms = next;
        }
        Ok(terms
            .pop()
            .map(Rc::unwrap_or_clone)
            .unwrap_or_else(|| Self::constant(count, Integer::ZERO)))
    }
}

impl Readable for Polynomial {
    fn constant(count: usize, value: Integer) -> Polynomial {
        constant(count, Rational::from_integer(value))
    }

    fn rational(count: usize, value: &Rational) -> Option<Polynomial> {
        Some(constant(count, value.clone()))
    }

    fn variable(
        ctx: &Ctx<'_>,
        count: usize,
        index: usize,
        power: u32,
    ) -> Result<Polynomial, Error> {
        monomial(ctx, count, index, power)
    }

    fn sum(&self, other: &Polynomial, ctx: &Ctx<'_>) -> Result<Polynomial, Error> {
        self.add(other, ctx.run()).map_err(from_polynomial)
    }

    fn product(&self, other: &Polynomial, ctx: &Ctx<'_>) -> Result<Polynomial, Error> {
        self.multiply(other, ctx.run()).map_err(from_polynomial)
    }
}

impl Readable for IntegerPolynomial {
    fn constant(count: usize, value: Integer) -> IntegerPolynomial {
        IntegerPolynomial::constant(count, MonomialOrder::Lexicographic, value)
    }

    fn rational(_count: usize, _value: &Rational) -> Option<IntegerPolynomial> {
        None
    }

    fn variable(
        _ctx: &Ctx<'_>,
        count: usize,
        index: usize,
        power: u32,
    ) -> Result<IntegerPolynomial, Error> {
        let monomial = Monomial::one(count).with_exponent(index, power);
        IntegerPolynomial::new(
            count,
            MonomialOrder::Lexicographic,
            vec![(monomial, Integer::ONE)],
        )
        .map_err(from_polynomial)
    }

    fn sum(&self, other: &IntegerPolynomial, _ctx: &Ctx<'_>) -> Result<IntegerPolynomial, Error> {
        self.add(other).map_err(from_polynomial)
    }

    fn flat_sum(
        ctx: &Ctx<'_>,
        generators: &Generators,
        summands: &[Expr],
    ) -> Result<Option<Self>, Error> {
        let count = generators.count();
        let mut terms = Vec::with_capacity(summands.len());
        for &term in summands {
            ctx.check()?;
            let factors = match ctx.view(term)? {
                NodeView::Call {
                    function,
                    arguments,
                } if function == BuiltinFunction::Multiply.id() => arguments,
                _ => std::slice::from_ref(&term),
            };
            let mut monomial = Monomial::one(count);
            let mut coefficient = None;
            for &factor in factors {
                let power = match ctx.view(factor)? {
                    NodeView::Integer(n) if coefficient.is_none() => {
                        coefficient = Some(n.clone());
                        continue;
                    }
                    NodeView::Call {
                        function,
                        arguments: &[base, power],
                    } if function == BuiltinFunction::Power.id() => {
                        // An opaque power can itself be a generator; only
                        // decompose powers of an exact, already-known base.
                        match (generators.index_of(base), exponent(ctx, power)?) {
                            (Some(i), Exponent::Natural(n)) => {
                                u32::try_from(n).ok().map(|n| (i, n))
                            }
                            (_, Exponent::NegativeInteger(_) | Exponent::Root { .. })
                                if generators.mode == Mode::Fraction =>
                            {
                                None
                            }
                            _ => generators.index_of(factor).map(|i| (i, 1)),
                        }
                    }
                    _ => generators.index_of(factor).map(|i| (i, 1)),
                };
                let Some((index, power)) = power else {
                    return Ok(None);
                };
                let Some(n) = monomial.exponents()[index].checked_add(power) else {
                    return Err(from_polynomial(
                        verin_polynomials::PolynomialError::ExponentOverflow,
                    ));
                };
                monomial = monomial.with_exponent(index, n);
            }
            terms.push((monomial, coefficient.unwrap_or(Integer::ONE)));
        }
        Self::new(count, MonomialOrder::Lexicographic, terms)
            .map(Some)
            .map_err(from_polynomial)
    }

    fn sum_many(polynomials: Vec<Rc<Self>>, ctx: &Ctx<'_>, count: usize) -> Result<Self, Error> {
        let mut terms = Vec::with_capacity(polynomials.len());
        for p in polynomials {
            ctx.check()?;
            terms.extend(p.terms().iter().cloned());
        }
        Self::new(count, MonomialOrder::Lexicographic, terms).map_err(from_polynomial)
    }

    fn product(
        &self,
        other: &IntegerPolynomial,
        ctx: &Ctx<'_>,
    ) -> Result<IntegerPolynomial, Error> {
        self.multiply(other, ctx.run()).map_err(from_polynomial)
    }

    fn power(&self, n: u64, _count: usize, ctx: &Ctx<'_>) -> Result<Self, Error> {
        IntegerPolynomial::power(self, n, ctx.run()).map_err(from_polynomial)
    }
}

struct Reader<'a, 'w, P> {
    ctx: &'a Ctx<'w>,
    generators: &'a Generators,
    /// Shared, so remembering a part costs no copy of its terms.
    memo: IdMap<Expr, Rc<P>>,
}

impl<P: Readable> Reader<'_, '_, P> {
    /// `None` when a number is not in the ring.
    fn read(&mut self, e: Expr) -> Result<Option<Rc<P>>, Error> {
        if let Some(known) = self.memo.get(&e) {
            return Ok(Some(Rc::clone(known)));
        }
        self.ctx.check()?;
        let count = self.generators.count();
        let result = match self.ctx.view(e)? {
            NodeView::Integer(value) => Rc::new(P::constant(count, value.clone())),
            NodeView::Rational(value) => match P::rational(count, value) {
                Some(constant) => Rc::new(constant),
                None => return Ok(None),
            },
            NodeView::Call {
                function,
                arguments,
            } if function == BuiltinFunction::Add.id()
                && (self.generators.mode == Mode::Strict && arguments.len() >= 64
                    || self.generators.mode == Mode::Polynomial && arguments.len() >= 512) =>
            {
                // A wide sum of expanded factors needs just one polynomial
                // normalization, not a growing merge for every summand.
                // Root generators rescale powers; only the recursive reader
                // applies that scaling when a base also appears under a root.
                let flat = if self.generators.mode == Mode::Strict
                    || self.generators.root_generators().next().is_none()
                {
                    P::flat_sum(self.ctx, self.generators, arguments)?
                } else {
                    None
                };
                if let Some(sum) = flat {
                    Rc::new(sum)
                } else {
                    let mut terms = Vec::with_capacity(arguments.len());
                    for &argument in arguments {
                        let Some(term) = self.read(argument)? else {
                            return Ok(None);
                        };
                        terms.push(term);
                    }
                    Rc::new(P::sum_many(terms, self.ctx, count)?)
                }
            }
            NodeView::Call {
                function,
                arguments,
            } if function == BuiltinFunction::Add.id() => {
                let mut sum: Option<P> = None;
                for &argument in arguments {
                    let Some(term) = self.read(argument)? else {
                        return Ok(None);
                    };
                    sum = Some(match sum {
                        Some(sum) => sum.sum(&term, self.ctx)?,
                        None => P::clone(&term),
                    });
                }
                Rc::new(sum.unwrap_or_else(|| P::constant(count, Integer::ZERO)))
            }
            NodeView::Call {
                function,
                arguments,
            } if function == BuiltinFunction::Multiply.id() => {
                let mut product: Option<P> = None;
                for &argument in arguments {
                    let Some(factor) = self.read(argument)? else {
                        return Ok(None);
                    };
                    product = Some(match product {
                        Some(product) => product.product(&factor, self.ctx)?,
                        None => P::clone(&factor),
                    });
                }
                Rc::new(product.unwrap_or_else(|| P::constant(count, Integer::ONE)))
            }
            NodeView::Call {
                function,
                arguments: &[base, power],
            } if function == BuiltinFunction::Power.id() => {
                match self.read_power(e, base, power)? {
                    Some(result) => result,
                    None => return Ok(None),
                }
            }
            _ => self.variable(e, false, 1, 1)?,
        };
        self.memo.insert(e, Rc::clone(&result));
        Ok(Some(result))
    }

    fn read_power(&mut self, whole: Expr, base: Expr, power: Expr) -> Result<Option<Rc<P>>, Error> {
        Ok(Some(match exponent(self.ctx, power)? {
            Exponent::Natural(n) => {
                let Some(base) = self.read(base)? else {
                    return Ok(None);
                };
                Rc::new(base.power(n, self.generators.count(), self.ctx)?)
            }
            Exponent::NegativeInteger(n) => self.variable(base, true, n, 1)?,
            Exponent::Root {
                numerator,
                denominator,
                negative,
            } => self.variable(base, negative, numerator, denominator)?,
            Exponent::Other => self.variable(whole, false, 1, 1)?,
        }))
    }

    fn variable(
        &self,
        base: Expr,
        negative: bool,
        numerator: u64,
        denominator: u64,
    ) -> Result<Rc<P>, Error> {
        let (index, power) = self
            .generators
            .lookup(base, negative, numerator, denominator)?;
        Ok(Rc::new(P::variable(
            self.ctx,
            self.generators.count(),
            index,
            power,
        )?))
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
    let terms = vec![(
        Monomial::one(count).with_exponent(index, power),
        Rational::ONE,
    )];
    Polynomial::new(count, MonomialOrder::Lexicographic, terms, ctx.run()).map_err(from_polynomial)
}

/// `base ** n` by repeated squaring.
pub(crate) fn power_of(ctx: &Ctx<'_>, base: &Polynomial, n: u64) -> Result<Polynomial, Error> {
    power_in(ctx, base, n, base.variable_count())
}

fn power_in<P: Readable>(ctx: &Ctx<'_>, base: &P, n: u64, count: usize) -> Result<P, Error> {
    let mut result: Option<P> = None;
    let mut square = base.clone();
    let mut remaining = n;
    while remaining > 0 {
        if remaining & 1 == 1 {
            result = Some(match result {
                Some(result) => result.product(&square, ctx)?,
                None => square.clone(),
            });
        }
        remaining >>= 1;
        if remaining > 0 {
            square = square.product(&square, ctx)?;
        }
    }
    Ok(result.unwrap_or_else(|| P::constant(count, Integer::ONE)))
}
