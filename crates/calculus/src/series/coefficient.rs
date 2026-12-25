//! Coefficients of a truncated series: exact rationals on a fast path, and
//! anything else (symbolic parameters, `√2`, `sin(b)`, `log(x)` in a
//! log-series) as a polynomial in its atoms ([`super::symbolic`]).
//!
//! Neither touches the workspace for arithmetic, so series with rational
//! coefficients (the common case: `exp`, `sin`, rational functions at
//! rational points) cost a few hundred instructions per coefficient
//! operation, and symbolic ones a few per monomial. Expressions are built
//! only to read a coefficient's facts or to return it.

use std::rc::Rc;

use verin_kernel::{
    BuiltinFunction, Ctx, Error, Expr, FactBits, Integer, Rational, StandardDomain,
};

use super::symbolic::{self, Monomial, Symbolic};

#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Coefficient {
    Rational(Rational),
    /// Not a rational: a polynomial in atoms ([`super::symbolic`]).
    Symbolic(Rc<Symbolic>),
}

impl Coefficient {
    pub(crate) fn zero() -> Coefficient {
        Coefficient::Rational(Rational::from_integer(Integer::ZERO))
    }

    pub(crate) fn one() -> Coefficient {
        Coefficient::Rational(Rational::from_integer(Integer::ONE))
    }

    pub(crate) fn integer(value: i64) -> Coefficient {
        Coefficient::Rational(Rational::from_integer(Integer::from_i64(value)))
    }

    /// The atom `e` (`log(x)` in a log-series), unread.
    pub(crate) fn atom(e: Expr) -> Coefficient {
        Coefficient::Symbolic(Rc::new(Symbolic {
            terms: vec![(vec![(e, 1)], Rational::ONE)],
        }))
    }

    /// Exactly zero (a symbolic coefficient never is: its normal form has
    /// a non-constant term).
    pub(crate) fn is_zero(&self) -> bool {
        matches!(self, Coefficient::Rational(q) if q.is_zero())
    }

    pub(crate) fn is_one(&self) -> bool {
        matches!(self, Coefficient::Rational(q) if q.is_integer() && q.numerator().to_i64() == Some(1))
    }

    /// The coefficient of a term list in normal form.
    fn of_terms(terms: Vec<(Monomial, Rational)>) -> Coefficient {
        match terms.as_slice() {
            [] => Coefficient::zero(),
            [(monomial, q)] if monomial.is_empty() => Coefficient::Rational(q.clone()),
            _ => Coefficient::Symbolic(Rc::new(Symbolic { terms })),
        }
    }

    pub(crate) fn is_symbolic(&self) -> bool {
        matches!(self, Coefficient::Symbolic(_))
    }
}

/// Coefficient arithmetic in one workspace.
pub(crate) struct Arithmetic<'c, 'w> {
    pub(crate) ctx: &'c Ctx<'w>,
}

impl<'c, 'w> Arithmetic<'c, 'w> {
    pub(crate) fn new(ctx: &'c Ctx<'w>) -> Self {
        Arithmetic { ctx }
    }

    /// A rational stays rational; anything else becomes a polynomial in
    /// its atoms.
    pub(crate) fn read(&self, e: Expr) -> Result<Coefficient, Error> {
        Ok(Coefficient::of_terms(symbolic::read(self.ctx, e)?))
    }

    fn terms<'a>(&self, c: &'a Coefficient) -> std::borrow::Cow<'a, [(Monomial, Rational)]> {
        match c {
            Coefficient::Rational(q) => std::borrow::Cow::Owned(symbolic::constant(q.clone())),
            Coefficient::Symbolic(s) => std::borrow::Cow::Borrowed(&s.terms),
        }
    }

    pub(crate) fn to_expr(&self, c: &Coefficient) -> Result<Expr, Error> {
        match c {
            Coefficient::Rational(q) => self.ctx.rational(q.clone()),
            Coefficient::Symbolic(s) => symbolic::to_expr(self.ctx, &s.terms),
        }
    }

    pub(crate) fn add(&self, a: &Coefficient, b: &Coefficient) -> Result<Coefficient, Error> {
        match (a, b) {
            (Coefficient::Rational(x), Coefficient::Rational(y)) => {
                Ok(Coefficient::Rational(x.add(y, self.ctx.run())?))
            }
            _ if a.is_zero() => Ok(b.clone()),
            _ if b.is_zero() => Ok(a.clone()),
            _ => Ok(Coefficient::of_terms(symbolic::add(
                self.ctx,
                &self.terms(a),
                &self.terms(b),
            )?)),
        }
    }

    pub(crate) fn negate(&self, a: &Coefficient) -> Result<Coefficient, Error> {
        match a {
            Coefficient::Rational(x) => Ok(Coefficient::Rational(x.negate())),
            Coefficient::Symbolic(s) => Ok(Coefficient::of_terms(
                s.terms
                    .iter()
                    .map(|(m, c)| (m.clone(), c.negate()))
                    .collect(),
            )),
        }
    }

    pub(crate) fn subtract(&self, a: &Coefficient, b: &Coefficient) -> Result<Coefficient, Error> {
        self.add(a, &self.negate(b)?)
    }

    pub(crate) fn multiply(&self, a: &Coefficient, b: &Coefficient) -> Result<Coefficient, Error> {
        match (a, b) {
            (Coefficient::Rational(x), Coefficient::Rational(y)) => {
                Ok(Coefficient::Rational(x.multiply(y, self.ctx.run())?))
            }
            _ if a.is_zero() || b.is_zero() => Ok(Coefficient::zero()),
            _ if a.is_one() => Ok(b.clone()),
            _ if b.is_one() => Ok(a.clone()),
            (Coefficient::Rational(q), Coefficient::Symbolic(s))
            | (Coefficient::Symbolic(s), Coefficient::Rational(q)) => Ok(Coefficient::of_terms(
                symbolic::scale(self.ctx, &s.terms, q)?,
            )),
            (Coefficient::Symbolic(x), Coefficient::Symbolic(y)) => Ok(Coefficient::of_terms(
                symbolic::multiply(self.ctx, &x.terms, &y.terms)?,
            )),
        }
    }

    /// `a · n` for a machine integer.
    pub(crate) fn scale(&self, a: &Coefficient, n: i64) -> Result<Coefficient, Error> {
        self.multiply(a, &Coefficient::integer(n))
    }

    /// `a / b`. A symbolic divisor becomes a negative power: the result is
    /// undefined exactly where `b` vanishes, so it states its own
    /// requirement (as construction does for `x/x`).
    pub(crate) fn divide(&self, a: &Coefficient, b: &Coefficient) -> Result<Coefficient, Error> {
        match (a, b) {
            (Coefficient::Rational(x), Coefficient::Rational(y)) => {
                Ok(Coefficient::Rational(x.divide(y, self.ctx.run())?))
            }
            (_, Coefficient::Rational(y)) => {
                let inverse = Rational::ONE.divide(y, self.ctx.run())?;
                self.multiply(a, &Coefficient::Rational(inverse))
            }
            _ => {
                let minus_one = self.ctx.integer(Integer::from_i64(-1))?;
                let inverse = self.ctx.power(self.to_expr(b)?, minus_one)?;
                self.multiply(a, &self.read(inverse)?)
            }
        }
    }

    /// `a / n` for a nonzero machine integer.
    pub(crate) fn divide_integer(&self, a: &Coefficient, n: i64) -> Result<Coefficient, Error> {
        let n = Rational::from_integer(Integer::from_i64(n));
        self.divide(a, &Coefficient::Rational(n))
    }

    /// `a · p/q` for small integers.
    pub(crate) fn scale_rational(
        &self,
        a: &Coefficient,
        p: i64,
        q: i64,
    ) -> Result<Coefficient, Error> {
        let factor = Rational::new(Integer::from_i64(p), Integer::from_i64(q), self.ctx.run())?;
        self.multiply(a, &Coefficient::Rational(factor))
    }

    /// One sum of many terms, collected once.
    pub(crate) fn sum(&self, terms: Vec<Coefficient>) -> Result<Coefficient, Error> {
        let mut rational = Rational::from_integer(Integer::ZERO);
        let mut symbolic_terms = Vec::new();
        for term in terms {
            match term {
                Coefficient::Rational(q) => rational = rational.add(&q, self.ctx.run())?,
                Coefficient::Symbolic(s) => symbolic_terms.extend(s.terms.iter().cloned()),
            }
        }
        if symbolic_terms.is_empty() {
            return Ok(Coefficient::Rational(rational));
        }
        symbolic_terms.extend(symbolic::constant(rational));
        Ok(Coefficient::of_terms(symbolic::collect(
            self.ctx,
            symbolic_terms,
        )?))
    }

    /// Whether `c` is real: by value, or by its facts.
    pub(crate) fn is_real(&self, c: &Coefficient) -> Result<bool, Error> {
        Ok(match c {
            Coefficient::Rational(_) => true,
            Coefficient::Symbolic(_) => self
                .ctx
                .facts(self.to_expr(c)?)?
                .domain
                .standard
                .contains(StandardDomain::REALS),
        })
    }

    /// Whether `c` is positive: by value, or by its facts.
    pub(crate) fn is_positive(&self, c: &Coefficient) -> Result<bool, Error> {
        Ok(match c {
            Coefficient::Rational(q) => q.signum() > 0,
            Coefficient::Symbolic(_) => self
                .ctx
                .facts(self.to_expr(c)?)?
                .bits
                .contains(FactBits::POSITIVE),
        })
    }

    /// Whether `c` is negative: by value, or by its facts.
    pub(crate) fn is_negative(&self, c: &Coefficient) -> Result<bool, Error> {
        Ok(match c {
            Coefficient::Rational(q) => q.signum() < 0,
            Coefficient::Symbolic(_) => self
                .ctx
                .facts(self.to_expr(c)?)?
                .bits
                .contains(FactBits::NEGATIVE),
        })
    }

    /// Whether `c` is a negative or zero rational: certainly on the cut.
    pub(crate) fn is_on_cut(&self, c: &Coefficient) -> bool {
        matches!(c, Coefficient::Rational(q) if q.signum() <= 0)
    }

    /// The value of a one-argument built-in (`exp`, `log`, `sin`, ...) at a
    /// coefficient, by ordinary construction (so `exp(0)` is `1`).
    pub(crate) fn apply(
        &self,
        function: BuiltinFunction,
        c: &Coefficient,
    ) -> Result<Coefficient, Error> {
        let argument = self.to_expr(c)?;
        self.read(self.ctx.construct_builtin(function, &[argument])?)
    }

    /// `c^p` (principal) by construction.
    pub(crate) fn power(&self, c: &Coefficient, p: &Coefficient) -> Result<Coefficient, Error> {
        if let (Coefficient::Rational(base), Coefficient::Rational(exponent)) = (c, p)
            && exponent.is_integer()
            && let Some(n) = exponent.numerator().to_i64()
        {
            return Ok(Coefficient::Rational(base.power(n, self.ctx.run())?));
        }
        let base = self.to_expr(c)?;
        let exponent = self.to_expr(p)?;
        self.read(self.ctx.power(base, exponent)?)
    }

    /// The expression of `c`, wrapped.
    pub(crate) fn expression(&self, e: Expr) -> Result<Coefficient, Error> {
        self.read(e)
    }
}
