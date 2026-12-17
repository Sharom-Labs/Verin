//! Coefficients of a truncated series: exact rationals on a fast path, and
//! any other expression (symbolic parameters, `√2`, `sin(b)`, `log(x)` in
//! a log-series) through ordinary construction.
//!
//! Rational arithmetic never touches the workspace, so series with
//! rational coefficients (the common case: `exp`, `sin`, rational
//! functions at rational points) cost a few hundred instructions per
//! coefficient operation. A coefficient becomes an expression only when an
//! operand is one.

use cedar_kernel::{
    BuiltinFunction, Ctx, Error, Expr, FactBits, Integer, NodeView, Rational, StandardDomain,
};

#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Coefficient {
    Rational(Rational),
    Expression(Expr),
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

    /// Structurally zero (an expression coefficient is never zero here:
    /// [`Arithmetic::normalize`] turns the expression `0` into a rational).
    pub(crate) fn is_zero(&self) -> bool {
        matches!(self, Coefficient::Rational(q) if q.is_zero())
    }

    pub(crate) fn is_one(&self) -> bool {
        matches!(self, Coefficient::Rational(q) if q.is_integer() && q.numerator().to_i64() == Some(1))
    }

    pub(crate) fn rational(&self) -> Option<&Rational> {
        match self {
            Coefficient::Rational(q) => Some(q),
            Coefficient::Expression(_) => None,
        }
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

    /// A rational stays rational; other numbers and expressions become
    /// expression coefficients.
    pub(crate) fn from_expr(&self, e: Expr) -> Result<Coefficient, Error> {
        Ok(match self.ctx.view(e)? {
            NodeView::Integer(n) => Coefficient::Rational(Rational::from_integer(n.clone())),
            NodeView::Rational(q) => Coefficient::Rational(q.clone()),
            _ => Coefficient::Expression(e),
        })
    }

    pub(crate) fn to_expr(&self, c: &Coefficient) -> Result<Expr, Error> {
        match c {
            Coefficient::Rational(q) => self.ctx.rational(q.clone()),
            Coefficient::Expression(e) => Ok(*e),
        }
    }

    fn normalize(&self, e: Expr) -> Result<Coefficient, Error> {
        self.from_expr(e)
    }

    pub(crate) fn add(&self, a: &Coefficient, b: &Coefficient) -> Result<Coefficient, Error> {
        match (a, b) {
            (Coefficient::Rational(x), Coefficient::Rational(y)) => {
                Ok(Coefficient::Rational(x.add(y, self.ctx.run())?))
            }
            _ if a.is_zero() => Ok(b.clone()),
            _ if b.is_zero() => Ok(a.clone()),
            _ => self.normalize(self.ctx.add(self.to_expr(a)?, self.to_expr(b)?)?),
        }
    }

    pub(crate) fn negate(&self, a: &Coefficient) -> Result<Coefficient, Error> {
        match a {
            Coefficient::Rational(x) => Ok(Coefficient::Rational(x.negate())),
            Coefficient::Expression(e) => {
                let minus_one = self.ctx.integer(Integer::from_i64(-1))?;
                self.normalize(self.ctx.multiply(minus_one, *e)?)
            }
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
            _ => self.normalize(self.ctx.multiply(self.to_expr(a)?, self.to_expr(b)?)?),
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
            _ => {
                let minus_one = self.ctx.integer(Integer::from_i64(-1))?;
                let inverse = self.ctx.power(self.to_expr(b)?, minus_one)?;
                self.multiply(a, &self.normalize(inverse)?)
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

    /// One sum of many terms: rationals are added directly, the rest in one
    /// `Add` construction (cheaper than folding pairwise).
    pub(crate) fn sum(&self, terms: Vec<Coefficient>) -> Result<Coefficient, Error> {
        let mut rational = Rational::from_integer(Integer::ZERO);
        let mut symbolic = Vec::new();
        for term in terms {
            match term {
                Coefficient::Rational(q) => rational = rational.add(&q, self.ctx.run())?,
                Coefficient::Expression(e) => symbolic.push(e),
            }
        }
        if symbolic.is_empty() {
            return Ok(Coefficient::Rational(rational));
        }
        if !rational.is_zero() {
            symbolic.push(self.ctx.rational(rational)?);
        }
        if symbolic.len() == 1 {
            return self.normalize(symbolic[0]);
        }
        self.normalize(
            self.ctx
                .construct_builtin(BuiltinFunction::Add, &symbolic)?,
        )
    }

    /// Whether `c` is real: by value, or by its facts.
    pub(crate) fn is_real(&self, c: &Coefficient) -> Result<bool, Error> {
        Ok(match c {
            Coefficient::Rational(_) => true,
            Coefficient::Expression(e) => self
                .ctx
                .facts(*e)?
                .domain
                .standard
                .contains(StandardDomain::REALS),
        })
    }

    /// Whether `c` is positive: by value, or by its facts.
    pub(crate) fn is_positive(&self, c: &Coefficient) -> Result<bool, Error> {
        Ok(match c {
            Coefficient::Rational(q) => q.signum() > 0,
            Coefficient::Expression(e) => self.ctx.facts(*e)?.bits.contains(FactBits::POSITIVE),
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
        self.normalize(self.ctx.construct_builtin(function, &[argument])?)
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
        self.normalize(self.ctx.power(base, exponent)?)
    }

    /// The expression of `c`, wrapped.
    pub(crate) fn expression(&self, e: Expr) -> Result<Coefficient, Error> {
        self.normalize(e)
    }
}
