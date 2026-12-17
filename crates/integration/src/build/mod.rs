//! Antiderivatives of rational functions as expressions, following the
//! variable's domain: along a real variable (with real parameters) a
//! logarithm of a real argument is `log(|u|)` and a conjugate pair of
//! residues becomes a logarithm and arctangents (Rioboo); otherwise
//! logarithms are complex, written with radicals for quadratic residue
//! polynomials and with root values `root(#1 ↦ q(#1), k)` beyond.

mod arctangent;
mod elements;
pub(crate) mod logarithms;
mod real;

use cedar_kernel::{BuiltinFunction, Ctx, Error, Expr, Integer, Rational};

use crate::polynomial::Polynomial;
use crate::rational::Antiderivative;

pub(crate) use elements::{Expressible, parameter_polynomial};

/// What building needs to know about the call.
pub(crate) struct Builder<'c, 'w> {
    pub(crate) ctx: &'c Ctx<'w>,
    pub(crate) variable: Expr,
    /// The parameters' expressions, in the reading's order.
    pub(crate) parameters: Vec<Expr>,
    /// The variable and every parameter are real by their facts.
    pub(crate) real: bool,
}

impl Builder<'_, '_> {
    pub(crate) fn integer(&self, value: i64) -> Result<Expr, Error> {
        self.ctx.integer(Integer::from_i64(value))
    }

    pub(crate) fn rational(&self, value: &Rational) -> Result<Expr, Error> {
        if value.is_integer() {
            return self.ctx.integer(value.numerator().clone());
        }
        self.ctx.rational(value.clone())
    }

    pub(crate) fn add(&self, terms: &[Expr]) -> Result<Expr, Error> {
        match terms {
            [] => self.integer(0),
            [only] => Ok(*only),
            _ => self.ctx.construct_builtin(BuiltinFunction::Add, terms),
        }
    }

    pub(crate) fn multiply(&self, factors: &[Expr]) -> Result<Expr, Error> {
        match factors {
            [] => self.integer(1),
            [only] => Ok(*only),
            _ => self
                .ctx
                .construct_builtin(BuiltinFunction::Multiply, factors),
        }
    }

    pub(crate) fn divide(&self, a: Expr, b: Expr) -> Result<Expr, Error> {
        let inverse = self.ctx.power(b, self.integer(-1)?)?;
        self.multiply(&[a, inverse])
    }

    pub(crate) fn square_root(&self, a: Expr) -> Result<Expr, Error> {
        let half = self.rational(&Rational::new(
            Integer::ONE,
            Integer::from_i64(2),
            self.ctx.run(),
        )?)?;
        self.ctx.power(a, half)
    }

    pub(crate) fn function(&self, name: &str, argument: Expr) -> Result<Expr, Error> {
        let function = self
            .ctx
            .registry()
            .function(name)
            .ok_or_else(|| crate::internal("an elementary function is not registered"))?;
        self.ctx.construct(function, &[argument])
    }

    /// `log(u)`, or `log(|u|)` when `absolute`.
    pub(crate) fn logarithm(&self, u: Expr, absolute: bool) -> Result<Expr, Error> {
        let argument = if absolute {
            self.ctx
                .construct_builtin(BuiltinFunction::Magnitude, &[u])?
        } else {
            u
        };
        self.ctx
            .construct_builtin(BuiltinFunction::Log, &[argument])
    }

    /// `Σ cᵢ atⁱ` for coefficient expressions `cᵢ`.
    pub(crate) fn polynomial_at(&self, coefficients: &[Expr], at: Expr) -> Result<Expr, Error> {
        let mut terms = Vec::with_capacity(coefficients.len());
        for (power, &c) in coefficients.iter().enumerate() {
            if c == self.integer(0)? {
                continue;
            }
            let term = match power {
                0 => c,
                1 => self.multiply(&[c, at])?,
                _ => {
                    let p = self.ctx.power(at, self.integer(power as i64)?)?;
                    self.multiply(&[c, p])?
                }
            };
            terms.push(term);
        }
        self.add(&terms)
    }
}

/// The expression of a rational-function antiderivative, or `None` when
/// a logarithm term has no form over this field.
pub(crate) fn antiderivative<K: Expressible>(
    k: &K,
    builder: &Builder<'_, '_>,
    result: &Antiderivative<K::Element>,
) -> Result<Option<Expr>, Error> {
    let x = builder.variable;
    let numerator = polynomial(k, builder, &result.numerator, x)?;
    let denominator = polynomial(k, builder, &result.denominator, x)?;
    let mut terms = vec![builder.divide(numerator, denominator)?];
    for term in &result.logarithms {
        match logarithms::term(k, builder, term)? {
            Some(value) => terms.push(value),
            None => return Ok(None),
        }
    }
    builder.add(&terms).map(Some)
}

/// `p(at)` for `p` over `K`.
pub(crate) fn polynomial<K: Expressible>(
    k: &K,
    builder: &Builder<'_, '_>,
    p: &Polynomial<K::Element>,
    at: Expr,
) -> Result<Expr, Error> {
    let mut coefficients = Vec::with_capacity(p.coefficients().len());
    for c in p.coefficients() {
        coefficients.push(k.expression(builder, c)?);
    }
    builder.polynomial_at(&coefficients, at)
}
