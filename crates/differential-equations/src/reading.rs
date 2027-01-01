//! Expressions as rational functions of `x` over the rational functions of
//! the parameters, and back.
//!
//! The parameters are the parts free of `x` that are not numbers, sums,
//! products, or integer powers (symbols, `sin(a)`, `√a`), each read as an
//! independent indeterminate. An identity found this way holds for every
//! value of them. That something does *not* exist is proved only for
//! independent ones: see [`Parameters::independent`].

use verin_kernel::{BuiltinFunction as F, Ctx, Error, Expr, IdMap, Integer, NodeView, Rational};
use verin_polynomials::MultivariateIntegerPolynomial;

use crate::build;
use crate::field::{Field, Fraction, FunctionField, ParameterField, ParameterFraction};
use crate::operator::{IntegratedParts, integrate_logarithmic_derivative};
use crate::polynomial::Polynomial;
use crate::services::Services;

/// The largest exponent that is multiplied out.
const EXPONENT: u64 = 1 << 10;

pub type Constants<'c, 'w> = ParameterField<'c, 'w>;
pub type Constant = ParameterFraction;

#[derive(Clone, Debug, Default)]
pub struct Parameters {
    /// In canonical order.
    pub expressions: Vec<Expr>,
    /// Every one is a symbol, so no relation between them can be missed.
    pub independent: bool,
}

/// The parameters of `expressions`, or `None` when one is not a rational
/// function of `x`.
pub fn parameters(
    ctx: &Ctx<'_>,
    x: Expr,
    expressions: &[Expr],
) -> Result<Option<Parameters>, Error> {
    let mut found = Vec::new();
    let mut seen = IdMap::default();
    for &e in expressions {
        if !collect(ctx, x, e, &mut found, &mut seen)? {
            return Ok(None);
        }
    }
    found.sort_by(|a, b| ctx.compare(*a, *b));
    found.dedup();
    let mut independent = true;
    for &e in &found {
        independent &= matches!(ctx.view(e)?, NodeView::Symbol(_));
    }
    Ok(Some(Parameters {
        expressions: found,
        independent,
    }))
}

fn collect(
    ctx: &Ctx<'_>,
    x: Expr,
    e: Expr,
    found: &mut Vec<Expr>,
    seen: &mut IdMap<Expr, bool>,
) -> Result<bool, Error> {
    if let Some(&known) = seen.get(&e) {
        return Ok(known);
    }
    let readable = match ctx.view(e)? {
        NodeView::Integer(_) | NodeView::Rational(_) => true,
        _ if e == x => true,
        NodeView::Call {
            function,
            arguments,
        } if function == F::Add.id() || function == F::Multiply.id() => {
            let mut all = true;
            for &argument in arguments {
                all = all && collect(ctx, x, argument, found, seen)?;
            }
            all
        }
        NodeView::Call {
            function,
            arguments: &[base, exponent],
        } if function == F::Power.id() && integer_exponent(ctx, exponent)?.is_some() => {
            collect(ctx, x, base, found, seen)?
        }
        NodeView::Guarded { .. } | NodeView::Pending(_) => false,
        _ if !build::mentions(ctx, e, x)? => {
            found.push(e);
            true
        }
        _ => false,
    };
    seen.insert(e, readable);
    Ok(readable)
}

/// An exponent that is an integer small enough to multiply out.
pub fn integer_exponent(ctx: &Ctx<'_>, e: Expr) -> Result<Option<i64>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Integer(value) => value.to_i64().filter(|n| n.unsigned_abs() <= EXPONENT),
        _ => None,
    })
}

/// What reading and writing share for one equation.
pub struct Reader<'f, 'b, 'c, 'w> {
    pub f: &'f FunctionField<'b, Constants<'c, 'w>>,
    pub x: Expr,
    pub parameters: &'f Parameters,
    /// `x` and the parameters are real.
    pub real: bool,
}

impl<'f, 'b, 'c, 'w> Reader<'f, 'b, 'c, 'w> {
    pub fn new(
        f: &'f FunctionField<'b, Constants<'c, 'w>>,
        x: Expr,
        parameters: &'f Parameters,
    ) -> Result<Self, Error> {
        let ctx = f.constants.ctx;
        let mut real = build::is_real(ctx, x)?;
        for &parameter in &parameters.expressions {
            real = real && build::is_real(ctx, parameter)?;
        }
        Ok(Reader {
            f,
            x,
            parameters,
            real,
        })
    }

    fn ctx(&self) -> &'c Ctx<'w> {
        self.f.constants.ctx
    }

    /// `e` as a rational function; it was among the expressions whose
    /// parameters were collected.
    pub fn read(&self, e: Expr) -> Result<Fraction<Constant>, Error> {
        let (f, k, ctx) = (self.f, self.f.constants, self.ctx());
        k.check()?;
        Ok(match ctx.view(e)? {
            NodeView::Integer(value) => {
                f.constant(&k.rational(&Rational::from_integer(value.clone())))
            }
            NodeView::Rational(value) => f.constant(&k.rational(value)),
            _ if e == self.x => f.variable(),
            NodeView::Call {
                function,
                arguments,
            } if function == F::Add.id() => {
                let mut sum = f.zero();
                for &argument in arguments {
                    sum = f.add(&sum, &self.read(argument)?)?;
                }
                sum
            }
            NodeView::Call {
                function,
                arguments,
            } if function == F::Multiply.id() => {
                let mut product = f.one();
                for &argument in arguments {
                    product = f.multiply(&product, &self.read(argument)?)?;
                }
                product
            }
            NodeView::Call {
                function,
                arguments: &[base, exponent],
            } if function == F::Power.id() && integer_exponent(ctx, exponent)?.is_some() => {
                let exponent = integer_exponent(ctx, exponent)?.unwrap_or(0);
                let base = self.read(base)?;
                if exponent < 0 && f.is_zero(&base) {
                    return Err(Error::new(
                        verin_kernel::ErrorKind::Undefined { condition: None },
                        "a denominator is identically zero",
                    ));
                }
                f.power(&base, exponent)?
            }
            _ => match self
                .parameters
                .expressions
                .binary_search_by(|p| ctx.compare(*p, e))
            {
                Ok(index) => f.constant(&k.parameter(index)?),
                Err(_) => return Err(crate::internal("a parameter was not collected")),
            },
        })
    }

    pub fn constant(&self, a: &Constant) -> Result<Expr, Error> {
        let numerator = self.parameter_polynomial(&a.numerator)?;
        let denominator = self.parameter_polynomial(&a.denominator)?;
        if denominator == build::integer(self.ctx(), 1)? {
            return Ok(numerator);
        }
        build::divide(self.ctx(), numerator, denominator)
    }

    fn parameter_polynomial(&self, p: &MultivariateIntegerPolynomial) -> Result<Expr, Error> {
        polynomial_expression(self.ctx(), &self.parameters.expressions, p)
    }

    /// The polynomials in the parameters that were divided by: the generic
    /// answer holds where they do not vanish.
    pub fn recorded(&self) -> Result<Vec<Expr>, Error> {
        let conditions = self.f.constants.conditions.borrow();
        conditions
            .iter()
            .map(|p| self.parameter_polynomial(p))
            .collect()
    }

    pub fn polynomial(&self, p: &Polynomial<Constant>) -> Result<Expr, Error> {
        let ctx = self.ctx();
        let mut terms = Vec::new();
        for (power, c) in p.coefficients().iter().enumerate() {
            if self.f.constants.is_zero(c) {
                continue;
            }
            let c = self.constant(c)?;
            terms.push(match power {
                0 => c,
                1 => build::multiply(ctx, &[c, self.x])?,
                _ => build::multiply(ctx, &[c, build::power(ctx, self.x, power as i64)?])?,
            });
        }
        build::add(ctx, &terms)
    }

    pub fn fraction(&self, a: &Fraction<Constant>) -> Result<Expr, Error> {
        let numerator = self.polynomial(&a.numerator)?;
        if a.denominator.degree_or_zero() == 0 {
            return Ok(numerator);
        }
        build::divide(self.ctx(), numerator, self.polynomial(&a.denominator)?)
    }

    /// `base^exponent`, a solution of `y'/y = exponent base'/base`. On the
    /// real line `|base|` is the base of a power that is not an integer: it
    /// differs by a constant factor on each side of a zero, and is real.
    fn power(&self, base: &Polynomial<Constant>, exponent: &Constant) -> Result<Expr, Error> {
        let ctx = self.ctx();
        let integral = self
            .f
            .constants
            .as_rational(exponent)
            .is_some_and(|value| value.is_integer());
        let base = self.polynomial(base)?;
        let base = if self.real && !integral {
            build::magnitude(ctx, base)?
        } else {
            base
        };
        ctx.power(base, self.constant(exponent)?)
    }

    /// `exp(scale ∫ w)`. What has no logarithm over the field stays an
    /// integral where the service does not find it.
    pub fn exponential_of_integral(
        &self,
        services: &dyn Services,
        w: &Fraction<Constant>,
        scale: &Constant,
    ) -> Result<Expr, Error> {
        let (f, k, ctx) = (self.f, self.f.constants, self.ctx());
        let w = f.scale(w, scale)?;
        let IntegratedParts {
            rational,
            logarithms,
            rest,
        } = integrate_logarithmic_derivative(f, &w)?;
        let mut factors = Vec::new();
        for (base, exponent) in &logarithms {
            if !k.is_zero(exponent) {
                factors.push(self.power(base, exponent)?);
            }
        }
        let mut exponent = vec![self.fraction(&rational)?];
        if !f.is_zero(&rest) {
            exponent.push(services.integrate(ctx, self.fraction(&rest)?, self.x)?);
        }
        let exponent = build::add(ctx, &exponent)?;
        if !build::is_zero(ctx, exponent)? {
            factors.push(build::exponential(ctx, exponent)?);
        }
        build::multiply(ctx, &factors)
    }
}

/// A polynomial in `variables` as an expression.
pub fn polynomial_expression(
    ctx: &Ctx<'_>,
    variables: &[Expr],
    p: &MultivariateIntegerPolynomial,
) -> Result<Expr, Error> {
    let mut terms = Vec::with_capacity(p.terms().len());
    for (monomial, value) in p.terms() {
        let mut factors = Vec::new();
        if *value != Integer::ONE || monomial.total_degree() == 0 {
            factors.push(ctx.integer(value.clone())?);
        }
        for (variable, &exponent) in variables.iter().zip(monomial.exponents()) {
            match exponent {
                0 => {}
                1 => factors.push(*variable),
                _ => factors.push(build::power(ctx, *variable, i64::from(exponent))?),
            }
        }
        terms.push(build::multiply(ctx, &factors)?);
    }
    build::add(ctx, &terms)
}
