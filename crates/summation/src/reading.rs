//! Expressions as rational functions of the index over the rational
//! functions of the parameters, and as elements of a tower.
//!
//! The parameters are the parts free of the index that are not numbers,
//! sums, products, or integer powers, each read as an independent
//! indeterminate. An identity found this way holds for every value of them
//! where it is defined (see [`crate::validity`]). That something does *not* exist is
//! not proved this way for any single value.

use verin_kernel::{BuiltinFunction as F, Ctx, Error, Expr, Integer, NodeView, Rational};
use verin_polynomials::MultivariateIntegerPolynomial;
use verin_rewriting::binder;

use crate::build;
use crate::difference_field::{Element, Tower};
use crate::field::{
    Field, Fraction, FunctionField, ParameterField, ParameterFraction, integer_roots,
};
use crate::polynomial::Polynomial;

/// The largest exponent that is multiplied out.
const EXPONENT: u64 = 1 << 8;

/// The largest multiple of the index in a factorial.
const SLOPE: i64 = 8;

/// The most terms moved into or out of a nested sum.
const TERMS: i64 = 32;

pub type Constants<'c, 'w> = ParameterField<'c, 'w>;
pub type Constant = ParameterFraction;

#[derive(Clone, Debug, Default)]
pub struct Parameters {
    /// In canonical order.
    pub expressions: Vec<Expr>,
}

/// `name(argument)` of one argument, and a product of powers of such.
fn unary_call(ctx: &Ctx<'_>, e: Expr, names: &[&str]) -> Result<Option<(usize, Expr)>, Error> {
    let NodeView::Call {
        function,
        arguments: &[argument],
    } = ctx.view(e)?
    else {
        return Ok(None);
    };
    Ok(names
        .iter()
        .position(|name| ctx.registry().function(name) == Some(function))
        .map(|index| (index, argument)))
}

/// The summand at `n` and the bounds of a sum of one index over a range.
fn nested_sum(ctx: &Ctx<'_>, e: Expr, n: Expr) -> Result<Option<(Expr, Expr, Expr)>, Error> {
    let plain = binder::names(ctx, e)?.map_or(e, |(plain, _)| plain);
    let NodeView::Call {
        function,
        arguments: &[lambda, over, ..],
    } = ctx.view(plain)?
    else {
        return Ok(None);
    };
    if ctx.registry().function("sum") != Some(function)
        || !matches!(ctx.view(lambda)?, NodeView::Lambda { arity: 1, .. })
        // With `n` in the body as well as its own index, putting `n` for the
        // index would mix the two up.
        || build::mentions(ctx, lambda, n)?
    {
        return Ok(None);
    }
    let Some(&[low, high]) = build::arguments_of(ctx, over, F::Tuple)? else {
        return Ok(None);
    };
    Ok(Some((binder::instantiate(ctx, lambda, &[n])?, low, high)))
}

const FACTORIALS: [&str; 2] = ["factorial", "gamma_function"];

/// The parameters of `expressions`, or `None` when one is not built from
/// rational functions, powers, factorials, and sums.
pub fn parameters(
    ctx: &Ctx<'_>,
    n: Expr,
    expressions: &[Expr],
) -> Result<Option<Parameters>, Error> {
    let mut found = Vec::new();
    for &e in expressions {
        if !collect(ctx, n, e, &mut found, 64)? {
            return Ok(None);
        }
    }
    found.sort_by(|a, b| ctx.compare(*a, *b));
    found.dedup();
    Ok(Some(Parameters { expressions: found }))
}

fn collect(
    ctx: &Ctx<'_>,
    n: Expr,
    e: Expr,
    found: &mut Vec<Expr>,
    depth: u32,
) -> Result<bool, Error> {
    ctx.check()?;
    let Some(depth) = depth.checked_sub(1) else {
        return Ok(false);
    };
    let parts = match ctx.view(e)? {
        NodeView::Integer(_) | NodeView::Rational(_) => return Ok(true),
        _ if e == n => return Ok(true),
        NodeView::Call {
            function,
            arguments,
        } if function == F::Add.id() || function == F::Multiply.id() => arguments.to_vec(),
        NodeView::Call {
            function,
            arguments: &[base, exponent],
        } if function == F::Power.id()
            && (integer_exponent(ctx, exponent)?.is_some()
                || (build::mentions(ctx, exponent, n)? && !build::mentions(ctx, base, n)?)) =>
        {
            vec![base, exponent]
        }
        NodeView::Guarded { .. } | NodeView::Pending(_) => return Ok(false),
        _ if !build::mentions(ctx, e, n)? => {
            found.push(e);
            return Ok(true);
        }
        _ => {
            if let Some((_, argument)) = unary_call(ctx, e, &FACTORIALS)? {
                vec![argument]
            } else if let Some((body, low, high)) = nested_sum(ctx, e, n)? {
                vec![body, low, high]
            } else {
                return Ok(false);
            }
        }
    };
    for part in parts {
        if !collect(ctx, n, part, found, depth)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// An exponent that is an integer small enough to multiply out.
pub fn integer_exponent(ctx: &Ctx<'_>, e: Expr) -> Result<Option<i64>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Integer(value) => value.to_i64().filter(|n| n.unsigned_abs() <= EXPONENT),
        _ => None,
    })
}

/// What reading and writing share for one problem.
pub struct Reader<'f, 'b, 'c, 'w> {
    pub f: &'f FunctionField<'b, Constants<'c, 'w>>,
    pub n: Expr,
    pub parameters: &'f Parameters,
}

/// A summand read into a tower.
pub struct Summand {
    pub element: Element<Constant>,
    /// Expressions in `n` for the sums of the tower, in order.
    pub sums: Vec<Expr>,
    /// Polynomials in `n` that the summand divides by.
    pub divisors: Vec<Polynomial<Constant>>,
    /// The same for the terms of nested sums, in their index.
    pub inner_divisors: Vec<Polynomial<Constant>>,
    /// The first index from the start of the tower on at which a nested sum
    /// is not defined.
    pub undefined: Option<i64>,
}

impl<'f, 'b, 'c, 'w> Reader<'f, 'b, 'c, 'w> {
    pub fn new(
        f: &'f FunctionField<'b, Constants<'c, 'w>>,
        n: Expr,
        parameters: &'f Parameters,
    ) -> Self {
        Reader { f, n, parameters }
    }

    pub fn ctx(&self) -> &'c Ctx<'w> {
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
            _ if e == self.n => f.variable(),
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

    pub fn parameter_polynomial(&self, p: &MultivariateIntegerPolynomial) -> Result<Expr, Error> {
        polynomial_expression(self.ctx(), &self.parameters.expressions, p)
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
                1 => build::multiply(ctx, &[c, self.n])?,
                _ => build::multiply(ctx, &[c, build::power(ctx, self.n, power as i64)?])?,
            });
        }
        build::add(ctx, &terms)
    }

    /// A function of the index, without divisions by the parameters that it
    /// does not need.
    pub fn fraction(&self, a: &Fraction<Constant>) -> Result<Expr, Error> {
        let form = crate::validity::cleared(self.f.constants, a)?;
        let ctx = self.ctx();
        let numerator = build::multiply(
            ctx,
            &[
                self.parameter_polynomial(&form.factor.numerator)?,
                self.polynomial(&form.numerator)?,
            ],
        )?;
        let denominator = build::multiply(
            ctx,
            &[
                self.parameter_polynomial(&form.factor.denominator)?,
                self.polynomial(&form.denominator)?,
            ],
        )?;
        if denominator == build::integer(ctx, 1)? {
            return Ok(numerator);
        }
        build::divide(ctx, numerator, denominator)
    }

    /// Whether `e` is a rational function of the index here.
    fn is_rational(&self, e: Expr) -> Result<bool, Error> {
        let ctx = self.ctx();
        if !build::mentions(ctx, e, self.n)? || e == self.n {
            return Ok(true);
        }
        match ctx.view(e)? {
            NodeView::Call {
                function,
                arguments,
            } if function == F::Add.id() || function == F::Multiply.id() => {
                for &argument in arguments {
                    if !self.is_rational(argument)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            NodeView::Call {
                function,
                arguments: &[base, exponent],
            } if function == F::Power.id() && integer_exponent(ctx, exponent)?.is_some() => {
                self.is_rational(base)
            }
            _ => Ok(false),
        }
    }

    /// The bases of negative powers in a rational function.
    fn divisors(&self, e: Expr, found: &mut Vec<Polynomial<Constant>>) -> Result<(), Error> {
        let ctx = self.ctx();
        ctx.check()?;
        let NodeView::Call {
            function,
            arguments,
        } = ctx.view(e)?
        else {
            return Ok(());
        };
        if function == F::Add.id() || function == F::Multiply.id() {
            for &argument in arguments {
                self.divisors(argument, found)?;
            }
        } else if let &[base, exponent] = arguments
            && function == F::Power.id()
        {
            self.divisors(base, found)?;
            if integer_exponent(ctx, exponent)?.is_some_and(|exponent| exponent < 0) {
                let divisor = self.read(base)?.numerator;
                if divisor.degree_or_zero() > 0 && !found.contains(&divisor) {
                    found.push(divisor);
                }
            }
        }
        Ok(())
    }

    /// `slope · n + offset` with a small integer slope, not zero.
    fn affine(&self, e: Expr) -> Result<Option<(i64, Constant)>, Error> {
        if !self.is_rational(e)? {
            return Ok(None);
        }
        let k = self.f.constants;
        let value = self.read(e)?;
        if value.denominator.degree_or_zero() > 0 || value.numerator.degree() != Some(1) {
            return Ok(None);
        }
        let slope =
            crate::field::ConstantField::integer_value(k, &value.numerator.coefficient(k, 1));
        Ok(slope
            .filter(|slope| slope.abs() <= SLOPE)
            .map(|slope| (slope, value.numerator.coefficient(k, 0))))
    }

    /// Reads a summand into `tower`, whose sums so far are `summand.sums`.
    /// `None` where something is not of the form, or where its value at the
    /// start of the tower is not rational in the parameters.
    pub fn summand(
        &self,
        tower: &mut Tower<'_, Constants<'c, 'w>>,
        e: Expr,
    ) -> Result<Option<Summand>, Error> {
        let mut summand = Summand {
            element: Element::zero(),
            sums: Vec::new(),
            divisors: Vec::new(),
            inner_divisors: Vec::new(),
            undefined: None,
        };
        let Some(element) = self.element(tower, e, &mut summand)? else {
            return Ok(None);
        };
        summand.element = element;
        Ok(Some(summand))
    }

    fn element(
        &self,
        tower: &mut Tower<'_, Constants<'c, 'w>>,
        e: Expr,
        summand: &mut Summand,
    ) -> Result<Option<Element<Constant>>, Error> {
        let (f, k, ctx) = (self.f, self.f.constants, self.ctx());
        ctx.check()?;
        if self.is_rational(e)? {
            self.divisors(e, &mut summand.divisors)?;
            return Ok(Some(tower.rational(self.read(e)?)));
        }
        match ctx.view(e)? {
            NodeView::Call {
                function,
                arguments,
            } if function == F::Add.id() || function == F::Multiply.id() => {
                let adds = function == F::Add.id();
                let mut total = tower.rational(if adds { f.zero() } else { f.one() });
                for &argument in arguments {
                    let Some(part) = self.element(tower, argument, summand)? else {
                        return Ok(None);
                    };
                    total = if adds {
                        total.add(f, &part)?
                    } else {
                        total.multiply(f, &part)?
                    };
                }
                return Ok(Some(total));
            }
            NodeView::Call {
                function,
                arguments: &[base, exponent],
            } if function == F::Power.id() => {
                if let Some(exponent) = integer_exponent(ctx, exponent)? {
                    let Some(mut base) = self.element(tower, base, summand)? else {
                        return Ok(None);
                    };
                    if exponent < 0 {
                        let Some(inverse) = base.inverse(f)? else {
                            return Ok(None);
                        };
                        // The rational factor of the base divides too, even
                        // where it cancels later.
                        for (_, coefficient) in base.terms() {
                            let divisor = &coefficient.numerator;
                            if divisor.degree_or_zero() > 0 && !summand.divisors.contains(divisor) {
                                summand.divisors.push(divisor.clone());
                            }
                        }
                        base = inverse;
                    }
                    if exponent.abs() > SLOPE {
                        return Ok(None);
                    }
                    let mut total = tower.rational(f.one());
                    for _ in 0..exponent.abs() {
                        total = total.multiply(f, &base)?;
                    }
                    return Ok(Some(total));
                }
                let Some((slope, offset)) = self.affine(exponent)? else {
                    return Ok(None);
                };
                let Some(offset) = crate::field::ConstantField::integer_value(k, &offset) else {
                    return Ok(None);
                };
                let base = self.read(base)?;
                let Some(first) = slope
                    .checked_mul(tower.from)
                    .and_then(|first| first.checked_add(offset))
                    .filter(|first| first.unsigned_abs() <= EXPONENT)
                else {
                    return Ok(None);
                };
                // 0^(a n + b) is not a power with a constant quotient.
                if f.is_zero(&base) {
                    return Ok(None);
                }
                // A base with parameters must not vanish: its inverse
                // records that.
                let base = if slope < 0 || first < 0 {
                    f.inverse(&f.inverse(&base)?)?
                } else {
                    base
                };
                let start = f.power(&base, first)?;
                return match tower.adjoin_product(&f.power(&base, slope)?)? {
                    Ok(product) => Ok(Some(product.multiply(f, &tower.rational(start))?)),
                    Err(_) => Ok(None),
                };
            }
            _ => {}
        }
        if let Some((kind, argument)) = unary_call(ctx, e, &FACTORIALS)? {
            let Some((slope, offset)) = self.affine(argument)? else {
                return Ok(None);
            };
            // Γ(slope n + offset)
            let offset = if kind == 0 {
                k.add(&offset, &k.one())?
            } else {
                offset
            };
            return self.gamma(tower, slope, &offset);
        }
        let Some((body, low, high)) = nested_sum(ctx, e, self.n)? else {
            return Ok(None);
        };
        self.nested(tower, e, body, low, high, summand)
    }

    /// `Γ(slope n + offset)` as a product times its first value.
    fn gamma(
        &self,
        tower: &mut Tower<'_, Constants<'c, 'w>>,
        slope: i64,
        offset: &Constant,
    ) -> Result<Option<Element<Constant>>, Error> {
        let (f, k) = (self.f, self.f.constants);
        // The argument at the start is a positive integer, or the first
        // value is not a rational number.
        let first = k.add(offset, &k.integer(slope.saturating_mul(tower.from))?)?;
        let Some(first) = crate::field::ConstantField::integer_value(k, &first)
            .filter(|first| (1..=EXPONENT as i64).contains(first))
        else {
            return Ok(None);
        };
        let mut start = k.one();
        for factor in 1..first {
            start = k.multiply(&start, &k.integer(factor)?)?;
        }
        // Γ(x + slope)/Γ(x) for x = slope n + offset.
        let range = if slope > 0 { 0..slope } else { slope..0 };
        let mut ratio = f.one();
        for step in range {
            let factor = Polynomial::new(
                k,
                vec![k.add(offset, &k.integer(step)?)?, k.integer(slope)?],
            );
            ratio = f.multiply(&ratio, &f.polynomial(&factor))?;
        }
        if slope < 0 {
            ratio = f.inverse(&ratio)?;
        }
        Ok(match tower.adjoin_product(&ratio)? {
            Ok(product) => Some(product.scale(f, &start)?),
            Err(_) => None,
        })
    }

    /// `Σ_{i=low}^{n+c} body(i)` for an integer `low` and a small `c ≥ -1`.
    fn nested(
        &self,
        tower: &mut Tower<'_, Constants<'c, 'w>>,
        e: Expr,
        body: Expr,
        low: Expr,
        high: Expr,
        summand: &mut Summand,
    ) -> Result<Option<Element<Constant>>, Error> {
        let (f, k, ctx) = (self.f, self.f.constants, self.ctx());
        let Some(low) = integer_exponent(ctx, low)? else {
            return Ok(None);
        };
        let Some((1, beyond)) = self.affine(high)? else {
            return Ok(None);
        };
        let Some(beyond) = crate::field::ConstantField::integer_value(k, &beyond)
            .filter(|beyond| (-1..TERMS).contains(beyond))
        else {
            return Ok(None);
        };
        // Where the sum starts after the tower does, it is zero at first
        // and has no single formula.
        if low > tower.from || tower.from - low > TERMS {
            return Ok(None);
        }
        let outer = std::mem::take(&mut summand.divisors);
        let outer_undefined = summand.undefined.take();
        let inner = self.element(tower, body, summand)?;
        let own = std::mem::replace(&mut summand.divisors, outer);
        let Some(inner) = inner else {
            return Ok(None);
        };
        // The inner terms have to exist from `low` on. Where one after the
        // start of the tower does not, neither do the sums that reach it.
        let mut missing = summand.undefined;
        for divisor in own {
            for root in integer_roots(k, &divisor)? {
                if root >= tower.from {
                    missing = Some(missing.map_or(root, |index| index.min(root)));
                } else if root >= low {
                    return Ok(None);
                }
            }
            // The terms start at `low`, and a condition at the start of the
            // tower.
            let divisor = crate::shift::shift(k, &divisor, low - tower.from)?;
            if !summand.inner_divisors.contains(&divisor) {
                summand.inner_divisors.push(divisor);
            }
        }
        let missing = missing.map(|index| index.saturating_sub(beyond).max(tower.from));
        summand.undefined = match (outer_undefined, missing) {
            (Some(x), Some(y)) => Some(x.min(y)),
            (x, y) => x.or(y),
        };
        let mut before = k.zero();
        if low < tower.from {
            // The formulas of products and of sums in the body start with
            // the tower, and need not hold before.
            if !self.is_rational(body)? {
                return Ok(None);
            }
            let Some(inner) = inner.as_rational(f) else {
                return Ok(None);
            };
            for at in low..tower.from {
                before = k.add(&before, &crate::sequence::value_at(f, &inner, at)?)?;
            }
        }
        let adjoined = tower.sums().len();
        let sum = tower.adjoin_sum(&inner)?;
        if tower.sums().len() > adjoined {
            // The new sum is this one up to n - 1, less the first terms.
            let back = build::add(ctx, &[self.n, build::integer(ctx, -1 - beyond)?])?;
            let shifted = verin_rewriting::substitute(ctx, e, &[(self.n, back)])?;
            summand
                .sums
                .push(build::subtract(ctx, shifted, self.constant(&before)?)?);
        }
        let mut total = sum.add(f, &tower.rational(f.constant(&before)))?;
        let mut term = inner;
        for step in 0..=beyond {
            if step > 0 {
                term = tower.shift(&term)?;
            }
            total = total.add(f, &term)?;
        }
        Ok(Some(total))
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
