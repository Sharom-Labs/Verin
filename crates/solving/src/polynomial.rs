//! Reading an expression as a polynomial in the unknowns, with
//! coefficients free of them (expressions in the parameters).

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, NodeView};

use crate::build::{self, builtin_arguments, mentions};

/// Terms `(exponents, coefficient)`, one per monomial, exponents in the
/// unknowns' order; no coefficient is the integer zero.
#[derive(Clone, Debug)]
pub(crate) struct Polynomial {
    pub(crate) terms: Vec<(Vec<u32>, Expr)>,
}

impl Polynomial {
    pub(crate) fn total_degree(&self) -> u32 {
        self.terms
            .iter()
            .map(|(exponents, _)| exponents.iter().sum())
            .max()
            .unwrap_or(0)
    }

    /// The unknowns (by index) the polynomial mentions.
    pub(crate) fn used(&self, count: usize) -> Vec<usize> {
        (0..count)
            .filter(|&index| self.terms.iter().any(|(e, _)| e[index] > 0))
            .collect()
    }

    /// The coefficient of the monomial with these exponents.
    pub(crate) fn coefficient(&self, ctx: &Ctx<'_>, exponents: &[u32]) -> Result<Expr, Error> {
        match self.terms.iter().find(|(e, _)| e == exponents) {
            Some((_, c)) => Ok(*c),
            None => build::integer(ctx, 0),
        }
    }

    /// The coefficients `c₀, c₁, …, c_d` in the one unknown at `index`
    /// (the polynomial must mention no other).
    pub(crate) fn univariate(&self, ctx: &Ctx<'_>, index: usize) -> Result<Vec<Expr>, Error> {
        let degree = self.terms.iter().map(|(e, _)| e[index]).max().unwrap_or(0) as usize;
        let mut coefficients = vec![build::integer(ctx, 0)?; degree + 1];
        for (exponents, coefficient) in &self.terms {
            coefficients[exponents[index] as usize] = *coefficient;
        }
        Ok(coefficients)
    }

    /// Whether every coefficient is a rational number.
    pub(crate) fn is_rational(&self, ctx: &Ctx<'_>) -> Result<bool, Error> {
        for (_, coefficient) in &self.terms {
            if build::rational_value(ctx, *coefficient)?.is_none() {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// `e` as a polynomial in `unknowns`, or `None` when it is not one.
pub(crate) fn read(ctx: &Ctx<'_>, e: Expr, unknowns: &[Expr]) -> Result<Option<Polynomial>, Error> {
    let count = unknowns.len();
    if !mentions(ctx, e, unknowns)? {
        let terms = if verin_algebra::zero::classify(ctx, e)? == verin_algebra::zero::Zero::Yes {
            Vec::new()
        } else {
            vec![(vec![0; count], e)]
        };
        return Ok(Some(Polynomial { terms }));
    }
    // Read a sum of monomials as it stands. Its coefficients are free of
    // the unknowns and may have exact identities in factored form.
    if let Some(polynomial) = walk(ctx, e, unknowns)? {
        return Ok(Some(polynomial));
    }
    let expanded = build::expand(ctx, e)?;
    if matches!(ctx.view(expanded)?, NodeView::Guarded { .. }) {
        // A polynomial value on a restricted domain is not a polynomial
        // equation on the whole domain. In particular, `expand` can cancel
        // reciprocals; let the rational solver retain and check their poles.
        return Ok(None);
    }
    walk(ctx, expanded, unknowns)
}

/// `None` when a factor mentioning an unknown is not a power of one, or
/// a monomial's total degree is out of range.
fn walk(ctx: &Ctx<'_>, e: Expr, unknowns: &[Expr]) -> Result<Option<Polynomial>, Error> {
    let count = unknowns.len();
    let terms = match builtin_arguments(ctx, e, BuiltinFunction::Add)? {
        Some(terms) => terms.to_vec(),
        None => vec![e],
    };
    let mut result: Vec<(Vec<u32>, Vec<Expr>)> = Vec::new();
    for term in terms {
        let factors = match builtin_arguments(ctx, term, BuiltinFunction::Multiply)? {
            Some(factors) => factors.to_vec(),
            None => vec![term],
        };
        let mut exponents = vec![0u32; count];
        let mut coefficient = Vec::new();
        for factor in factors {
            if let Some(index) = unknowns.iter().position(|&u| u == factor) {
                let Some(power) = exponents[index].checked_add(1) else {
                    return Ok(None);
                };
                exponents[index] = power;
                continue;
            }
            if let Some(&[base, exponent]) = builtin_arguments(ctx, factor, BuiltinFunction::Power)?
                && let Some(index) = unknowns.iter().position(|&u| u == base)
            {
                let power = match ctx.view(exponent)? {
                    NodeView::Integer(power) => power.to_i64(),
                    _ => None,
                };
                match power.and_then(|p| u32::try_from(p).ok()) {
                    Some(power) if power > 0 => {
                        let Some(power) = exponents[index].checked_add(power) else {
                            return Ok(None);
                        };
                        exponents[index] = power;
                        continue;
                    }
                    _ => return Ok(None),
                }
            }
            if mentions(ctx, factor, unknowns)? {
                return Ok(None);
            }
            coefficient.push(factor);
        }
        // Every total degree taken later fits its type.
        if exponents
            .iter()
            .try_fold(0u32, |sum, &e| sum.checked_add(e))
            .is_none()
        {
            return Ok(None);
        }
        let product = match coefficient.as_slice() {
            [] => build::integer(ctx, 1)?,
            [factor] => *factor,
            factors => build::multiply(ctx, factors)?,
        };
        match result.iter_mut().find(|(e, _)| *e == exponents) {
            Some((_, parts)) => parts.push(product),
            None => result.push((exponents, vec![product])),
        }
    }
    let mut polynomial = Polynomial { terms: Vec::new() };
    for (exponents, parts) in result {
        let coefficient = if parts.len() == 1 {
            parts[0]
        } else {
            build::add(ctx, &parts)?
        };
        let coefficient = verin_algebra::zero::normalize(ctx, coefficient)?;
        let coefficient = if parts.len() > 1 && !build::is_zero(ctx, coefficient)? {
            verin_algebra::zero::normalize(ctx, build::expand(ctx, coefficient)?)?
        } else {
            coefficient
        };
        if !build::is_zero(ctx, coefficient)? {
            polynomial.terms.push((exponents, coefficient));
        }
    }
    Ok(Some(polynomial))
}

/// The expression of a polynomial.
pub(crate) fn expression(ctx: &Ctx<'_>, p: &Polynomial, unknowns: &[Expr]) -> Result<Expr, Error> {
    let mut terms = Vec::with_capacity(p.terms.len());
    for (exponents, coefficient) in &p.terms {
        let mut factors = vec![*coefficient];
        for (index, &exponent) in exponents.iter().enumerate() {
            if exponent > 0 {
                let power = build::integer(ctx, i64::from(exponent))?;
                factors.push(ctx.power(unknowns[index], power)?);
            }
        }
        terms.push(build::multiply(ctx, &factors)?);
    }
    build::add(ctx, &terms)
}

/// Common fraction and any extra conditions (e.g. on poles moved upstairs).
pub(crate) struct Fraction {
    pub(crate) numerator: Expr,
    pub(crate) denominator: Expr,
    pub(crate) guards: Vec<Expr>,
}

pub(crate) fn fraction(ctx: &Ctx<'_>, e: Expr) -> Result<Fraction, Error> {
    let together = build::operation(ctx, "together", &[verin_kernel::Value::Expr(e)])?;
    let (together, guards) = match ctx.view(together)? {
        NodeView::Guarded { value, conditions } => (value, conditions.to_vec()),
        _ => (together, Vec::new()),
    };
    let factors = match builtin_arguments(ctx, together, BuiltinFunction::Multiply)? {
        Some(factors) => factors.to_vec(),
        None => vec![together],
    };
    let mut numerator = Vec::new();
    let mut denominator = Vec::new();
    for factor in factors {
        if let Some(&[base, exponent]) = builtin_arguments(ctx, factor, BuiltinFunction::Power)?
            && let NodeView::Integer(power) = ctx.view(exponent)?
            && power.is_negative()
        {
            let positive = ctx.integer(power.negate())?;
            denominator.push(ctx.power(base, positive)?);
        } else {
            numerator.push(factor);
        }
    }
    Ok(Fraction {
        numerator: build::multiply(ctx, &numerator)?,
        denominator: build::multiply(ctx, &denominator)?,
        guards,
    })
}
