//! Real denominators with a binomial factor `xⁿ + c` whose constant `c`
//! is not a number (`∫ 1/(a + b x³)`, and what a radical chart gives for
//! `∫ x^(5/3)/(a + b x)`). The logarithmic algorithm needs the roots of a
//! residue polynomial of degree `n` over the parameters there, which have
//! no form over them. A scaled coordinate removes the parameters instead:
//! where `c/κ > 0`, put `x = ρ s` with `ρ = (c/κ)^(1/n) > 0`; then
//! `xⁿ + c = (c/κ)(sⁿ + κ)`. The number `κ`, with the sign of `c`, is one
//! for which `sⁿ + κ` splits into linear and quadratic factors over the
//! rationals (`s³ ± 1`, `s⁴ − 1`, `s⁴ + 4 = (s² − 2s + 2)(s² + 2s + 2)`,
//! `s⁶ − 1`, `s⁶ + 27`, `s⁸ − 16`), so the residues are again of degree
//! one or two.
//!
//! In the scaled integrand `ρ` is an indeterminate with `ρⁿ` replaced by
//! `c/κ`, so it holds for every real positive `ρ` with that power, and the
//! answer at `s = x/ρ` is an antiderivative of the input. The answer is
//! split on the sign of `c`, and on the points where `c` or the leading
//! coefficient vanishes ([`crate::cases::split`]).

use verin_kernel::{BuiltinFunction as B, Error, Expr, Integer, Rational, SymbolOptions};
use verin_polynomials::{Monomial, MultivariateIntegerPolynomial};
use verin_rewriting::{is_complete, substitute_exact};

use crate::{
    build::{self, Expressible},
    cases::choose,
    dependence::Dependence,
    field::{Field, ParameterField, ParameterFraction as K, RationalField},
    operation::Integrator,
    polynomial::{self as poly, Polynomial},
    polynomial_error,
    reading::{self, Fraction},
};

/// `κ` for `xⁿ + c` with `c > 0` and with `c < 0`, where some `sⁿ + κ`
/// with that sign splits into linear and quadratic factors over ℚ.
fn kappa(n: usize, positive: bool) -> Option<i64> {
    match (n, positive) {
        (3, true) => Some(1),
        (3, false) | (4, false) | (6, false) => Some(-1),
        (4, true) => Some(4),
        (6, true) => Some(27),
        (8, false) => Some(-16),
        _ => None,
    }
}

/// The antiderivative of `e` (read as `f` over the `parameters`), or `None`
/// when its denominator has no such binomial factor or a part fails.
/// Several binomials (`(a + b x³)(c + d x³)`) are separated by partial
/// fractions over the parameters first, split on the conditions that
/// inverts.
pub(crate) fn integrate(
    i: &Integrator<'_, '_>,
    e: Expr,
    f: &Fraction,
    parameters: &[Expr],
    depth: u32,
) -> Result<Option<Expr>, Error> {
    let ctx = i.ctx;
    let k = ParameterField::new(ctx, parameters.len());
    let Some(binomials) = binomial_factors(&k, &f.denominator)? else {
        return Ok(None);
    };
    let builder = i.builder(parameters.to_vec())?;
    if !builder.real {
        return Ok(None);
    }
    let answer = if let [(n, c, _)] = binomials.as_slice() {
        let Some(generic) = single(i, &builder, e, *n, c, depth)? else {
            return Ok(None);
        };
        // Where the leading coefficient or `c` vanishes, or `c` is
        // undefined, the integrand is integrated again with a parameter
        // solved for.
        let lead = f.denominator.leading_coefficient(&k);
        let mut conditions = vec![lead.numerator, c.numerator.clone(), c.denominator.clone()];
        conditions.retain(|p| p.total_degree().unwrap_or(0) > 0);
        crate::cases::split(i, &builder, e, generic, &conditions, depth)?
    } else {
        let Some(answer) = separated(i, &builder, &k, e, f, &binomials, depth)? else {
            return Ok(None);
        };
        answer
    };
    if !is_complete(ctx, answer)? {
        return Ok(None);
    }
    let answer = i.with_derivative_guards(answer)?;
    if i.checked_candidate(e, answer)? {
        Ok(Some(answer))
    } else {
        Ok(None)
    }
}

/// `∫ e` for one binomial `xⁿ + c`, split on the sign of `c` (not zero).
fn single(
    i: &Integrator<'_, '_>,
    builder: &crate::build::Builder<'_, '_>,
    e: Expr,
    n: usize,
    c: &K,
    depth: u32,
) -> Result<Option<Expr>, Error> {
    let ctx = i.ctx;
    let k = ParameterField::new(ctx, builder.parameters.len());
    let zero = builder.integer(0)?;
    let c_expression = k.expression(builder, c)?;
    let decided = |positive: bool| {
        let relation = if positive { B::Greater } else { B::Less };
        let condition = ctx.construct_builtin(relation, &[c_expression, zero])?;
        verin_rewriting::decide_condition(ctx, condition)
            .map(|decision| decision.where_defined(crate::DOMAIN_IS_ATTACHED))
    };
    let mut branches = [None, None];
    for (slot, positive) in [(0, true), (1, false)] {
        if decided(positive)? == verin_kernel::Truth::False {
            continue;
        }
        let Some(kappa) = kappa(n, positive) else {
            return Ok(None);
        };
        let Some(value) = scaled(i, e, n, c_expression, kappa, depth)? else {
            return Ok(None);
        };
        branches[slot] = Some(value);
    }
    let positive = ctx.construct_builtin(B::Greater, &[c_expression, zero])?;
    Ok(Some(match branches {
        [Some(yes), Some(no)] => choose(ctx, positive, || Ok(yes), || Ok(no))?,
        [Some(only), None] | [None, Some(only)] => only,
        [None, None] => return Ok(None),
    }))
}

/// Partial fractions: `f = Σ Aⱼ/Bⱼ^mⱼ + A/E`, one part per binomial power
/// and one for the other factors `E`, each integrated on its own.
fn separated(
    i: &Integrator<'_, '_>,
    builder: &crate::build::Builder<'_, '_>,
    k: &ParameterField<'_, '_>,
    e: Expr,
    f: &Fraction,
    binomials: &[BinomialFactor],
    depth: u32,
) -> Result<Option<Expr>, Error> {
    let ctx = i.ctx;
    let x = i.variable;
    k.recording.set(true);
    let lead = f.denominator.leading_coefficient(k);
    let inverse = k.inverse(&lead)?;
    let numerator = poly::scale(k, &f.numerator, &inverse)?;
    let denominator = poly::monic(k, &f.denominator)?;
    let mut rest = denominator.clone();
    for (_, _, power) in binomials {
        rest = poly::divide_with_remainder(k, &rest, power)?.0;
    }
    let mut parts = Vec::with_capacity(binomials.len() + 1);
    let mut remaining = numerator.clone();
    for (_, _, power) in binomials {
        let cofactor = poly::divide_with_remainder(k, &denominator, power)?.0;
        let ((s, _), g) = poly::extended_gcd(k, &cofactor, power)?;
        if g.degree_or_zero() != 0 {
            return Ok(None);
        }
        let product = poly::multiply(k, &numerator, &s)?;
        let a = poly::divide_with_remainder(k, &product, power)?.1;
        remaining = poly::subtract(k, &remaining, &poly::multiply(k, &a, &cofactor)?)?;
        parts.push((a, power.clone()));
    }
    // What is left is `A · Π Bⱼ^mⱼ`, exactly.
    let mut product = Polynomial::constant(k, k.one());
    for (_, _, power) in binomials {
        product = poly::multiply(k, &product, power)?;
    }
    let (a, remainder) = poly::divide_with_remainder(k, &remaining, &product)?;
    if !remainder.is_zero() {
        return Err(crate::internal("partial fractions left a remainder"));
    }
    k.recording.set(false);
    let conditions = k.conditions.borrow().clone();
    parts.push((a, rest));
    let mut terms = Vec::with_capacity(parts.len());
    for (a, d) in parts {
        if a.is_zero() {
            continue;
        }
        let part = builder.divide(
            build::polynomial(k, builder, &a, x)?,
            build::polynomial(k, builder, &d, x)?,
        )?;
        let fraction = Fraction {
            numerator: a,
            denominator: d,
        };
        let field = ParameterField::new(ctx, builder.parameters.len());
        let value = match binomial_factors(&field, &fraction.denominator)? {
            Some(found) => match found.as_slice() {
                [(n, c, _)] => single(i, builder, part, *n, c, depth)?.map(|generic| {
                    let mut conditions = vec![c.numerator.clone(), c.denominator.clone()];
                    conditions.retain(|p| p.total_degree().unwrap_or(0) > 0);
                    crate::cases::split(i, builder, part, generic, &conditions, depth)
                }),
                _ => None,
            }
            .transpose()?,
            None => {
                i.rational_generic(part, &field, &fraction, builder.parameters.clone(), depth)?
            }
        };
        match value {
            Some(value) if is_complete(ctx, value)? => terms.push(value),
            _ => return Ok(None),
        }
    }
    let generic = builder.add(&terms)?;
    crate::cases::split(i, builder, e, generic, &conditions, depth).map(Some)
}

/// A binomial factor `xⁿ + c` as `(n, c, (xⁿ + c)ᵐ)`, with its power `m`
/// in the denominator.
type BinomialFactor = (usize, K, Polynomial<K>);

/// The distinct binomials `xⁿ + c` (`n ≥ 3`, `c` not zero) among the monic
/// irreducible factors of `d`, each with its power in `d`, when every other
/// factor has degree at most two; `None` when there is none, or the only
/// one is already in its scaled form.
fn binomial_factors(
    k: &ParameterField<'_, '_>,
    d: &Polynomial<K>,
) -> Result<Option<Vec<BinomialFactor>>, Error> {
    if d.degree_or_zero() < 3 {
        return Ok(None);
    }
    let mut found: Vec<BinomialFactor> = Vec::new();
    for (index, part) in poly::square_free(k, d)?.into_iter().enumerate() {
        if part.degree_or_zero() <= 2 {
            continue;
        }
        for factor in k.factor_over_integers(&part)? {
            let degree = factor.degree_or_zero();
            if degree <= 2 {
                continue;
            }
            let c = factor.coefficient(k, 0);
            let binomial =
                !k.is_zero(&c) && (1..degree).all(|power| k.is_zero(&factor.coefficient(k, power)));
            if !binomial || found.len() == 3 {
                return Ok(None);
            }
            let power = poly::power(k, &factor, index as u32 + 1)?;
            found.push((degree, c, power));
        }
    }
    // Already in its scaled form: nothing to gain.
    if let [(n, c, _)] = found.as_slice()
        && let Some(value) = k.as_rational(c)
        && kappa(*n, value.signum() > 0)
            .is_some_and(|kappa| value == Rational::from_integer(Integer::from_i64(kappa)))
    {
        return Ok(None);
    }
    Ok((!found.is_empty()).then_some(found))
}

/// `∫ e` where `c/κ > 0`, through `x = ρ s`.
fn scaled(
    i: &Integrator<'_, '_>,
    e: Expr,
    n: usize,
    c: Expr,
    kappa: i64,
    depth: u32,
) -> Result<Option<Expr>, Error> {
    let ctx = i.ctx;
    let x = i.variable;
    let rho = scale_symbol(i, e)?;
    let builder = i.builder(Vec::new())?;
    let power_expression = builder.divide(c, builder.integer(kappa)?)?;
    let scaled_x = ctx.multiply(rho, x)?;
    let body = ctx.multiply(substitute_exact(ctx, e, &[(x, scaled_x)])?, rho)?;
    let mut dependence = Dependence::new(x);
    let Some(parameters) = reading::parameters(ctx, &mut dependence, body)? else {
        return Ok(None);
    };
    let Ok(index) = parameters.binary_search_by(|p| ctx.compare(*p, rho)) else {
        return Ok(None);
    };
    let field = ParameterField::new(ctx, parameters.len());
    let read = reading::read(&field, &dependence, &parameters, body)?;
    let power = reading::read(&field, &dependence, &parameters, power_expression)?;
    if power.numerator.degree_or_zero() != 0 || power.denominator.degree_or_zero() != 0 {
        return Ok(None);
    }
    let power = field.divide(
        &power.numerator.coefficient(&field, 0),
        &power.denominator.coefficient(&field, 0),
    )?;
    let reduce = |p: &Polynomial<K>| -> Result<Polynomial<K>, Error> {
        let mut coefficients = Vec::with_capacity(p.coefficients().len());
        for coefficient in p.coefficients() {
            coefficients.push(reduce_power(&field, coefficient, index, n, &power)?);
        }
        Ok(Polynomial::new(&field, coefficients))
    };
    let fraction = Fraction {
        numerator: reduce(&read.numerator)?,
        denominator: reduce(&read.denominator)?,
    };
    let inner = i.builder(parameters.clone())?;
    let integrand = inner.divide(
        build::polynomial(&field, &inner, &fraction.numerator, x)?,
        build::polynomial(&field, &inner, &fraction.denominator, x)?,
    )?;
    // The scaled denominator is `λ (sⁿ + κ)^m` times the other factors at
    // `ρ s`; its leading coefficient vanishes only where the input's
    // leading coefficient or `c` does, which the caller splits on.
    let primitive = match numeric_denominator(i, &inner, &fraction)? {
        Some(primitive) => Some(primitive),
        None => i.rational_generic(integrand, &field, &fraction, parameters, depth)?,
    };
    let Some(primitive) = primitive else {
        return Ok(None);
    };
    if !is_complete(ctx, primitive)? {
        return Ok(None);
    }
    let exponent = Rational::new(Integer::ONE, Integer::from_i64(n as i64), ctx.run())?;
    let root = ctx.power(power_expression, builder.rational(&exponent)?)?;
    let back = builder.divide(x, rho)?;
    let primitive = substitute_exact(ctx, primitive, &[(x, back)])?;
    substitute_exact(ctx, primitive, &[(rho, root)]).map(Some)
}

/// `∫ f` when its denominator is `λ d` with `d` over ℚ and `λ` free of
/// `x`: by linearity in the parameters. The numerator over `λ` is
/// `Σ (mₖ/qₖ) Pₖ(x)` for monomials `mₖ` of the parameters, polynomials `qₖ`
/// of them, and `Pₖ` over ℚ, so `∫ f = Σ (mₖ/qₖ) ∫ Pₖ/d`, each integral
/// over ℚ. Nothing is divided by a parameter except `λ`, so the answer
/// holds wherever `λ ≠ 0` (the caller's condition), where the logarithmic
/// algorithm over the parameters needs conditions on the numerator's
/// coefficients (`∫ (u + v x)/(x³ + 1)`). `None` when the denominator is
/// not of that form or a part has no form.
pub(crate) fn numeric_denominator(
    i: &Integrator<'_, '_>,
    builder: &crate::build::Builder<'_, '_>,
    f: &Fraction,
) -> Result<Option<Expr>, Error> {
    const MOST_PARTS: usize = 32;
    let ctx = i.ctx;
    let k = ParameterField::new(ctx, builder.parameters.len());
    if f.denominator.degree_or_zero() == 0 {
        return Ok(None);
    }
    let inverse = k.inverse(&f.denominator.leading_coefficient(&k))?;
    let mut d = Vec::with_capacity(f.denominator.coefficients().len());
    for c in f.denominator.coefficients() {
        match k.as_rational(&k.multiply(c, &inverse)?) {
            Some(value) => d.push(value),
            None => return Ok(None),
        }
    }
    let rationals = RationalField { ctx };
    let d = Polynomial::new(&rationals, d);
    // The parts `(mₖ, qₖ, Pₖ)`, `Pₖ` by its coefficients.
    let mut parts: Vec<(Monomial, MultivariateIntegerPolynomial, Vec<Rational>)> = Vec::new();
    for (power, c) in f.numerator.coefficients().iter().enumerate() {
        let c = k.multiply(c, &inverse)?;
        for (monomial, value) in c.numerator.terms() {
            let index = match parts
                .iter()
                .position(|(m, q, _)| m == monomial && *q == c.denominator)
            {
                Some(index) => index,
                None if parts.len() < MOST_PARTS => {
                    parts.push((monomial.clone(), c.denominator.clone(), Vec::new()));
                    parts.len() - 1
                }
                None => return Ok(None),
            };
            let coefficients = &mut parts[index].2;
            if coefficients.len() <= power {
                coefficients.resize(power + 1, rationals.zero());
            }
            coefficients[power] = Rational::from_integer(value.clone());
        }
    }
    let plain = i.builder(Vec::new())?;
    let mut terms = Vec::with_capacity(parts.len());
    for (monomial, denominator, coefficients) in parts {
        let numerator = Polynomial::new(&rationals, coefficients);
        let result = crate::rational::integrate(&rationals, &numerator, &d)?;
        let Some(value) = build::antiderivative(&rationals, &plain, &result)? else {
            return Ok(None);
        };
        let monomial = MultivariateIntegerPolynomial::new(
            denominator.variable_count(),
            denominator.order(),
            vec![(monomial, Integer::ONE)],
        )
        .map_err(polynomial_error)?;
        let coefficient = k.polynomial_fraction(monomial, denominator)?;
        terms.push(builder.multiply(&[k.expression(builder, &coefficient)?, value])?);
    }
    builder.add(&terms).map(Some)
}

/// A positive symbol for `ρ` that `e` does not mention (a scaled integrand
/// can be scaled again in a case branch).
fn scale_symbol(i: &Integrator<'_, '_>, e: Expr) -> Result<Expr, Error> {
    let ctx = i.ctx;
    let positive = ctx.construct(
        ctx.registry()
            .function("PositiveReals")
            .ok_or_else(|| crate::internal("the positive reals are not registered"))?,
        &[],
    )?;
    for index in 0..8 {
        let rho = ctx.fresh_symbol(
            u32::MAX - 140 - index,
            SymbolOptions {
                domain: Some(positive),
                ..Default::default()
            },
        )?;
        if !Dependence::new(rho).mentions(ctx, e)? {
            return Ok(rho);
        }
    }
    Err(crate::internal("no unused scale symbol"))
}

/// `a` with every `ρᵐ` (`ρ` the parameter at `index`, `m ≥ n`) written as
/// `ρ^(m mod n) (ρⁿ)^(m div n)`, `ρⁿ = power`.
fn reduce_power(
    k: &ParameterField<'_, '_>,
    a: &K,
    index: usize,
    n: usize,
    power: &K,
) -> Result<K, Error> {
    let high = a
        .numerator
        .terms()
        .iter()
        .any(|(monomial, _)| monomial.exponents()[index] as usize >= n);
    if !high {
        return Ok(a.clone());
    }
    let count = k.count;
    let order = a.numerator.order();
    let one = MultivariateIntegerPolynomial::constant(count, order, Integer::ONE);
    let mut sum = k.zero();
    for (monomial, value) in a.numerator.terms() {
        let mut exponents = monomial.exponents().to_vec();
        let whole = exponents[index] as usize / n;
        exponents[index] %= n as u32;
        let term = MultivariateIntegerPolynomial::new(
            count,
            order,
            vec![(Monomial::new(exponents), value.clone())],
        )
        .map_err(polynomial_error)?;
        let mut term = k.polynomial_fraction(term, one.clone())?;
        for _ in 0..whole {
            term = k.multiply(&term, power)?;
        }
        sum = k.add(&sum, &term)?;
    }
    let denominator = k.polynomial_fraction(a.denominator.clone(), one)?;
    k.divide(&sum, &denominator)
}
