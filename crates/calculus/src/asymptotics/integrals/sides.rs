//! The minimum of the phase, and the integrand on each side of it, with the
//! hypotheses of the theorem decided by Sturm's theorem.

use verin_kernel::{Ctx, Error, Expr, Integer, Rational};
use verin_polynomials::IntegerPolynomial;

use super::ParameterIntegral;
use super::reading::Integrand;
use super::series;
use crate::asymptotics::constants;
use crate::multivariable_limit::polynomial::{Polynomial, Refusal, whole};

/// One side of the minimum, in `s = direction·(t - t₀) ≥ 0`.
pub(super) struct Side {
    pub(super) direction: i64,
    /// `m`.
    pub(super) order: u32,
    /// `r(0) > 0`.
    pub(super) scale: Rational,
    /// `α > -1`.
    pub(super) singular: Rational,
    /// The product of the values `bᵢ(0)^eᵢ`, a positive constant.
    pub(super) factor: Expr,
    /// `r`.
    phase: Polynomial,
    numerator: Polynomial,
    denominator: Polynomial,
    /// Powers of polynomials that are positive at `s = 0`.
    powers: Vec<(Polynomial, Rational)>,
}

fn from_polynomial_error(error: verin_polynomials::PolynomialError) -> Refusal {
    match error {
        verin_polynomials::PolynomialError::Interrupted(interrupt) => interrupt.into(),
        _ => Refusal::Unsupported("a polynomial computation is undecided"),
    }
}

fn arithmetic(error: impl Into<Error>) -> Refusal {
    Refusal::Error(error.into())
}

/// `polynomial(t₀ + direction·s)`.
pub(super) fn local(
    ctx: &Ctx<'_>,
    polynomial: &Polynomial,
    minimum: &Rational,
    direction: i64,
) -> Result<Polynomial, Refusal> {
    let value = Polynomial::constant(1, minimum.clone())
        .add(&Polynomial::term(vec![1], whole(direction)), ctx)?;
    polynomial.substitute(&[value], ctx)
}

/// The coefficients from the constant term up.
fn coefficients(polynomial: &Polynomial) -> Vec<Rational> {
    let degree = polynomial
        .terms
        .last_key_value()
        .map_or(0, |(exponents, _)| exponents[0] as usize);
    let mut result = vec![Rational::ZERO; degree + 1];
    for (exponents, value) in &polynomial.terms {
        result[exponents[0] as usize] = value.clone();
    }
    result
}

/// A positive multiple with integer coefficients.
fn integral_multiple(
    ctx: &Ctx<'_>,
    coefficients: &[Rational],
) -> Result<IntegerPolynomial, Refusal> {
    let run = ctx.run();
    let mut common = Integer::ONE;
    for value in coefficients {
        let divisor = common.gcd(value.denominator(), run)?;
        let part = Rational::new(value.denominator().clone(), divisor, run).map_err(arithmetic)?;
        common = common.multiply(part.numerator(), run)?;
    }
    let common = Rational::from_integer(common);
    let mut integers = Vec::with_capacity(coefficients.len());
    for value in coefficients {
        integers.push(value.multiply(&common, run)?.numerator().clone());
    }
    Ok(IntegerPolynomial::new(integers))
}

fn value_at(ctx: &Ctx<'_>, coefficients: &[Rational], at: &Rational) -> Result<Rational, Refusal> {
    let mut value = Rational::ZERO;
    for c in coefficients.iter().rev() {
        value = value.multiply(at, ctx.run())?.add(c, ctx.run())?;
    }
    Ok(value)
}

/// The multiplicity of a zero at the far end `length`, when `polynomial` is
/// positive on `[0, length)`; `None` when it is not.
fn positive_before(
    ctx: &Ctx<'_>,
    polynomial: &Polynomial,
    length: Option<&Rational>,
) -> Result<Option<u32>, Refusal> {
    let run = ctx.run();
    let mut c = coefficients(polynomial);
    if c[0].signum() <= 0 {
        return Ok(None);
    }
    let mut multiplicity = 0;
    if let Some(length) = length {
        while c.len() > 1 && value_at(ctx, &c, length)?.is_zero() {
            // Division by (s - length), from the top down.
            let mut quotient = vec![Rational::ZERO; c.len() - 1];
            let mut carry = Rational::ZERO;
            for index in (1..c.len()).rev() {
                carry = carry.multiply(length, run)?.add(&c[index], run)?;
                quotient[index - 1] = carry.clone();
            }
            c = quotient;
            multiplicity += 1;
        }
    }
    // No root in (0, length), and none at the ends by now.
    let zero = Rational::ZERO;
    let count = integral_multiple(ctx, &c)?
        .real_root_count(Some(&zero), length, run)
        .map_err(from_polynomial_error)?;
    Ok((count == Some(0)).then_some(multiplicity))
}

/// The smallest value of the phase, if it is taken at one rational point
/// only, and the sides of that point.
pub(super) fn minimum(
    ctx: &Ctx<'_>,
    integral: &ParameterIntegral,
    integrand: &Integrand,
) -> Result<(Rational, Vec<Side>), Refusal> {
    let mut candidates: Vec<Rational> = [&integral.from, &integral.to]
        .into_iter()
        .flatten()
        .cloned()
        .collect();
    // The rational zeros of p′.
    let run = ctx.run();
    let mut slope = Vec::new();
    for (power, c) in coefficients(&integrand.phase).iter().enumerate().skip(1) {
        slope.push(c.multiply(&whole(power as i64), run)?);
    }
    let slope = integral_multiple(ctx, &slope)?;
    if slope.degree().unwrap_or(0) > 0 {
        let factored = slope.factor(run).map_err(from_polynomial_error)?;
        for (factor, _) in &factored.factors {
            if factor.degree() == Some(1) {
                let root =
                    Rational::new(factor.coefficient(0).negate(), factor.coefficient(1), run)
                        .map_err(arithmetic)?;
                let inside = integral.from.as_ref().is_none_or(|from| root > *from)
                    && integral.to.as_ref().is_none_or(|to| root < *to);
                if inside {
                    candidates.push(root);
                }
            }
        }
    }
    let mut refused = None;
    for candidate in candidates {
        match at(ctx, integral, integrand, &candidate) {
            Ok(Some(sides)) => return Ok((candidate, sides)),
            Ok(None) => {}
            // The minimum, but not a good one.
            Err(Refusal::Unsupported(reason)) => refused = Some(reason),
            Err(error) => return Err(error),
        }
    }
    Err(Refusal::Unsupported(refused.unwrap_or(
        "the exponent is not largest at a single rational point",
    )))
}

/// The sides of `minimum`; `None` when the phase is not smallest there and
/// there only.
pub(super) fn at(
    ctx: &Ctx<'_>,
    integral: &ParameterIntegral,
    integrand: &Integrand,
    minimum: &Rational,
) -> Result<Option<Vec<Side>>, Refusal> {
    let run = ctx.run();
    let mut lengths = Vec::with_capacity(2);
    for (direction, end) in [(1, &integral.to), (-1, &integral.from)] {
        let length = match end {
            Some(end) => {
                let length = end
                    .subtract(minimum, run)?
                    .multiply(&whole(direction), run)?;
                match length.signum() {
                    0 => continue,
                    1 => Some(length),
                    _ => return Ok(None),
                }
            }
            None => None,
        };
        lengths.push((direction, length));
    }
    // The phase on all sides first: only then is this the minimum.
    let mut phases = Vec::with_capacity(lengths.len());
    for (direction, length) in &lengths {
        let phase = local(ctx, &integrand.phase, minimum, *direction)?;
        let value = Polynomial::constant(1, phase.at_zero().negate());
        let above = phase.add(&value, ctx)?;
        let Some((lowest, _)) = above.terms.first_key_value() else {
            return Err(Refusal::Unsupported("the exponent is constant"));
        };
        let order = lowest[0];
        let mut divided = Polynomial::zero(1);
        for (exponents, c) in &above.terms {
            divided.terms.insert(vec![exponents[0] - order], c.clone());
        }
        // Positive also at a finite far end, or the minimum is taken twice.
        if positive_before(ctx, &divided, length.as_ref())? != Some(0) {
            return Ok(None);
        }
        phases.push((order, divided));
    }
    let mut sides = Vec::with_capacity(lengths.len());
    for ((direction, length), (order, phase)) in lengths.into_iter().zip(phases) {
        sides.push(side(
            ctx,
            integrand,
            minimum,
            direction,
            length.as_ref(),
            order,
            phase,
        )?);
    }
    Ok(Some(sides))
}

fn side(
    ctx: &Ctx<'_>,
    integrand: &Integrand,
    minimum: &Rational,
    direction: i64,
    length: Option<&Rational>,
    order: u32,
    phase: Polynomial,
) -> Result<Side, Refusal> {
    let run = ctx.run();
    let numerator = local(ctx, &integrand.quotient.numerator, minimum, direction)?;
    let denominator = local(ctx, &integrand.quotient.denominator, minimum, direction)?;
    // A pole anywhere on the closed side is refused.
    let sign = whole(i64::from(denominator.at_zero().signum()));
    if positive_before(ctx, &denominator.scale(&sign, ctx)?, length)? != Some(0) {
        return Err(Refusal::Unsupported(
            "the integrand has a pole on the interval",
        ));
    }
    let mut singular = Rational::ZERO;
    // The exponent of (length - s) at the far end, from all powers together.
    let mut far = Rational::ZERO;
    let mut factors = Vec::new();
    let mut powers = Vec::new();
    for (base, exponent) in &integrand.powers {
        let base = local(ctx, base, minimum, direction)?;
        // c·s, with the branch point at the minimum itself.
        if base.terms.len() == 1
            && let Some((exponents, c)) = base.terms.first_key_value()
            && exponents[0] == 1
            && c.signum() > 0
        {
            singular = singular.add(exponent, run)?;
            factors.push(constants::power(ctx, ctx.rational(c.clone())?, exponent)?);
            continue;
        }
        let Some(multiplicity) = positive_before(ctx, &base, length)? else {
            return Err(Refusal::Unsupported(
                "a fractional power whose base is not positive on the interval",
            ));
        };
        // Near the far end the factor is like (length - s)^(exponent·k).
        far = far.add(
            &exponent.multiply(&whole(i64::from(multiplicity)), run)?,
            run,
        )?;
        let value = base.at_zero();
        factors.push(constants::power(
            ctx,
            ctx.rational(value.clone())?,
            exponent,
        )?);
        let inverse = value.reciprocal().map_err(arithmetic)?;
        powers.push((base.scale(&inverse, ctx)?, exponent.clone()));
    }
    if far <= whole(-1) {
        return Err(Refusal::Unsupported(
            "a power that is not integrable at an end",
        ));
    }
    if singular <= whole(-1) {
        return Err(Refusal::Unsupported(
            "a power that is not integrable at the minimum",
        ));
    }
    Ok(Side {
        direction,
        order,
        scale: phase.at_zero(),
        singular,
        factor: constants::multiply(ctx, &factors)?,
        phase,
        numerator,
        denominator,
        powers,
    })
}

impl Side {
    /// `eₖ = (k + α + 1)/m`.
    pub(super) fn exponent(&self, ctx: &Ctx<'_>, k: usize) -> Result<Rational, Refusal> {
        whole(k as i64 + 1)
            .add(&self.singular, ctx.run())?
            .divide(&whole(i64::from(self.order)), ctx.run())
            .map_err(arithmetic)
    }

    /// `r/r(0)`.
    pub(super) fn phase_series(
        &self,
        ctx: &Ctx<'_>,
        length: usize,
    ) -> Result<Vec<Rational>, Refusal> {
        let inverse = self.scale.reciprocal().map_err(arithmetic)?;
        let mut series = coefficients(&self.phase.scale(&inverse, ctx)?);
        series.resize(length, Rational::ZERO);
        Ok(series)
    }

    /// `a(s)` without the constant [`Side::factor`].
    pub(super) fn amplitude_series(
        &self,
        ctx: &Ctx<'_>,
        length: usize,
    ) -> Result<Vec<Rational>, Refusal> {
        let mut series = series::quotient(
            ctx,
            &coefficients(&self.numerator),
            &coefficients(&self.denominator),
            length,
        )?;
        for (base, exponent) in &self.powers {
            let power = series::power(ctx, &coefficients(base), exponent, length)?;
            series = series::product(ctx, &series, &power, length)?;
        }
        Ok(series)
    }

    /// `cₖ` for `k < length`.
    pub(super) fn coefficients(
        &self,
        ctx: &Ctx<'_>,
        length: usize,
    ) -> Result<Vec<Rational>, Refusal> {
        let run = ctx.run();
        let phase = self.phase_series(ctx, length)?;
        let amplitude = self.amplitude_series(ctx, length)?;
        let mut result = Vec::with_capacity(length);
        for k in 0..length {
            let exponent = self.exponent(ctx, k)?.negate();
            let twist = series::power(ctx, &phase, &exponent, k + 1)?;
            let mut total = Rational::ZERO;
            for index in 0..=k {
                total = total.add(&amplitude[index].multiply(&twist[k - index], run)?, run)?;
            }
            result.push(total);
        }
        Ok(result)
    }
}
