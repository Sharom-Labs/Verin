//! `factor`: a product of powers of polynomials over the rationals.
//!
//! The input is read as a fraction `c * p / q` (no common factors are
//! removed first) and `p` and `q` are factored separately; construction
//! then combines equal factors of the two and keeps a guard for each one
//! it cancels. Factors are primitive integer polynomials with positive
//! leading coefficients; the rational constant comes first.
//!
//! Polynomials are factored into irreducibles over the integers (and so
//! over the rationals, by Gauss's lemma): the polynomial core's
//! univariate factorizer in one variable, its Wang-style evaluation and
//! Hensel lifting in several. Both multiply back before returning.

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, Integer, NodeView, Rational, Value};
use verin_polynomials::FactorProgress;

use super::guarded_operation;
use crate::convert::{Generators, Mode, expanded_integer_sum, product, to_expression, to_fraction};
use crate::error::from_polynomial;
use crate::guards::removed_definedness;
use crate::ring::{
    IntegerPolynomial, integer_constant, integer_primitive_form, primitive_form, to_rational,
};

pub(crate) fn factor_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    guarded_operation(
        ctx,
        "factor",
        "factorization",
        arguments,
        |value, guards| factor(ctx, value, guards),
    )
}

fn factor(ctx: &Ctx<'_>, e: Expr, input_guards: &[Expr]) -> Result<(Expr, Vec<Expr>), Error> {
    let generators = Generators::of(ctx, &[e], Mode::Fraction)?;
    if ctx.run().limits().time_limit.is_none()
        && let Some(result) = factor_integer_product(ctx, &generators, e)?
    {
        return Ok((result, Vec::new()));
    }
    let expanded = expanded_integer_sum(ctx, &generators, e)?;
    let flat = expanded.is_some();
    let ((numerator_content, numerator), (denominator_content, denominator), nonzero) =
        if let Some(polynomial) = expanded {
            (
                integer_primitive_form(ctx, polynomial)?,
                (
                    Rational::ONE,
                    integer_constant(generators.count(), Integer::ONE),
                ),
                Vec::new(),
            )
        } else {
            let fraction = to_fraction(ctx, &generators, e)?;
            (
                primitive_form(ctx, &fraction.numerator)?,
                primitive_form(ctx, &fraction.denominator)?,
                fraction.nonzero,
            )
        };
    if numerator.is_zero() {
        // Zero wherever the input is defined.
        let mut removed = vec![denominator.clone()];
        for polynomial in &nonzero {
            removed.push(primitive_form(ctx, polynomial)?.1);
        }
        let one = integer_constant(generators.count(), Integer::ONE);
        let zero = ctx.integer(Integer::ZERO)?;
        let mut guards = removed_definedness(ctx, &generators, &removed, &one)?;
        guards.extend(verin_core_functions::generator_guards(
            ctx,
            &generators.expressions,
            &[zero],
        )?);
        return Ok((zero, guards));
    }
    let bounded = ctx.run().limits().time_limit.is_some();
    // The bounded path computes domain guards before starting the search, so
    // a published checkpoint cannot forget one on the interrupted path.
    let early_guards = if bounded {
        Some(fraction_guards(
            ctx,
            &generators,
            &nonzero,
            &numerator,
            &denominator,
        )?)
    } else {
        None
    };
    let (numerator_unit, numerator_factors, denominator_unit, denominator_factors) =
        if let Some(guards) = &early_guards {
            let pair = FactorPair {
                generators: &generators,
                numerator: &numerator,
                denominator: &denominator,
                numerator_content: &numerator_content,
                denominator_content: &denominator_content,
                input_guards,
                guards,
            };
            pair.factor(ctx)?
        } else {
            let (numerator_unit, numerator_factors) = factor_polynomial(ctx, &numerator)?;
            let (denominator_unit, denominator_factors) = factor_polynomial(ctx, &denominator)?;
            (
                numerator_unit,
                numerator_factors,
                denominator_unit,
                denominator_factors,
            )
        };
    let run = ctx.run();
    let scale = numerator_content
        .multiply(&Rational::from_integer(numerator_unit), run)?
        .divide(
            &denominator_content.multiply(&Rational::from_integer(denominator_unit), run)?,
            run,
        )?;
    if flat
        && scale == Rational::ONE
        && let [(factor, 1)] = numerator_factors.as_slice()
        && *factor == numerator
    {
        return Ok((e, Vec::new()));
    }
    let mut parts = Vec::with_capacity(numerator_factors.len() + denominator_factors.len() + 1);
    if scale != Rational::ONE {
        parts.push(ctx.rational(scale)?);
    }
    for (polynomial, multiplicity) in &numerator_factors {
        parts.push(factor_power(
            ctx,
            &generators,
            polynomial,
            i64::from(*multiplicity),
        )?);
    }
    for (polynomial, multiplicity) in &denominator_factors {
        parts.push(factor_power(
            ctx,
            &generators,
            polynomial,
            -i64::from(*multiplicity),
        )?);
    }
    let guards = match early_guards {
        Some(guards) => guards,
        None => fraction_guards(ctx, &generators, &nonzero, &numerator, &denominator)?,
    };
    Ok((product(ctx, &parts)?, guards))
}

/// The irreducible factors of a product are the union of those of its
/// factors. Use this only for flat integer polynomial sums: this proves
/// that nothing would go into the denominator or the removed guards.
/// The bounded path still uses the common fraction checkpoint machinery.
fn factor_integer_product(
    ctx: &Ctx<'_>,
    generators: &Generators,
    e: Expr,
) -> Result<Option<Expr>, Error> {
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(e)?
    else {
        return Ok(None);
    };
    if function != BuiltinFunction::Multiply.id() {
        return Ok(None);
    }
    let mut scale = Integer::ONE;
    let mut polynomials = Vec::with_capacity(arguments.len());
    for &argument in arguments {
        if let NodeView::Integer(value) = ctx.view(argument)? {
            scale = scale.multiply(value, ctx.run())?;
        } else if let Some(polynomial) = expanded_integer_sum(ctx, generators, argument)? {
            polynomials.push(polynomial);
        } else {
            return Ok(None);
        }
    }
    let mut parts = Vec::with_capacity(polynomials.len() + 1);
    for polynomial in &polynomials {
        let (unit, factors) = factor_polynomial(ctx, polynomial)?;
        scale = scale.multiply(&unit, ctx.run())?;
        for (factor, multiplicity) in &factors {
            parts.push(factor_power(
                ctx,
                generators,
                factor,
                i64::from(*multiplicity),
            )?);
        }
    }
    if scale != Integer::ONE {
        parts.push(ctx.integer(scale)?);
    }
    product(ctx, &parts).map(Some)
}

/// The conditions the factors do not show: the other polynomials that must
/// stay nonzero, and the domain of a generator that dropped out of both
/// polynomials, as `log(x)` does from `(log(x) + 1)**2 - log(x)**2 -
/// 2*log(x)`. A generator of either polynomial is in one of its factors.
fn fraction_guards(
    ctx: &Ctx<'_>,
    generators: &Generators,
    nonzero: &[verin_polynomials::MultivariateRationalPolynomial],
    numerator: &IntegerPolynomial,
    denominator: &IntegerPolynomial,
) -> Result<Vec<Expr>, Error> {
    let mut removed = Vec::with_capacity(nonzero.len());
    for polynomial in nonzero {
        removed.push(primitive_form(ctx, polynomial)?.1);
    }
    let mut guards = removed_definedness(ctx, generators, &removed, denominator)?;
    let mut present = vec![false; generators.count()];
    for (monomial, _) in numerator.terms().iter().chain(denominator.terms()) {
        for (present, &exponent) in present.iter_mut().zip(monomial.exponents()) {
            *present |= exponent > 0;
        }
    }
    if present.contains(&false) {
        let kept: Vec<Expr> = present
            .iter()
            .zip(&generators.expressions)
            .filter_map(|(&present, &generator)| present.then_some(generator))
            .collect();
        guards.extend(verin_core_functions::generator_guards(
            ctx,
            &generators.expressions,
            &kept,
        )?);
    }
    Ok(guards)
}

type Factors = Vec<(IntegerPolynomial, u32)>;
type Pair = (Integer, Factors, Integer, Factors);
type Progress = FactorProgress<IntegerPolynomial>;

struct FactorPair<'a> {
    generators: &'a Generators,
    numerator: &'a IntegerPolynomial,
    denominator: &'a IntegerPolynomial,
    numerator_content: &'a Rational,
    denominator_content: &'a Rational,
    input_guards: &'a [Expr],
    guards: &'a [Expr],
}

impl FactorPair<'_> {
    fn factor(&self, ctx: &Ctx<'_>) -> Result<Pair, Error> {
        let mut numerator = None;
        let mut denominator = None;
        let result = (|| {
            let (numerator_unit, numerator_factors) = factors_of(
                self.numerator
                    .factor_with_progress(ctx.run(), Some(&mut numerator))?,
            );
            let (denominator_unit, denominator_factors) = factors_of(
                self.denominator
                    .factor_with_progress(ctx.run(), Some(&mut denominator))?,
            );
            Ok((
                numerator_unit,
                numerator_factors,
                denominator_unit,
                denominator_factors,
            ))
        })();
        result.map_err(|error| {
            self.stopped(
                ctx,
                from_polynomial(error),
                numerator.as_ref(),
                denominator.as_ref(),
            )
        })
    }

    fn stopped(
        &self,
        ctx: &Ctx<'_>,
        error: Error,
        numerator: Option<&Progress>,
        denominator: Option<&Progress>,
    ) -> Error {
        if !numerator.is_some_and(earned) && !denominator.is_some_and(earned) {
            return error;
        }
        verin_incomplete::publish_parts(ctx, error, |ctx, reason| {
            let mut parts = vec![
                ctx.rational(
                    self.numerator_content
                        .divide(self.denominator_content, ctx.run())?,
                )?,
            ];
            let mut markers = Vec::new();
            for (polynomial, checkpoint, sign) in [
                (self.numerator, numerator, 1),
                (self.denominator, denominator, -1),
            ] {
                let mut add_marker = |parts: &mut Vec<Expr>, base, power| {
                    let unfinished = factor_power(ctx, self.generators, base, power)?;
                    let marker = verin_incomplete::build(ctx, reason, "factor", &[unfinished])?;
                    markers.push(marker);
                    parts.push(marker);
                    Ok::<_, Error>(())
                };
                let Some(checkpoint) = checkpoint else {
                    if polynomial.total_degree() == Some(0) {
                        parts.push(factor_power(ctx, self.generators, polynomial, sign)?);
                    } else {
                        add_marker(&mut parts, polynomial, sign)?;
                    }
                    continue;
                };
                let unit = ctx.integer(checkpoint.content.clone())?;
                parts.push(ctx.power(unit, ctx.integer(Integer::from_i64(sign))?)?);
                for layer in &checkpoint.layers {
                    let power = i64::try_from(layer.multiplicity).map_err(|_| {
                        from_polynomial(verin_polynomials::PolynomialError::ExponentOverflow)
                    })? * sign;
                    for factor in &layer.factors {
                        parts.push(factor_power(ctx, self.generators, factor, power)?);
                    }
                    for pending in &layer.pending {
                        add_marker(&mut parts, pending, power)?;
                    }
                }
            }
            let guards = [self.input_guards, self.guards].concat();
            let value = super::with_guards(ctx, product(ctx, &parts)?, &guards)?;
            Ok((value, markers))
        })
    }
}

fn earned(progress: &Progress) -> bool {
    progress.layers.len() > 1
        || progress
            .layers
            .iter()
            .any(|layer| !layer.factors.is_empty() || layer.pending.len() > 1)
}

fn factor_power(
    ctx: &Ctx<'_>,
    generators: &Generators,
    polynomial: &IntegerPolynomial,
    power: i64,
) -> Result<Expr, Error> {
    let base = to_expression(ctx, generators, &to_rational(ctx, polynomial)?)?;
    if power == 1 {
        return Ok(base);
    }
    ctx.power(base, ctx.integer(Integer::from_i64(power))?)
}

/// `(u, [(f, m), ...])` with `polynomial = u * Π f**m`: `u` an integer and
/// each `f` irreducible and primitive with a positive leading coefficient.
pub(crate) fn factor_polynomial(
    ctx: &Ctx<'_>,
    polynomial: &IntegerPolynomial,
) -> Result<(Integer, Vec<(IntegerPolynomial, u32)>), Error> {
    let factorization = polynomial.factor(ctx.run()).map_err(from_polynomial)?;
    Ok(factors_of(factorization))
}

fn factors_of(
    factorization: verin_polynomials::MultivariateIntegerFactorization,
) -> (Integer, Vec<(IntegerPolynomial, u32)>) {
    let factors = factorization
        .factors
        .into_iter()
        .map(|(factor, multiplicity)| (factor, u32::try_from(multiplicity).unwrap_or(u32::MAX)))
        .collect();
    (factorization.content, factors)
}
