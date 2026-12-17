//! Wang's leading-coefficient distribution (Wang 1978; Geddes, Czapor, and
//! Labahn, section 6.8): instead of giving every factor the whole leading
//! coefficient `L` (in `x`) and lifting `L^(r-1) F`, factor `L = c * Π
//! l_i^(k_i)` and give each univariate image factor the `l_i` whose values
//! divide its leading coefficient.
//!
//! That reading is unambiguous when each value `l_i(a)` has a prime factor
//! that divides neither `c` times the image's content nor any other value
//! (Wang's test, [`values`]). The distributed leading coefficients must
//! multiply to the target's; anything else is refused and the caller lifts
//! with the whole `L` instead. The lifted factors are still checked by
//! multiplying back, so a wrong distribution costs time, never correctness.

use cedar_arithmetic::Integer;
use cedar_execution::Run;

use super::wang::evaluate_others;
use crate::multivariate::square_free::coefficients_in;
use crate::multivariate::variables::scale;
use crate::{IntegerPolynomial, MultivariateIntegerPolynomial, PolynomialError};

/// The factored leading coefficient `L = ±content * Π factor^multiplicity`.
pub(super) struct LeadingFactors {
    /// The absolute value of `L`'s integer content.
    content: Integer,
    factors: Vec<(MultivariateIntegerPolynomial, usize)>,
}

/// A lifting problem with distributed leading coefficients.
pub(super) struct Distribution {
    pub(super) target: MultivariateIntegerPolynomial,
    pub(super) starts: Vec<IntegerPolynomial>,
    pub(super) leads: Vec<MultivariateIntegerPolynomial>,
    /// The target's leading coefficient at the point.
    pub(super) lead_value: Integer,
}

/// `L` factored, or `None` when it is an integer (nothing to distribute).
pub(super) fn leading_factors(
    lead: &MultivariateIntegerPolynomial,
    run: &Run,
) -> Result<Option<LeadingFactors>, PolynomialError> {
    if lead.total_degree().unwrap_or(0) == 0 {
        return Ok(None);
    }
    let factorization = lead.factor(run)?;
    Ok(Some(LeadingFactors {
        content: factorization.content.abs(),
        factors: factorization.factors,
    }))
}

/// The values `l_i(point)` when they pass Wang's test against
/// `image_content` (the univariate image's content), else `None`.
pub(super) fn values(
    leading: &LeadingFactors,
    point: &[Integer],
    image_content: &Integer,
    run: &Run,
) -> Result<Option<Vec<Integer>>, PolynomialError> {
    let mut values = Vec::with_capacity(leading.factors.len());
    let mut kept = vec![image_content.multiply(&leading.content, run)?.abs()];
    for (factor, _) in &leading.factors {
        run.check()?;
        let value = evaluate_others(factor, point, run)?.coefficient(0);
        if value.is_zero() {
            return Ok(None);
        }
        // Strip every prime the value shares with what came before.
        let mut rest = value.abs();
        let mut index = kept.len();
        while index > 0 {
            index -= 1;
            let mut common = kept[index].clone();
            while common != Integer::ONE {
                common = common.gcd(&rest, run)?;
                rest = rest.divide_floor(&common, run)?.0;
            }
        }
        if rest == Integer::ONE {
            return Ok(None);
        }
        kept.push(rest);
        values.push(value);
    }
    Ok(Some(values))
}

/// Distributes the factors of `lead` (the leading coefficient of
/// `polynomial` in `x`) to `image_factors`, the factors of the image at
/// `point` with content `image_content`. `None` when some factor of `L`
/// goes nowhere or the leading coefficients do not multiply back.
pub(super) fn distribute(
    polynomial: &MultivariateIntegerPolynomial,
    leading: &LeadingFactors,
    values: &[Integer],
    point: &[Integer],
    image_factors: &[IntegerPolynomial],
    image_content: &Integer,
    run: &Run,
) -> Result<Option<Distribution>, PolynomialError> {
    let count = polynomial.variable_count();
    let order = polynomial.order();
    let one = MultivariateIntegerPolynomial::constant(count, order, Integer::ONE);
    let mut used = vec![false; values.len()];
    let mut leads = Vec::with_capacity(image_factors.len());
    for factor in image_factors {
        run.check()?;
        let mut lead = one.clone();
        let mut rest = factor.leading_coefficient().multiply(image_content, run)?;
        let mut index = values.len();
        while index > 0 {
            index -= 1;
            let mut power = 0;
            loop {
                let (quotient, remainder) = rest.divide_floor(&values[index], run)?;
                if !remainder.is_zero() {
                    break;
                }
                rest = quotient;
                power += 1;
            }
            if power > 0 {
                let factor = &leading.factors[index].0;
                let mut step = 0;
                while step < power {
                    lead = lead.multiply(factor, run)?;
                    step += 1;
                }
                used[index] = true;
            }
        }
        leads.push(lead);
    }
    if used.contains(&false) {
        return Ok(None);
    }
    // Scale each pair so the lead's value is the start's leading coefficient.
    let mut content = image_content.clone();
    let mut starts = Vec::with_capacity(image_factors.len());
    let mut index = 0;
    while index < image_factors.len() {
        let value = evaluate_others(&leads[index], point, run)?.coefficient(0);
        let leading_coefficient = image_factors[index].leading_coefficient();
        let common = leading_coefficient.gcd(&value, run)?;
        let (value_part, _) = value.divide_floor(&common, run)?;
        let (lead_part, _) = leading_coefficient.divide_floor(&common, run)?;
        let (rest, remainder) = content.divide_floor(&value_part, run)?;
        if !remainder.is_zero() {
            return Ok(None);
        }
        content = rest;
        starts.push(image_factors[index].scale(&value_part, run)?);
        leads[index] = scale(&leads[index], &lead_part, run)?;
        index += 1;
    }
    let mut target = polynomial.clone();
    if content != Integer::ONE {
        let mut index = 0;
        while index < starts.len() {
            starts[index] = starts[index].scale(&content, run)?;
            leads[index] = scale(&leads[index], &content, run)?;
            if index > 0 {
                target = scale(&target, &content, run)?;
            }
            index += 1;
        }
    }
    let mut product = one;
    for lead in &leads {
        product = product.multiply(lead, run)?;
    }
    if product != coefficients_in(&target, 0)?.remove(0) {
        return Ok(None);
    }
    let mut lead_value = Integer::ONE;
    for start in &starts {
        lead_value = lead_value.multiply(&start.leading_coefficient(), run)?;
    }
    Ok(Some(Distribution {
        target,
        starts,
        leads,
        lead_value,
    }))
}
