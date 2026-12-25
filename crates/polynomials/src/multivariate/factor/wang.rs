//! Factoring a primitive square-free polynomial in `x = x_0` and others,
//! after Wang's EEZ algorithm (Wang 1978; Geddes, Czapor, and Labahn,
//! section 6.8).
//!
//! Choose integer points `a` for the other variables keeping the leading
//! coefficient `L` nonzero and `F(x, a)` square-free; factor `F(x, a)`
//! with the univariate factorizer, keeping the point with fewest factors
//! of three. One factor proves `F` irreducible. When `L` is not an integer,
//! points that pass Wang's test come first and the factors of `L` are
//! distributed to the image factors (see [`super::leading`]); otherwise, or
//! when that fails, every factor is given leading coefficient `L` (the
//! target becomes `L^(r-1) F`). The factors are lifted modulo several 63-bit primes, combined by the
//! Chinese remainder theorem, and read back as primitive parts in `x`,
//! which must multiply back to `F` exactly. A lift that fails, or a
//! modulus past the coefficient bound without a match, means the image
//! split more than `F`: the search moves on to further points.

use verin_arithmetic::Integer;
use verin_execution::Run;
use verin_number_theory::{Modulus, remainder_u64};

use super::hensel::{Lifting, lift};
use super::leading::{LeadingFactors, distribute, leading_factors, values};
use crate::multivariate::gcd::combine;
use crate::multivariate::square_free::coefficients_in;
use crate::multivariate::variables::{degrees, divide_coefficients, scale};
use crate::primes::{FIRST_PRIME_CANDIDATE, previous_prime};
use crate::{
    IntegerPolynomial, IrreducibilityEvidence, ModularPolynomial, MultivariateIntegerPolynomial,
    PolynomialError,
};

/// Good points compared before lifting.
const CANDIDATES: usize = 3;

/// Points tried for ones that pass Wang's test before giving up on
/// distributing the leading coefficient.
const DISTRIBUTION_TRIES: u64 = 24;

/// The factors of `F` with the point and the univariate evidence of each.
pub(super) struct Split {
    pub(super) factors: Vec<MultivariateIntegerPolynomial>,
    pub(super) point: Vec<Integer>,
    pub(super) evidence: Vec<IrreducibilityEvidence>,
}

/// A verified split of the input into exact divisors and a quotient. This
/// need not be the final Wang image, so callers still factor the pieces.
pub(super) struct Checkpoint<'a> {
    pub(super) parts: Option<Vec<MultivariateIntegerPolynomial>>,
    pub(super) notify: &'a mut dyn FnMut(),
}

struct Candidate {
    point: Vec<Integer>,
    lead_value: Integer,
    image: IntegerPolynomial,
    /// The image's signed content: `image = content * Π factors`.
    content: Integer,
    factors: Vec<IntegerPolynomial>,
    evidence: Vec<IrreducibilityEvidence>,
    /// The values of the factors of `L` at the point, when they passed
    /// Wang's test; empty otherwise.
    lead_values: Vec<Integer>,
}

/// `polynomial`: lexicographic, primitive in `x_0` of degree at least 2,
/// square-free, using every variable. Returns irreducible factors with
/// positive leading coefficients whose product is `±polynomial`.
pub(super) fn split(
    polynomial: &MultivariateIntegerPolynomial,
    run: &Run,
    mut checkpoint: Option<&mut Checkpoint<'_>>,
) -> Result<Split, PolynomialError> {
    let lead = coefficients_in(polynomial, 0)?.remove(0);
    let degree = degrees(polynomial)[0] as usize;
    if let Some(leading) = leading_factors(&lead, run)?
        && let Some(split) = split_distributed(
            polynomial,
            &lead,
            &leading,
            degree,
            run,
            checkpoint.as_deref_mut(),
        )?
    {
        return Ok(split);
    }
    let mut attempt: u64 = 0;
    loop {
        run.check()?;
        let mut best: Option<Candidate> = None;
        let mut found = 0;
        while found < CANDIDATES {
            run.check()?;
            let point = point_for(attempt, polynomial.variable_count() - 1);
            attempt += 1;
            let Some(candidate) = candidate(polynomial, &lead, degree, point, None, run)? else {
                continue;
            };
            if candidate.factors.len() == 1 {
                return Ok(Split {
                    factors: vec![polynomial.clone()],
                    point: candidate.point,
                    evidence: candidate.evidence,
                });
            }
            found += 1;
            if best
                .as_ref()
                .is_none_or(|other| candidate.factors.len() < other.factors.len())
            {
                best = Some(candidate);
            }
        }
        let best = best.expect("at least one candidate");
        if let Some(factors) =
            lift_candidate(polynomial, &lead, &best, run, checkpoint.as_deref_mut())?
        {
            return Ok(Split {
                factors,
                point: best.point,
                evidence: best.evidence,
            });
        }
    }
}

/// With distributed leading coefficients: the point passing Wang's test
/// with fewest image factors of up to three, lifted. `None` when no point
/// passes, or the lift fails both with the distribution and with the whole
/// leading coefficient.
fn split_distributed(
    polynomial: &MultivariateIntegerPolynomial,
    lead: &MultivariateIntegerPolynomial,
    leading: &LeadingFactors,
    degree: usize,
    run: &Run,
    mut checkpoint: Option<&mut Checkpoint<'_>>,
) -> Result<Option<Split>, PolynomialError> {
    let mut best: Option<Candidate> = None;
    let mut found = 0;
    let mut tries = 0;
    while found < CANDIDATES && tries < DISTRIBUTION_TRIES {
        run.check()?;
        // Wider than the plain search: small values seldom have a prime
        // of their own.
        let point = pseudo_random_point(tries, polynomial.variable_count() - 1, 6 + 2 * tries);
        tries += 1;
        let Some(candidate) = candidate(polynomial, lead, degree, point, Some(leading), run)?
        else {
            continue;
        };
        if candidate.factors.len() == 1 {
            return Ok(Some(Split {
                factors: vec![polynomial.clone()],
                point: candidate.point,
                evidence: candidate.evidence,
            }));
        }
        found += 1;
        if best
            .as_ref()
            .is_none_or(|other| candidate.factors.len() < other.factors.len())
        {
            best = Some(candidate);
        }
    }
    let Some(best) = best else {
        return Ok(None);
    };
    let distribution = distribute(
        polynomial,
        leading,
        &best.lead_values,
        &best.point,
        &best.factors,
        &best.content,
        run,
    )?;
    let mut factors = None;
    if let Some(distribution) = distribution {
        let problem = Lifting {
            target: &distribution.target,
            point: &best.point,
            starts: &distribution.starts,
            leads: &distribution.leads,
        };
        factors = lift_problem(
            polynomial,
            &problem,
            &best.image,
            &distribution.lead_value,
            run,
            checkpoint.as_deref_mut(),
        )?;
    }
    if factors.is_none() {
        factors = lift_candidate(polynomial, lead, &best, run, checkpoint)?;
    }
    Ok(factors.map(|factors| Split {
        factors,
        point: best.point,
        evidence: best.evidence,
    }))
}

/// The `attempt`-th point: zero first, then pseudo-random integers in a
/// slowly widening range.
fn point_for(attempt: u64, length: usize) -> Vec<Integer> {
    if attempt == 0 {
        return vec![Integer::ZERO; length];
    }
    pseudo_random_point(attempt, length, 3 + attempt / 4)
}

/// Integers in `-range..=range`, a fixed function of `attempt`.
fn pseudo_random_point(attempt: u64, length: usize, range: u64) -> Vec<Integer> {
    let mut point = Vec::with_capacity(length);
    let mut state = attempt.wrapping_mul(0x9E37_79B9_7F4A_7C15);
    let mut index = 0;
    while index < length {
        state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^= z >> 31;
        let value = (z % (2 * range + 1)) as i64 - range as i64;
        point.push(Integer::from_i64(value));
        index += 1;
    }
    point
}

/// The univariate image at `point` and its factors, if the point keeps
/// the degree and square-freeness (and, given `leading`, passes Wang's
/// test, checked before the more expensive steps).
fn candidate(
    polynomial: &MultivariateIntegerPolynomial,
    lead: &MultivariateIntegerPolynomial,
    degree: usize,
    point: Vec<Integer>,
    leading: Option<&LeadingFactors>,
    run: &Run,
) -> Result<Option<Candidate>, PolynomialError> {
    let lead_value = evaluate_others(lead, &point, run)?.coefficient(0);
    if lead_value.is_zero() {
        return Ok(None);
    }
    let image = evaluate_others(polynomial, &point, run)?;
    if image.degree() != Some(degree) {
        return Ok(None);
    }
    let mut lead_values = Vec::new();
    if let Some(leading) = leading {
        let Some(found) = values(leading, &point, &image.content(run)?, run)? else {
            return Ok(None);
        };
        lead_values = found;
    }
    let (common, _, _) = image.gcd(&image.derivative(run)?, run)?;
    if common.degree() != Some(0) {
        return Ok(None);
    }
    let factorization = image.factor(run)?;
    let mut factors = Vec::with_capacity(factorization.factors.len());
    for (factor, _) in factorization.factors {
        factors.push(factor);
    }
    Ok(Some(Candidate {
        point,
        lead_value,
        image,
        content: factorization.content,
        factors,
        evidence: factorization.evidence,
        lead_values,
    }))
}

/// `polynomial` with `x_1.. = point`, as a polynomial in `x_0`.
pub(super) fn evaluate_others(
    polynomial: &MultivariateIntegerPolynomial,
    point: &[Integer],
    run: &Run,
) -> Result<IntegerPolynomial, PolynomialError> {
    let degree_list = degrees(polynomial);
    if degree_list
        .iter()
        .any(|&d| d as usize >= super::super::MAX_SLOTS)
    {
        return Err(PolynomialError::Undecided);
    }
    let mut powers: Vec<Vec<Integer>> = Vec::with_capacity(point.len());
    let mut variable = 0;
    while variable < point.len() {
        let top = degree_list[variable + 1] as usize;
        let mut row = Vec::with_capacity(top + 1);
        row.push(Integer::ONE);
        let mut index = 1;
        while index <= top {
            let next = row[index - 1].multiply(&point[variable], run)?;
            row.push(next);
            index += 1;
        }
        powers.push(row);
        variable += 1;
    }
    let mut coefficients = vec![Integer::ZERO; degree_list[0] as usize + 1];
    for (monomial, coefficient) in polynomial.terms() {
        run.check()?;
        let exponents = monomial.exponents();
        let mut value = coefficient.clone();
        let mut variable = 0;
        while variable < point.len() && !value.is_zero() {
            let exponent = exponents[variable + 1] as usize;
            if exponent > 0 {
                value = value.multiply(&powers[variable][exponent], run)?;
            }
            variable += 1;
        }
        let power = exponents[0] as usize;
        coefficients[power] = coefficients[power].add(&value);
    }
    Ok(IntegerPolynomial::new(coefficients))
}

/// Lifts the candidate's factors with leading coefficient `lead` each.
/// `None` when they do not lift to a factorization (a spurious split).
fn lift_candidate(
    polynomial: &MultivariateIntegerPolynomial,
    lead: &MultivariateIntegerPolynomial,
    candidate: &Candidate,
    run: &Run,
    checkpoint: Option<&mut Checkpoint<'_>>,
) -> Result<Option<Vec<MultivariateIntegerPolynomial>>, PolynomialError> {
    let count = candidate.factors.len();
    let mut starts = Vec::with_capacity(count);
    for factor in &candidate.factors {
        let (multiplier, _) = candidate
            .lead_value
            .divide_floor(&factor.leading_coefficient(), run)?;
        starts.push(factor.scale(&multiplier, run)?);
    }
    let mut target = polynomial.clone();
    let mut index = 1;
    while index < count {
        target = target.multiply(lead, run)?;
        index += 1;
    }
    let leads = vec![lead.clone(); count];
    let problem = Lifting {
        target: &target,
        point: &candidate.point,
        starts: &starts,
        leads: &leads,
    };
    let mut lead_value = Integer::ONE;
    for start in &starts {
        lead_value = lead_value.multiply(&start.leading_coefficient(), run)?;
    }
    lift_problem(
        polynomial,
        &problem,
        &candidate.image,
        &lead_value,
        run,
        checkpoint,
    )
}

/// Lifts modulo successive primes (each keeping `image` square-free and
/// not dividing `lead_value`, the target's leading coefficient at the
/// point), combines, and reads back the factors of `polynomial`.
fn lift_problem(
    polynomial: &MultivariateIntegerPolynomial,
    problem: &Lifting<'_>,
    image: &IntegerPolynomial,
    lead_value: &Integer,
    run: &Run,
    mut checkpoint: Option<&mut Checkpoint<'_>>,
) -> Result<Option<Vec<MultivariateIntegerPolynomial>>, PolynomialError> {
    let count = problem.starts.len();
    let bound_bits = bound_bits(problem.target, run)?;
    let mut prime_candidate = FIRST_PRIME_CANDIDATE;
    let mut images: Vec<MultivariateIntegerPolynomial> = Vec::new();
    let mut modulus = Integer::ONE;
    loop {
        run.check()?;
        let prime = previous_prime(&mut prime_candidate);
        if !good_prime(image, lead_value, prime, run)? {
            continue;
        }
        let Some(lifted) = lift(problem, prime, run)? else {
            return Ok(None);
        };
        let mut stable = !images.is_empty();
        if images.is_empty() {
            for factor in &lifted {
                images.push(factor.to_symmetric_integer()?);
            }
        } else {
            let mut index = 0;
            while index < count {
                let next = combine(&images[index], &modulus, &lifted[index], run)?;
                stable = stable && next == images[index];
                images[index] = next;
                index += 1;
            }
        }
        modulus = modulus.multiply(&Integer::from_u64(prime), run)?;
        // At the reconstruction bound the centered lift already contains
        // every possible exact coefficient, even without early stabilization.
        let at_bound = modulus.bit_length() > bound_bits;
        if (at_bound || stable || small(&images, &modulus))
            && let Some(factors) = reconstruct(polynomial, &images, run, checkpoint.as_deref_mut())?
        {
            return Ok(Some(factors));
        }
        if at_bound {
            return Ok(None);
        }
    }
}

/// A prime keeping the image's degree and square-freeness.
fn good_prime(
    image: &IntegerPolynomial,
    lead_value: &Integer,
    prime: u64,
    run: &Run,
) -> Result<bool, PolynomialError> {
    if remainder_u64(lead_value, prime) == 0 {
        return Ok(false);
    }
    let modulus = Modulus::new(prime).expect("a prime is a modulus");
    let reduced = ModularPolynomial::from_integer_polynomial(image, modulus);
    let (common, _, _) = reduced.gcd(&reduced.derivative(), run)?;
    Ok(common.degree() == Some(0))
}

/// Bits of `2 * 2^(Σ degrees) * Σ |coefficients|`: twice a bound on the
/// coefficients of any factor (by the Mahler measure, multiplicative in
/// several variables, and `|coefficient| <= Π C(d_i, j_i) M`).
fn bound_bits(target: &MultivariateIntegerPolynomial, run: &Run) -> Result<u64, PolynomialError> {
    let mut sum = Integer::ZERO;
    for (_, coefficient) in target.terms() {
        run.check()?;
        sum = sum.add(&coefficient.abs());
    }
    let mut total: u64 = 0;
    for degree in degrees(target) {
        total += degree as u64;
    }
    Ok(sum.bit_length() + total + 2)
}

fn small(images: &[MultivariateIntegerPolynomial], modulus: &Integer) -> bool {
    let limit = modulus.bit_length();
    for image in images {
        for (_, coefficient) in image.terms() {
            if coefficient.bit_length() + 16 >= limit {
                return false;
            }
        }
    }
    true
}

/// Primitive parts in `x_0` of the images, if they multiply to `F`.
fn reconstruct(
    polynomial: &MultivariateIntegerPolynomial,
    images: &[MultivariateIntegerPolynomial],
    run: &Run,
    mut checkpoint: Option<&mut Checkpoint<'_>>,
) -> Result<Option<Vec<MultivariateIntegerPolynomial>>, PolynomialError> {
    let mut factors = Vec::with_capacity(images.len());
    let mut product = MultivariateIntegerPolynomial::constant(
        polynomial.variable_count(),
        polynomial.order(),
        Integer::ONE,
    );
    let mut remainder = checkpoint.as_ref().map(|_| polynomial.clone());
    let mut verified = Vec::new();
    for image in images {
        run.check()?;
        if image.is_zero() {
            return Ok(None);
        }
        let content = image.content_in(0, run)?;
        let (_, mut factor, _) = image.gcd(&content, run)?;
        let integer_content = factor.content(run)?;
        factor = divide_coefficients(&factor, &integer_content, run)?;
        if factor
            .leading_term()
            .is_some_and(|term| term.1.is_negative())
        {
            factor = factor.negate();
        }
        if let Some(rest) = &mut remainder {
            match rest.divide_exact(&factor, run) {
                Ok(quotient) => {
                    *rest = quotient;
                    verified.push(factor.clone());
                    if !super::is_constant(rest) {
                        let slot = checkpoint.as_deref_mut().expect("checkpoint is enabled");
                        if slot
                            .parts
                            .as_ref()
                            .is_none_or(|current| current.len() <= verified.len())
                        {
                            let mut pieces = verified.clone();
                            pieces.push(rest.clone());
                            slot.parts = Some(pieces);
                            (slot.notify)();
                        }
                    }
                }
                Err(PolynomialError::NotDivisible) => {}
                Err(error) => return Err(error),
            }
        }
        product = product.multiply(&factor, run)?;
        factors.push(factor);
    }
    let _ = scale;
    // The variables were reordered, so `polynomial` may lead negatively.
    Ok(
        if product == *polynomial || product.negate() == *polynomial {
            Some(factors)
        } else {
            None
        },
    )
}
