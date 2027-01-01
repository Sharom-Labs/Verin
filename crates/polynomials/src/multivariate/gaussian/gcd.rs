//! Greatest common divisors over the Gaussian integers: Brown's modular
//! algorithm (as for the integers, see `gcd/brown.rs`) through the primes
//! `p = 1 (mod 4)`, where `i` has two images `r` and `-r` (`r^2 = -1`).
//! Each prime gives two gcd images over `Z/p`; both are scaled to leading
//! coefficient `gamma = gcd(lc a, lc b)` (at `r` and `-r`), and the real
//! and imaginary parts follow as `(h_r + h_-r) / 2` and
//! `(h_r - h_-r) / (2 r)`. These are combined across primes by the
//! Chinese remainder theorem. A candidate is accepted only when its
//! primitive part divides both inputs exactly, so the result never rests
//! on the luck of a prime.

use std::cmp::Ordering;

use verin_arithmetic::Integer;
use verin_execution::Run;
use verin_number_theory::{Modulus, remainder_u64};

use super::{GaussianInteger, MultivariateGaussianPolynomial as Gaussian};
use crate::multivariate::gcd::modular::modular_gcd;
use crate::multivariate::gcd::{MAXIMUM_UNUSABLE_PRIMES, choose_variables, combine};
use crate::multivariate::modular::{ModularMultivariate, compare_lexicographic};
use crate::multivariate::variables::{restore_variables, select_variables};
use crate::primes::{FIRST_PRIME_CANDIDATE, previous_prime};
use crate::{MonomialOrder, MultivariateIntegerPolynomial as Polynomial, PolynomialError};

type Triple = (Gaussian, Gaussian, Gaussian);

impl Gaussian {
    /// `(g, self / g, other / g)` with `g` the greatest common divisor
    /// over the Gaussian integers: the gcd of the contents times the gcd of
    /// the primitive parts, multiplied by the unit that gives its leading
    /// coefficient (in the polynomials' order) a positive real part and a
    /// nonnegative imaginary part. When both are zero, all three are zero.
    pub fn gcd(&self, other: &Gaussian, run: &Run) -> Result<Triple, PolynomialError> {
        if self.variable_count() != other.variable_count() || self.order() != other.order() {
            return Err(PolynomialError::DifferentRings);
        }
        run.check()?;
        let count = self.variable_count();
        let order = self.order();
        if self.is_zero() && other.is_zero() {
            let zero = Gaussian::zero(count, order);
            return Ok((zero.clone(), zero.clone(), zero));
        }
        let gcd = if self.is_zero() || other.is_zero() {
            if self.is_zero() { other } else { self }.clone()
        } else {
            let left_content = self.content(run)?;
            let right_content = other.content(run)?;
            let content = left_content.gcd(&right_content, run)?;
            let left = self.divide_constant(&left_content, run)?;
            let right = other.divide_constant(&right_content, run)?;
            if left.term_count().min(right.term_count())
                >= crate::multivariate::linear_division::MIN_TERMS
                && let Some((gcd, a, b)) = match quadratic_remainder(&left, &right, run) {
                    Err(PolynomialError::ExponentOverflow) => None,
                    outcome => outcome?,
                }
            {
                let gcd = gcd.scale(&content, run)?;
                let k = gcd.leading_coefficient().normalizing_power();
                let a = a
                    .scale(&left_content.divide_exact(&content, run)?, run)?
                    .rotate(4 - k);
                let b = b
                    .scale(&right_content.divide_exact(&content, run)?, run)?
                    .rotate(4 - k);
                return Ok((gcd.rotate(k), a, b));
            }
            primitive_gcd(&left, &right, run)?.scale(&content, run)?
        };
        let gcd = gcd.normalized();
        let cofactor = |side: &Gaussian| -> Result<Gaussian, PolynomialError> {
            side.divide_exact(&gcd, run)?
                .ok_or(PolynomialError::NotDivisible)
        };
        let left = cofactor(self)?;
        let right = cofactor(other)?;
        Ok((gcd, left, right))
    }
}

/// Subtract two monic quadratics in a common variable. If the linear
/// remainder is `c * (x + h)`, just one Horner division is needed. A
/// common divisor cannot be independent of x (both leads are units),
/// and a degree-two one cannot divide the nonzero linear remainder.
fn quadratic_remainder(
    left: &Gaussian,
    right: &Gaussian,
    run: &Run,
) -> Result<Option<Triple>, PolynomialError> {
    use crate::multivariate::linear_division as blocks;
    let x = blocks::variable(left.real(), Some(left.imaginary()), 2);
    let Some(x) =
        x.filter(|&x| Some(x) == blocks::variable(right.real(), Some(right.imaginary()), 2))
    else {
        return Ok(None);
    };
    let difference = left.subtract(right)?;
    let (Some([r0, r1, ..]), Some([i0, i1, ..])) = (
        blocks::coefficients(difference.real(), x),
        blocks::coefficients(difference.imaginary(), x),
    ) else {
        return Ok(None);
    };
    let constant = Gaussian::new(r0, i0)?;
    let coefficient = Gaussian::new(r1, i1)?;
    if coefficient.is_zero() {
        return Ok(None);
    }
    let Some(h) = constant.divide_exact(&coefficient, run)? else {
        return Ok(None);
    };
    let power = crate::Monomial::one(left.variable_count()).with_exponent(x, 1);
    let linear = Polynomial::new(
        left.variable_count(),
        left.order(),
        vec![(power, Integer::ONE)],
    )?;
    let divisor = Gaussian::new(h.real().add(&linear)?, h.imaginary().clone())?;
    let Some(a) = left.linear_quotient_in(&divisor, x, run)? else {
        return Ok(None);
    };
    let b = a.subtract(&coefficient)?;
    Ok(Some((divisor, a, b)))
}

/// The gcd of primitive nonzero polynomials, up to a unit.
fn primitive_gcd(
    left: &Gaussian,
    right: &Gaussian,
    run: &Run,
) -> Result<Gaussian, PolynomialError> {
    let count = left.variable_count();
    let order = left.order();
    let one = || {
        Gaussian::new(
            Polynomial::constant(count, order, Integer::ONE),
            Polynomial::zero(count, order),
        )
    };
    if left.imaginary().is_zero() && right.imaginary().is_zero() {
        // A gcd over Q(i) of rational polynomials is one over Q.
        let (gcd, _, _) = left.real().gcd(right.real(), run)?;
        return Gaussian::new(gcd, Polynomial::zero(count, order));
    }
    let left_lexicographic = lexicographic(left)?;
    let right_lexicographic = lexicographic(right)?;
    let chosen = choose_variables(
        &union_support(&left_lexicographic)?,
        &union_support(&right_lexicographic)?,
    );
    let left_variables = variables_of(&left_lexicographic)?;
    let right_variables = variables_of(&right_lexicographic)?;
    if !left_variables || !right_variables {
        return one();
    }
    let select = |g: &Gaussian| -> Result<Gaussian, PolynomialError> {
        Gaussian::new(
            select_variables(g.real(), &chosen)?,
            select_variables(g.imaginary(), &chosen)?,
        )
    };
    let gcd = brown(
        &select(&left_lexicographic)?,
        &select(&right_lexicographic)?,
        run,
    )?;
    Gaussian::new(
        restore_variables(gcd.real(), &chosen, count, order)?,
        restore_variables(gcd.imaginary(), &chosen, count, order)?,
    )
}

fn lexicographic(g: &Gaussian) -> Result<Gaussian, PolynomialError> {
    Gaussian::new(
        g.real().with_order(MonomialOrder::Lexicographic),
        g.imaginary().with_order(MonomialOrder::Lexicographic),
    )
}

/// A polynomial with every monomial of either part (coefficients 1), for
/// choosing variables by degree.
fn union_support(g: &Gaussian) -> Result<Polynomial, PolynomialError> {
    let mut terms = Vec::new();
    for part in [g.real(), g.imaginary()] {
        for (monomial, _) in part.terms() {
            terms.push((monomial.clone(), Integer::ONE));
        }
    }
    Polynomial::new(g.variable_count(), MonomialOrder::Lexicographic, terms)
}

/// Whether some variable occurs.
fn variables_of(g: &Gaussian) -> Result<bool, PolynomialError> {
    Ok(g.real().total_degree().unwrap_or(0) > 0 || g.imaginary().total_degree().unwrap_or(0) > 0)
}

struct Combination {
    lead: Vec<u32>,
    modulus: Integer,
    real: Polynomial,
    imaginary: Polynomial,
}

/// The gcd (up to a unit) of primitive, nonconstant, lexicographic
/// polynomials using all their variables.
fn brown(a: &Gaussian, b: &Gaussian, run: &Run) -> Result<Gaussian, PolynomialError> {
    let count = a.variable_count();
    let left_lead = a.leading_coefficient();
    let right_lead = b.leading_coefficient();
    let gamma = left_lead.gcd(&right_lead, run)?;
    let mut candidate = FIRST_PRIME_CANDIDATE;
    let mut state: Option<Combination> = None;
    let mut unusable = 0;
    loop {
        run.check()?;
        let prime = previous_prime(&mut candidate);
        if prime % 4 != 1 {
            continue;
        }
        let modulus = Modulus::new(prime).expect("a prime is a modulus");
        let root = square_root_of_minus_one(modulus);
        let roots = [root, modulus.negate(root)];
        if roots.iter().any(|&r| {
            image_of(&left_lead, r, modulus) == 0 || image_of(&right_lead, r, modulus) == 0
        }) {
            continue;
        }
        let mut images = Vec::with_capacity(2);
        for &r in &roots {
            let left = image(a, r, modulus);
            let right = image(b, r, modulus);
            let Some((gcd, _, _)) = modular_gcd(&left, &right, count, run)? else {
                break;
            };
            images.push(gcd.scale(image_of(&gamma, r, modulus)));
        }
        if images.len() != 2 {
            unusable += 1;
            if unusable == MAXIMUM_UNUSABLE_PRIMES {
                return Err(PolynomialError::Undecided);
            }
            continue;
        }
        unusable = 0;
        if images[0].terms[0].0 != images[1].terms[0].0 {
            continue;
        }
        let lead = images[0].terms[0].0.clone();
        if lead.iter().all(|&exponent| exponent == 0) {
            return Gaussian::new(
                Polynomial::constant(count, MonomialOrder::Lexicographic, Integer::ONE),
                Polynomial::zero(count, MonomialOrder::Lexicographic),
            );
        }
        let half = modulus.inverse(2).expect("p is odd");
        let half_root = modulus
            .inverse(modulus.multiply(2, root))
            .expect("p is odd and r is nonzero");
        let real = images[0].add(&images[1]).scale(half);
        let imaginary = images[0].subtract(&images[1]).scale(half_root);
        let next = match state.take() {
            Some(current) => match compare_lexicographic(&lead, &current.lead) {
                Ordering::Greater => {
                    state = Some(current);
                    continue;
                }
                Ordering::Less => {
                    let next = start(lead, prime, &real, &imaginary)?;
                    if let Some(result) = verify_if_small(&next, a, b, run)? {
                        return Ok(result);
                    }
                    next
                }
                Ordering::Equal => {
                    let combined_real = combine(&current.real, &current.modulus, &real, run)?;
                    let combined_imaginary =
                        combine(&current.imaginary, &current.modulus, &imaginary, run)?;
                    let stable =
                        combined_real == current.real && combined_imaginary == current.imaginary;
                    let next = Combination {
                        lead: current.lead,
                        modulus: current.modulus.multiply(&Integer::from_u64(prime), run)?,
                        real: combined_real,
                        imaginary: combined_imaginary,
                    };
                    if (stable || small(&next))
                        && let Some(result) = verify(&next, a, b, run)?
                    {
                        return Ok(result);
                    }
                    next
                }
            },
            None => {
                let next = start(lead, prime, &real, &imaginary)?;
                if let Some(result) = verify_if_small(&next, a, b, run)? {
                    return Ok(result);
                }
                next
            }
        };
        state = Some(next);
    }
}

fn start(
    lead: Vec<u32>,
    prime: u64,
    real: &ModularMultivariate,
    imaginary: &ModularMultivariate,
) -> Result<Combination, PolynomialError> {
    Ok(Combination {
        lead,
        modulus: Integer::from_u64(prime),
        real: real.to_symmetric_integer()?,
        imaginary: imaginary.to_symmetric_integer()?,
    })
}

/// Whether every coefficient is far below half the modulus.
fn small(combination: &Combination) -> bool {
    let limit = combination.modulus.bit_length();
    [&combination.real, &combination.imaginary]
        .iter()
        .all(|part| {
            part.terms()
                .iter()
                .all(|(_, coefficient)| coefficient.bit_length() + 16 < limit)
        })
}

/// One prime is often enough: a candidate whose coefficients are far
/// below the modulus is checked at once (the check decides).
fn verify_if_small(
    combination: &Combination,
    a: &Gaussian,
    b: &Gaussian,
    run: &Run,
) -> Result<Option<Gaussian>, PolynomialError> {
    if !small(combination) {
        return Ok(None);
    }
    verify(combination, a, b, run)
}

/// The candidate's primitive part, if it divides both inputs.
fn verify(
    combination: &Combination,
    a: &Gaussian,
    b: &Gaussian,
    run: &Run,
) -> Result<Option<Gaussian>, PolynomialError> {
    let candidate = Gaussian::new(combination.real.clone(), combination.imaginary.clone())?;
    let content = candidate.content(run)?;
    let primitive = candidate.divide_constant(&content, run)?;
    if a.divide_exact(&primitive, run)?.is_none() || b.divide_exact(&primitive, run)?.is_none() {
        return Ok(None);
    }
    Ok(Some(primitive))
}

/// `real + r * imaginary` modulo `p`.
fn image(g: &Gaussian, r: u64, modulus: Modulus) -> ModularMultivariate {
    let real = ModularMultivariate::from_integer(g.real(), modulus);
    let imaginary = ModularMultivariate::from_integer(g.imaginary(), modulus);
    real.add(&imaginary.scale(r))
}

fn image_of(value: &GaussianInteger, r: u64, modulus: Modulus) -> u64 {
    let real = remainder_u64(&value.real, modulus.value());
    let imaginary = remainder_u64(&value.imaginary, modulus.value());
    modulus.add(real, modulus.multiply(r, imaginary))
}

/// A square root of `-1` modulo a prime `p = 1 (mod 4)`: `a^((p - 1) / 4)`
/// for the first quadratic non-residue `a`.
fn square_root_of_minus_one(modulus: Modulus) -> u64 {
    let p = modulus.value();
    let minus_one = p - 1;
    let mut a = 2;
    loop {
        let candidate = modulus.power(a, (p - 1) / 4);
        if modulus.multiply(candidate, candidate) == minus_one {
            return candidate;
        }
        a += 1;
    }
}
