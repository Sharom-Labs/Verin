//! Lowest terms without a gcd for the common case of an elimination's
//! results: quotients `N / D` sharing one denominator `D` that is a
//! monomial times an irreducible polynomial.
//!
//! Write `D = c · x^μ · R` with `c` its integer content, `x^μ` its
//! monomial content, and `R` primitive with no monomial factor. Variables
//! are primes of `ℤ[x]`, none dividing `R`, so for any `N` with monomial
//! content `x^ν`, `gcd(N, D) = x^min(μ, ν) · gcd(N, R)` up to integers; if
//! `R` is irreducible, `gcd(N, R)` is `R` when `R` divides `N`, else 1. The
//! integer contents are handled by the caller exactly as before, so the
//! result is the one the full gcd gives.
//!
//! Determinants of matrices whose rows or columns carry a common symbol
//! (masses, lengths) have such a monomial factor, which made every
//! irreducibility test of the whole determinant fail.

use verin_kernel::Error;

use super::irreducible::is_irreducible;
use super::lowest_terms::Ring;
use super::polynomial::{Layout, Polynomial, not_exact};
use super::{Domain, Gaussian, Wide};

/// What is known about one denominator (an elimination's results share
/// it).
pub(crate) struct Denominator {
    /// The denominator itself.
    pub(crate) polynomial: Polynomial,
    /// The key of its monomial content `x^μ`.
    monomial: u64,
    /// `D / (c · x^μ)`, when it is known irreducible (or constant).
    rest: Option<Polynomial>,
    /// The rest specialized at all ones, when the check can pay for itself.
    at_ones: Option<Wide>,
}

/// Evaluates a real polynomial with every generator set to one.
fn at_ones(polynomial: &Polynomial) -> Wide {
    polynomial
        .terms
        .iter()
        .fold(Wide::ZERO, |sum, (_, value)| sum.add(&value.re))
}

impl Layout {
    /// The key of the monomial content of a nonzero `polynomial`: each
    /// variable's smallest exponent.
    fn monomial_content(&self, polynomial: &Polynomial) -> u64 {
        let mut key = 0;
        for variable in 0..self.variables() {
            let mut smallest = self.exponent(polynomial.terms[0].0, variable);
            for (term, _) in &polynomial.terms[1..] {
                if smallest == 0 {
                    break;
                }
                smallest = smallest.min(self.exponent(*term, variable));
            }
            key += self.power_key(variable, smallest);
        }
        key
    }

    /// The key of the gcd of two monomials.
    fn monomial_gcd(&self, a: u64, b: u64) -> u64 {
        (0..self.variables())
            .map(|variable| {
                let smallest = self.exponent(a, variable).min(self.exponent(b, variable));
                self.power_key(variable, smallest)
            })
            .sum()
    }
}

/// `polynomial / monomial(key)`, where the monomial divides every term.
fn shift_down(polynomial: &Polynomial, key: u64) -> Polynomial {
    if key == 0 {
        return polynomial.clone();
    }
    Polynomial {
        terms: polynomial
            .terms
            .iter()
            .map(|(term, value)| (term - key, value.clone()))
            .collect(),
    }
}

impl Domain<'_> {
    /// What is known about `denominator` (nonzero, nonconstant), computed
    /// once per denominator.
    fn denominator<'d>(
        &mut self,
        ring: &'d mut Ring,
        denominator: &Polynomial,
    ) -> Result<&'d Denominator, Error> {
        if ring
            .denominator
            .as_ref()
            .is_none_or(|known| &known.polynomial != denominator)
        {
            let layout = &self.arithmetic.layout;
            let monomial = layout.monomial_content(denominator);
            let shifted = shift_down(denominator, monomial);
            let content = self.arithmetic.content(&shifted)?;
            let rest = self
                .arithmetic
                .divide_exact(
                    &shifted,
                    &Polynomial::constant(Gaussian {
                        re: content,
                        im: Wide::ZERO,
                    }),
                )?
                .ok_or_else(not_exact)?;
            let irreducible = rest.constant_value().is_some() || {
                let primitive = self.to_ring(ring, &rest, &Wide::ONE)?;
                is_irreducible(&primitive, self.arithmetic.run)?
            };
            let at_ones = (irreducible && rest.terms.len() >= 8)
                .then(|| at_ones(&rest))
                .filter(|value| !matches!(value, Wide::Small(1 | -1)));
            ring.denominator = Some(Denominator {
                polynomial: denominator.clone(),
                monomial,
                rest: irreducible.then_some(rest),
                at_ones,
            });
        }
        Ok(ring.denominator.as_ref().expect("set above"))
    }

    /// `(N / g, D / g)` for `g = gcd(N, D)` up to an integer, when the
    /// denominator's form decides it without a gcd; `None` otherwise.
    /// Only for domains without `ⅈ` (where `cancel` treats `ⅈ` as a
    /// generator, divisibility differs from the domain's).
    pub(crate) fn reduce_cheaply(
        &mut self,
        ring: &mut Ring,
        numerator: &Polynomial,
        denominator: &Polynomial,
    ) -> Result<Option<(Polynomial, Polynomial)>, Error> {
        let known = self.denominator(ring, denominator)?;
        let Some(rest) = &known.rest else {
            return Ok(None);
        };
        let layout = &self.arithmetic.layout;
        let common = layout.monomial_gcd(layout.monomial_content(numerator), known.monomial);
        let top = shift_down(numerator, common);
        let bottom = shift_down(denominator, common);
        if rest.constant_value().is_some() {
            return Ok(Some((top, bottom)));
        }
        if let Some(value) = &known.at_ones
            && top.terms.len() >= 8
        {
            let specialized = at_ones(&top);
            let fails = if value.is_zero() {
                !specialized.is_zero()
            } else {
                specialized
                    .divide_exact(value, self.arithmetic.run)?
                    .is_none()
            };
            if fails {
                return Ok(Some((top, bottom)));
            }
        }
        let rest = rest.clone();
        Ok(Some(
            match self.arithmetic.divide_if_exact(&top, &rest)? {
                Some(quotient) => {
                    let bottom = self
                        .arithmetic
                        .divide_exact(&bottom, &rest)?
                        .ok_or_else(not_exact)?;
                    (quotient, bottom)
                }
                None => (top, bottom),
            },
        ))
    }
}
