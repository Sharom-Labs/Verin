//! Reductions of a curve at primes where they are provably good.
//!
//! Let `R` be the local ring of `L` at a prime ideal over `p`, and let `Δ`
//! be the discriminant of the integral basis. The conditions are:
//!
//! 1. `p` is odd and above the degree `n`, so all ramification is tame;
//! 2. the products `bᵢ bⱼ` have coefficients in `R`;
//! 3. `Δ` has coefficients in `R` and a unit as leading coefficient;
//! 4. the square-free part of `Δ` stays square-free modulo `p`;
//! 5. the modulus of `L` has coefficients integral at `p` and no repeated
//!    root modulo `p`, so `p` does not ramify in `L` and a simple root in
//!    the prime field gives a prime ideal of degree 1.
//!
//! By 2, `M = ⊕ R[x] bᵢ` is a ring, integral over `R[x]`. Its index in the
//! normalization is an element of `R` whose square divides `Δ`, so by 3 `M`
//! is the normalization: the `bᵢ` reduce to an integral basis. At infinity,
//! which is unramified, the same holds for the `bᵢ x^(−δᵢ)`, whose
//! discriminant is the leading coefficient of `Δ` there. By 4 the branch
//! divisor is étale over `R`, and with 1, Abhyankar's lemma (SGA 1, XIII.5)
//! shows that the normalization of the projective line over `R` in the
//! function field is smooth. Its special fiber is connected, as the generic
//! fiber is geometrically connected; so it is a smooth curve of the same
//! genus: good reduction.
//!
//! An ideal of `O` reduces through its Hermite form `H`. If `H` has
//! coefficients in `R`, then, the diagonal being monic, `M / H` is free over
//! `R`. So the `R[x]`-span of `H` is the intersection of the ideal with `M`,
//! and its reduction is the ideal of the reduced divisor, of the same degree.

use verin_arithmetic::Rational;

use super::DivisorPair;
use crate::error::{Error, Result};
use crate::field::{NumberField, PrimeField, RationalField};
use crate::function_field::{FunctionField, map_polynomial};
use crate::polynomial::{self, Polynomial};

/// A curve modulo a prime ideal of degree 1 with good reduction.
pub struct ReducedCurve<'r> {
    pub prime: u64,
    pub curve: FunctionField<PrimeField<'r>>,
    /// The image of the generator of the constants.
    generator: u64,
}

impl ReducedCurve<'_> {
    /// The reduced divisor; `None` when a coefficient is not integral.
    pub fn divisor(
        &self,
        divisor: &DivisorPair<Polynomial<Rational>>,
    ) -> Result<Option<DivisorPair<u64>>> {
        let constants = self.curve.constants();
        let image = |value: &Polynomial<Rational>| -> Result<Option<u64>> {
            let reduced = map_polynomial(constants, value, &|c: &Rational| constants.reduce(c))?;
            reduced
                .map(|p| polynomial::evaluate(constants, &p, &self.generator))
                .transpose()
        };
        let zeros = divisor.zeros.with_constants(constants, &image)?;
        let poles = divisor.poles.with_constants(constants, &image)?;
        Ok(zeros
            .zip(poles)
            .map(|(zeros, poles)| DivisorPair { zeros, poles }))
    }
}

/// The reductions at the primes up to a limit, smallest first. Primes that
/// fail a condition are left out.
pub struct GoodReductions<'a, 'r> {
    curve: &'a FunctionField<RationalField<'r>>,
    constants: &'a NumberField<'r>,
    discriminant: Polynomial<Rational>,
    branch_points: Polynomial<Rational>,
    next: u64,
    limit: u64,
}

impl<'a, 'r> GoodReductions<'a, 'r> {
    pub fn new(
        curve: &'a FunctionField<RationalField<'r>>,
        constants: &'a NumberField<'r>,
        limit: u64,
    ) -> Result<Self> {
        let discriminant = curve.discriminant()?;
        if discriminant.is_zero() {
            return Err(Error::Internal("the discriminant of a basis is zero"));
        }
        Ok(GoodReductions {
            branch_points: polynomial::square_free_part(curve.constants(), &discriminant)?,
            discriminant,
            curve,
            constants,
            next: (curve.degree() as u64 + 1).max(3),
            limit,
        })
    }

    /// The reduction at one prime, if it meets the conditions.
    fn at(&self, prime: u64) -> Result<Option<ReducedCurve<'r>>> {
        let field = PrimeField::new(self.curve.constants().shared_run(), prime)?;
        let image = |value: &Rational| field.reduce(value);
        let Some(discriminant) = map_polynomial(&field, &self.discriminant, &image)? else {
            return Ok(None);
        };
        if discriminant.degree() != self.discriminant.degree() {
            return Ok(None);
        }
        let Some(branch_points) = map_polynomial(&field, &self.branch_points, &image)? else {
            return Ok(None);
        };
        if !is_square_free(&field, &branch_points)? {
            return Ok(None);
        }
        let Some(modulus) = map_polynomial(&field, self.constants.modulus(), &image)? else {
            return Ok(None);
        };
        if !is_square_free(&field, &modulus)? {
            return Ok(None);
        }
        let mut generator = None;
        for candidate in 0..prime {
            if polynomial::evaluate(&field, &modulus, &candidate)? == 0 {
                generator = Some(candidate);
                break;
            }
        }
        let Some(generator) = generator else {
            return Ok(None);
        };
        Ok(self
            .curve
            .with_constants(&field, &image)?
            .map(|curve| ReducedCurve {
                prime,
                curve,
                generator,
            }))
    }
}

/// For a nonzero polynomial.
fn is_square_free(field: &PrimeField<'_>, p: &Polynomial<u64>) -> Result<bool> {
    if p.is_constant() {
        return Ok(true);
    }
    // A zero derivative gives the polynomial itself as the common factor.
    let common = polynomial::gcd(field, p, &polynomial::derivative(field, p)?)?;
    Ok(common.is_constant())
}

fn is_prime(value: u64) -> bool {
    let mut divisor = 2;
    while divisor * divisor <= value {
        if value % divisor == 0 {
            return false;
        }
        divisor += 1;
    }
    value >= 2
}

impl<'r> Iterator for GoodReductions<'_, 'r> {
    type Item = Result<ReducedCurve<'r>>;

    fn next(&mut self) -> Option<Self::Item> {
        while self.next <= self.limit {
            let candidate = self.next;
            self.next += 1;
            if !is_prime(candidate) {
                continue;
            }
            match self.at(candidate) {
                Ok(Some(found)) => return Some(Ok(found)),
                Ok(None) => {}
                Err(error) => return Some(Err(error)),
            }
        }
        None
    }
}
