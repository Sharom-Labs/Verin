//! Reductions of a curve at places where they are provably good.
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
//! **Letters.** Over `ℚ(a, b, …)` a place is a prime `p` with an integer for
//! each letter. Take for `R` the local ring of `ℤ[a, b, …]` at the maximal
//! ideal `(p, a − a₀, b − b₀, …)`, or an unramified extension of it for `L`.
//! It is regular, the conditions are the same, and so is their use: the
//! curve over `R` is smooth. Setting `b = b₀`, `a = a₀` and then reducing
//! modulo `p` are reductions of smooth curves one after the other. The
//! first ones have residue fields of characteristic zero, where reduction
//! is injective on all torsion (Serre and Tate 1968, section 1, lemma 2:
//! torsion of order prime to the residue characteristic), and the last one
//! is the case above.
//!
//! An ideal of `O` reduces through its Hermite form `H`. If `H` has
//! coefficients in `R`, then, the diagonal being monic, `M / H` is free over
//! `R`. So the `R[x]`-span of `H` is the intersection of the ideal with `M`,
//! and its reduction is the ideal of the reduced divisor, of the same degree.

use super::DivisorPair;
use crate::constants::modular_roots;
use crate::error::{Error, Result};
use crate::field::{AlgebraicExtension, BaseField, Field, PrimeField};
use crate::function_field::{FunctionField, map_polynomial};
use crate::outcome::Place;
use crate::polynomial::{self, Polynomial};

/// With letters, this many points are tried for each prime.
const POINTS: u64 = 3;

/// A curve at a place of degree 1 with good reduction.
pub struct ReducedCurve<'a, K> {
    pub place: Place,
    pub curve: FunctionField<PrimeField<'a>>,
    base: &'a K,
    /// The image of the generator of the constants.
    generator: u64,
}

impl<K: BaseField> ReducedCurve<'_, K> {
    pub(super) fn generator(&self) -> u64 {
        self.generator
    }

    /// The reduced divisor; `None` when a coefficient is not integral.
    pub fn divisor(
        &self,
        divisor: &DivisorPair<Polynomial<K::Element>>,
    ) -> Result<Option<DivisorPair<u64>>> {
        let constants = self.curve.constants();
        let of_base = |c: &K::Element| self.base.image(c, constants, &self.place.letters);
        let image = |value: &Polynomial<K::Element>| -> Result<Option<u64>> {
            map_polynomial(constants, value, &of_base)?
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

/// The reductions at the primes up to a limit, smallest first. Places that
/// fail a condition are left out.
pub struct GoodReductions<'a, K: BaseField> {
    curve: &'a FunctionField<K>,
    constants: &'a AlgebraicExtension<K>,
    discriminant: Polynomial<K::Element>,
    branch_points: Polynomial<K::Element>,
    next: u64,
    /// The number of points tried for the prime `next`.
    points: u64,
    limit: u64,
}

impl<'a, K: BaseField> GoodReductions<'a, K> {
    pub fn new(
        curve: &'a FunctionField<K>,
        constants: &'a AlgebraicExtension<K>,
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
            points: 0,
            limit,
        })
    }

    /// The reductions at the places of `L` above one place of the base
    /// that have degree 1; empty if a condition fails. There are
    /// `[L : K]` of them exactly when the place splits completely.
    pub(super) fn above(&self, place: &Place) -> Result<Vec<ReducedCurve<'a, K>>> {
        let base = self.curve.constants();
        let field = PrimeField::new(base.run(), place.prime)?;
        let image = |value: &K::Element| base.image(value, &field, &place.letters);
        let Some(discriminant) = map_polynomial(&field, &self.discriminant, &image)? else {
            return Ok(Vec::new());
        };
        if discriminant.degree() != self.discriminant.degree() {
            return Ok(Vec::new());
        }
        let Some(branch_points) = map_polynomial(&field, &self.branch_points, &image)? else {
            return Ok(Vec::new());
        };
        if !is_square_free(&field, &branch_points)? {
            return Ok(Vec::new());
        }
        let Some(modulus) = map_polynomial(&field, self.constants.modulus(), &image)? else {
            return Ok(Vec::new());
        };
        if !is_square_free(&field, &modulus)? {
            return Ok(Vec::new());
        }
        let Some(curve) = self.curve.with_constants(&field, &image)? else {
            return Ok(Vec::new());
        };
        Ok(modular_roots(&field, &modulus)?
            .into_iter()
            .map(|generator| ReducedCurve {
                place: place.clone(),
                curve: curve.clone(),
                base,
                generator,
            })
            .collect())
    }

    /// The next place to try; `None` above the limit.
    fn next_place(&mut self) -> Option<Place> {
        let letters = self.curve.constants().letters() as u64;
        while self.next <= self.limit {
            let prime = self.next;
            let tried = self.points;
            if letters > 0 && tried + 1 < POINTS.min(prime) {
                self.points += 1;
            } else {
                self.points = 0;
                self.next += 1;
            }
            if is_prime(prime) {
                // Any points will do; these differ for different letters.
                let letters = (0..letters)
                    .map(|index| ((tried + 2) * (index + 1) + index * index) % prime)
                    .collect();
                return Some(Place { prime, letters });
            }
        }
        None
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

pub(super) fn is_prime(value: u64) -> bool {
    let mut divisor = 2;
    while divisor * divisor <= value {
        if value % divisor == 0 {
            return false;
        }
        divisor += 1;
    }
    value >= 2
}

impl<'a, K: BaseField> Iterator for GoodReductions<'a, K> {
    type Item = Result<ReducedCurve<'a, K>>;

    fn next(&mut self) -> Option<Self::Item> {
        while let Some(place) = self.next_place() {
            match self.above(&place) {
                Ok(found) => {
                    if let Some(first) = found.into_iter().next() {
                        return Some(Ok(first));
                    }
                }
                Err(error) => return Some(Err(error)),
            }
        }
        None
    }
}
