//! A second proof that a differential has no elementary integral, by
//! differentiation in characteristic `p`.
//!
//! It works in the input's own algebra of monomials and knows nothing of the
//! Hermite reduction, of divisors, or of the order of a class. The first
//! proof has to be confirmed by it before anything is claimed.
//!
//! **The identity.** In characteristic `p` let `D = d/dx`. Then `Dᵖ = 0`,
//! and `D^(p−1) (u′/u) = −(u′/u)ᵖ` (Jacobson 1937). Let `C` be the Cartier
//! operator: `C(h)ᵖ = −D^(p−1) h`. It is additive, `C(v′) = 0`,
//! `C(u′/u) = u′/u`, and `C(cᵖ h) = c C(h)` for a constant `c`. So for
//! `h = v′ + Σ cᵢ uᵢ′/uᵢ` with `cᵢ` in the field of `pᶠ` elements,
//!
//! `C^(f+1) (h) = C(h)`.
//!
//! Where this is false, `h` is no such sum.
//!
//! **Reduction.** Let `h` have an elementary integral over the algebraic
//! closure of `K`, and let `L` be a normal extension of `K` of degree `f`
//! that contains its residues, with the basis `βᵢ` over ℤ. Then
//! `h = v′ + Σ (βᵢ/mᵢ) uᵢ′/uᵢ`, where `mᵢ` is the order of a class of the
//! Jacobian variety over `L`. Take a prime `p` with good reduction, and a
//! place of `L` above it, where
//!
//! 1. the equations and `h` are integral, and the equations keep simple
//!    roots, so that the algebra reduces to the function field of the reduced
//!    curve;
//! 2. the `βᵢ` are integral, and `p` divides no `mᵢ`;
//! 3. `p` is above the number of poles of `h dx`, which is at least that of
//!    `v`.
//!
//! Scale the `uᵢ` to be units at the generic point of the special fiber.
//! Then all `uᵢ′/uᵢ` are integral there, and so is `v′`. If `v` were not,
//! even after subtracting a constant, then a multiple `v₀` of it would have
//! a reduction that is not constant with the derivative zero, a `p`-th power,
//! which has at least `p` poles; but a reduction has at most as many poles as
//! `v₀`. So everything reduces, and as the degree of the residue field
//! divides `f`, the identity holds modulo `p`. It is checked over the prime
//! field, where `h` has its coefficients.
//!
//! Places of `L` of degree 1 alone are not enough: for the differential of the
//! second kind `x y² dx` on `y³ = x³ + 1` the identity holds modulo 7 and 13,
//! and it fails modulo 5.
//!
//! Some true claims can't be confirmed this way at any prime. On
//! `y³ = −x³ + 3 x² − 1`, no differential `f y² dx` with `f` in `x` alone is
//! without poles. So modulo each prime, one with only simple poles is a sum of
//! logarithms. But `(2 − 3 x)/(x − 2) y² dx` has no elementary integral: the
//! divisor of its residues has the order 21 modulo 61 and 9 modulo 73.
//!
//! **Orders.** So each place where the identity fails shows that there is no
//! elementary integral or that `p` divides an `mᵢ`. Torsion is injective at a
//! place of good reduction over `q`, so by Weil's bound
//! `mᵢ ≤ (1 + √q)^(2g)`. When the product of the primes with a failure is
//! larger than the product of these bounds, the first case is proved.
//!
//! **Letters.** A place first puts a number in for each letter and then
//! reduces modulo a prime. Both steps are as above; in the first one the
//! kernel of `D` consists of constants only. This is about independent
//! letters, like the first proof.

use crate::algebra::{Algebra, Extension, over_common_denominator};
use crate::cleared::Cleared;
use crate::error::{Error, Result};
use crate::field::{AlgebraicExtension, BaseField, Field, PrimeField};
use crate::fraction::Fraction;
use crate::function_field::{FunctionField, map_polynomial};
use crate::linear;
use crate::model::AlgebraicIntegrand;
use crate::polynomial::{self, Polynomial};
use crate::torsion::{GoodReductions, ReducedCurve};

/// Places without a failure before this gives up. On an elliptic curve the
/// identity holds for a differential without poles at half of the primes if
/// there is complex multiplication.
const PLACES: usize = 60;

/// The curve of an integrand and the constants in its residues.
pub(crate) struct Residual<'a, K: Field> {
    pub(crate) curve: &'a FunctionField<K>,
    /// The curve's coordinate is `1/(x − center)` if there is one.
    pub(crate) center: Option<&'a K::Element>,
    /// A normal field that contains the residues.
    pub(crate) constants: &'a AlgebraicExtension<K>,
    /// A basis over ℤ of the group of the residues.
    pub(crate) basis: &'a [Polynomial<K::Element>],
}

/// Whether the proof succeeds that `integrand` has no elementary integral.
/// `false` says nothing. The primes go up to `largest`; the work at a prime
/// grows with its square.
pub(crate) fn is_confirmed<K: BaseField>(
    integrand: &AlgebraicIntegrand<K::Element>,
    residual: &Residual<'_, K>,
    largest: u64,
) -> Result<bool> {
    let places = || GoodReductions::new(residual.curve, residual.constants, largest);
    let Some(smallest) = places()?.next().transpose()? else {
        return Ok(false);
    };
    let size = smallest.place.prime as f64;
    let classes = residual.curve.genus()? * residual.basis.len();
    // Logarithms, with room for rounding.
    let needed = classes as f64 * (1.0 + size + 2.0 * size.sqrt()).ln() * 1.000_001;
    let mut known = 0.0;
    let mut holding = 0;
    let mut last = 0;
    // The curve needs a good reduction, but the constants need no image in
    // the prime field.
    let base = AlgebraicExtension::trivial(residual.curve.constants().clone());
    let places = GoodReductions::new(residual.curve, &base, largest)?;
    for place in places.above_prime(poles(residual.curve.constants(), integrand)? as u64) {
        let place = place?;
        if place.place.prime == last {
            // Another point for the letters.
            continue;
        }
        match identity_holds_at(&place, integrand, residual)? {
            None => {}
            Some(true) => {
                holding += 1;
                if holding == PLACES {
                    return Ok(false);
                }
            }
            Some(false) => {
                last = place.place.prime;
                known += (last as f64).ln();
                if known > needed {
                    return Ok(true);
                }
            }
        }
    }
    Ok(false)
}

/// At least the number of poles of `h dx`.
///
/// A rational function of degree `m` has `n m` poles on the curve, `dx` has
/// at most `2 n`, and a root of `yᵈ = Σ rⱼ yʲ` has its poles among those of
/// the `rⱼ`, with at most their order.
fn poles<K: Field>(k: &K, integrand: &AlgebraicIntegrand<K::Element>) -> Result<usize> {
    let size = integrand.coefficients.len();
    // Of several rational functions together.
    let of_rational = |values: &[Fraction<K::Element>]| -> Result<usize> {
        let (numerators, below) = over_common_denominator(k, values)?;
        let degrees = numerators.iter().map(Polynomial::degree_or_zero);
        Ok(size * degrees.fold(below.degree_or_zero(), usize::max))
    };
    // Of the monomials so far together.
    let mut of_monomials = 0;
    for Extension { degree, power } in &integrand.extensions {
        let of_roots = of_rational(power)? + of_monomials;
        of_monomials += (degree - 1) * of_roots;
    }
    Ok(of_rational(&integrand.coefficients)? + of_monomials + 2 * size)
}

/// Whether the identity holds at one place; `None` if a condition for it
/// fails there.
fn identity_holds_at<K: BaseField>(
    place: &ReducedCurve<'_, K>,
    integrand: &AlgebraicIntegrand<K::Element>,
    residual: &Residual<'_, K>,
) -> Result<Option<bool>> {
    // With an integral center, both coordinates have the same generic point
    // of the special fiber.
    if let Some(center) = residual.center
        && place.of_base(center)?.is_none()
    {
        return Ok(None);
    }
    // The generator of `L` is integral if its modulus is.
    for value in residual.basis.iter().chain([residual.constants.modulus()]) {
        for c in value.coefficients() {
            if place.of_base(c)?.is_none() {
                return Ok(None);
            }
        }
    }
    let k = place.curve.constants();
    let mut extensions = Vec::with_capacity(integrand.extensions.len());
    for extension in &integrand.extensions {
        let Some(power) = reduced(place, &extension.power)? else {
            return Ok(None);
        };
        extensions.push(Extension {
            degree: extension.degree,
            power,
        });
    }
    let Some(coefficients) = reduced(place, &integrand.coefficients)? else {
        return Ok(None);
    };
    let integrand = AlgebraicIntegrand {
        extensions,
        coefficients,
    };
    identity_holds(k, &integrand, residual.constants.degree())
}

/// Whether `C^(f+1) (h) = C(h)` for the integrand `h` and the degree `f`;
/// `None` if an equation has a repeated root.
///
/// It holds for every derivative of a sum of an algebraic function and
/// multiples of logarithms with coefficients in the field of `pᶠ` elements.
pub fn identity_holds(
    k: &PrimeField<'_>,
    integrand: &AlgebraicIntegrand<u64>,
    degree: usize,
) -> Result<Option<bool>> {
    let h = &integrand.coefficients;
    // One root costs far less than the general case.
    if let Some((root, radicand)) = integrand.as_root() {
        if (root as u64).is_multiple_of(k.prime()) {
            return Ok(None);
        }
        return returns(h, degree, |h| operator_on_root(k, root, radicand, h)).map(Some);
    }
    let algebra = match Algebra::new(k, &integrand.extensions) {
        Ok(algebra) => algebra,
        Err(Error::InvalidInput(_)) => return Ok(None),
        Err(error) => return Err(error),
    };
    let cleared = Cleared::new(k, &algebra)?;
    returns(h, degree, |h| operator(k, &algebra, &cleared, h)).map(Some)
}

/// Whether `degree` more steps lead from `C(h)` back to it.
fn returns(
    h: &[Fraction<u64>],
    degree: usize,
    operator: impl Fn(&[Fraction<u64>]) -> Result<Vec<Fraction<u64>>>,
) -> Result<bool> {
    let first = operator(h)?;
    let mut last = operator(&first)?;
    for step in 1..degree {
        if last == first && degree.is_multiple_of(step) {
            return Ok(true);
        }
        last = operator(&last)?;
    }
    Ok(last == first)
}

fn reduced<K: BaseField>(
    place: &ReducedCurve<'_, K>,
    values: &[Fraction<K::Element>],
) -> Result<Option<Vec<Fraction<u64>>>> {
    let k = place.curve.constants();
    let image = |c: &K::Element| place.of_base(c);
    let mut result = Vec::with_capacity(values.len());
    for value in values {
        let (Some(above), Some(below)) = (
            map_polynomial(k, value.numerator(), &image)?,
            map_polynomial(k, value.denominator(), &image)?,
        ) else {
            return Ok(None);
        };
        // The denominator is monic.
        result.push(Fraction::new(k, above, below)?);
    }
    Ok(Some(result))
}

/// `C(h) = w` with `wᵖ = −D^(p−1) h` for `h = Σ hⱼ yʲ` and `yⁿ = A/B`, `p` not a
/// divisor of `n`.
///
/// With `i p = e n + j`, `yʲ = (B/A)ᵉ (yⁱ)ᵖ`, and the `p`-th powers are
/// constants of `D`, so the coefficient of `yⁱ` in `w` is that of the rational
/// function `hⱼ Bᵉ/Aᵉ = hⱼ Bᵉ A^(p−e)/Aᵖ`.
fn operator_on_root(
    k: &PrimeField<'_>,
    degree: usize,
    radicand: &Fraction<u64>,
    h: &[Fraction<u64>],
) -> Result<Vec<Fraction<u64>>> {
    let prime = usize::try_from(k.prime()).map_err(|_| Error::Internal("a large prime"))?;
    let mut result = Vec::with_capacity(degree);
    for i in 0..degree {
        let (e, j) = (i * prime / degree, i * prime % degree);
        let own = &h[j];
        if own.is_zero() {
            result.push(own.clone());
            continue;
        }
        let of_denominator = polynomial::power(k, radicand.denominator(), e)?;
        let (factor, below) = if e == 0 {
            (Polynomial::one(k), Polynomial::one(k))
        } else {
            (
                polynomial::power(k, radicand.numerator(), prime - e)?,
                radicand.numerator().clone(),
            )
        };
        let factor = polynomial::multiply(k, &factor, &of_denominator)?;
        let numerator = polynomial::multiply(k, own.numerator(), &factor)?;
        let value = operator_on_fraction(k, prime, &numerator, own.denominator())?;
        result.push(Fraction::new(
            k,
            value,
            polynomial::multiply(k, own.denominator(), &below)?,
        )?);
    }
    Ok(result)
}

/// `q w` with `wᵖ = −D^(p−1) (a/q)` for a rational function.
///
/// `−D^(p−1)` maps `x^(p j + p − 1)` to `x^(p j)` and the other powers between
/// them to zero, and `a/q = (a q(x)ᵖ/q)/q(x)ᵖ` with `q(x)ᵖ = q(xᵖ)`.
fn operator_on_fraction(
    k: &PrimeField<'_>,
    prime: usize,
    a: &Polynomial<u64>,
    q: &Polynomial<u64>,
) -> Result<Polynomial<u64>> {
    let mut power = vec![0; q.degree_or_zero() * prime + 1];
    for (slot, c) in power.iter_mut().step_by(prime).zip(q.coefficients()) {
        *slot = *c;
    }
    let others = polynomial::divide_exact(k, &Polynomial::new(k, power), q)?;
    let product = polynomial::multiply(k, a, &others)?;
    let coefficients = product.coefficients().iter();
    Ok(Polynomial::new(
        k,
        coefficients
            .skip(prime - 1)
            .step_by(prime)
            .copied()
            .collect(),
    ))
}

/// The element `W` without a denominator with
/// `D^(p−1) (H/q) = E W/(E q)ᵖ`, where `E` is the denominator of the
/// derivatives.
///
/// `qᵖ` is a constant of `D`, so this is the derivative of `q^(p−1) H` over
/// it, and `D (w/Eʲ) = (E w′ − j E′ w)/E^(j+1)`.
fn repeated_derivative(
    k: &PrimeField<'_>,
    algebra: &Cleared<u64>,
    numerators: Vec<Polynomial<u64>>,
    denominator: &Polynomial<u64>,
) -> Result<Vec<Polynomial<u64>>> {
    let steps = usize::try_from(k.prime() - 1).map_err(|_| Error::Internal("a large prime"))?;
    let factor = polynomial::power(k, denominator, steps)?;
    let mut value = Vec::with_capacity(numerators.len());
    for entry in &numerators {
        value.push(polynomial::multiply(k, entry, &factor)?);
    }
    let slope = polynomial::derivative(k, algebra.derivative_denominator())?;
    for step in 0..k.prime() - 1 {
        k.run().check()?;
        let correction = polynomial::scale(k, &slope, &k.negate(&step)?)?;
        let mut next = algebra.derivative(k, &value)?;
        for (slot, entry) in next.iter_mut().zip(&value) {
            let term = polynomial::multiply(k, &correction, entry)?;
            *slot = polynomial::add(k, slot, &term)?;
        }
        value = next;
    }
    Ok(value)
}

/// `C(h) = w` with `wᵖ = −D^(p−1) h`.
///
/// The coordinates of `wᵖ = Σ wᵢ(x)ᵖ eᵢᵖ` with respect to the `p`-th powers
/// of the monomials are the `p`-th powers of those of `w`.
fn operator(
    k: &PrimeField<'_>,
    algebra: &Algebra<u64>,
    cleared: &Cleared<u64>,
    h: &[Fraction<u64>],
) -> Result<Vec<Fraction<u64>>> {
    let (numerators, denominator) = over_common_denominator(k, h)?;
    let last = repeated_derivative(k, cleared, numerators, &denominator)?;
    if last.iter().all(Polynomial::is_zero) {
        return Ok(vec![Fraction::zero(k); h.len()]);
    }
    let prime = usize::try_from(k.prime()).map_err(|_| Error::Internal("a large prime"))?;
    // −E W = (E q w)ᵖ.
    let slope_denominator = cleared.derivative_denominator();
    let mut right = Vec::with_capacity(last.len());
    for entry in &last {
        let product = polynomial::multiply(k, entry, slope_denominator)?;
        right.push(polynomial::negate(k, &product)?);
    }
    let size = algebra.dimension();
    let mut columns = Vec::with_capacity(size);
    for index in 0..size {
        columns.push(power_of_monomial(k, algebra, index, prime)?);
    }
    let all: Vec<Fraction<u64>> = (0..size)
        .flat_map(|row| columns.iter().map(move |column| column[row].clone()))
        .collect();
    let (entries, below) = over_common_denominator(k, &all)?;
    let rows: Vec<Vec<Polynomial<u64>>> = entries.chunks(size).map(<[_]>::to_vec).collect();
    let found = linear::solve(k, &rows, &right)?
        .ok_or(Error::Internal("powers of the monomials are dependent"))?;
    let scale = polynomial::multiply(k, slope_denominator, &denominator)?;
    let mut root = Vec::with_capacity(size);
    for entry in &found.solution {
        let power = Fraction::new(
            k,
            polynomial::multiply(k, entry, &below)?,
            found.determinant.clone(),
        )?;
        root.push(Fraction::new(
            k,
            root_of_polynomial(k, power.numerator(), prime)?,
            polynomial::multiply(
                k,
                &root_of_polynomial(k, power.denominator(), prime)?,
                &scale,
            )?,
        )?);
    }
    Ok(root)
}

fn power_of_monomial(
    k: &PrimeField<'_>,
    algebra: &Algebra<u64>,
    index: usize,
    exponent: usize,
) -> Result<Vec<Fraction<u64>>> {
    let mut result = algebra.monomial(k, 0);
    let mut square = algebra.monomial(k, index);
    let mut remaining = exponent;
    while remaining > 0 {
        if remaining % 2 == 1 {
            result = algebra.multiply(k, &result, &square)?;
        }
        remaining /= 2;
        if remaining > 0 {
            square = algebra.multiply(k, &square, &square)?;
        }
    }
    Ok(result)
}

/// The `p`-th root of `a(xᵖ) = a(x)ᵖ`.
fn root_of_polynomial(
    k: &PrimeField<'_>,
    p: &Polynomial<u64>,
    prime: usize,
) -> Result<Polynomial<u64>> {
    let coefficients = p.coefficients();
    let between = |(power, c): (usize, &u64)| power % prime != 0 && *c != 0;
    if coefficients.iter().enumerate().any(between) {
        return Err(Error::Internal("a derivative is not a power"));
    }
    Ok(Polynomial::new(
        k,
        coefficients.iter().step_by(prime).copied().collect(),
    ))
}
