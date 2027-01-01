//! Integrals with error functions, exponential integrals, polylogarithms,
//! and, over sines and cosines, sine, cosine, and Fresnel integrals, for
//! what has no elementary integral.
//!
//! A level of the tower that fails is searched for terms whose derivatives
//! can be taken away so that the rest is elementary. The search finds the
//! candidates from poles and residues; linear algebra then decides which
//! combinations occur.
//!
//! What a failure means is a separate matter. Singer, Saunders, and
//! Caviness, *An extension of Liouville's theorem on integration in finite
//! terms*, SIAM J. Comput. 14 (1985), describe every integral that uses
//! elementary functions, error functions, and logarithmic integrals. From
//! that theorem the searches in [`exponential`] and [`logarithmic`] are
//! complete over ℚ(x) and one `exp(u)`, or one `log(u)` with `u` no power;
//! [`is_decided_class`] states those cases, and only there is a failure
//! called a proof. Cherry, *Integration in finite terms with special
//! functions: the error function*, J. Symb. Comput. 1 (1985), and *...: the
//! logarithmic integral*, SIAM J. Comput. 15 (1986), decide more towers.
//!
//! Nothing is claimed for polylogarithms. Baddoura, *Integration in finite
//! terms with elementary functions and dilogarithms*, J. Symb. Comput. 41
//! (2006), gives the form of such integrals, but no search here follows it
//! completely.
mod circular;
mod exponential;
mod logarithmic;
mod write;
pub(super) use write::Writing;

use super::reduce::powers;
use super::*;
use crate::field::ExtensionField;

type RealTower<'a, 'c, 'w> = Tower<'a, K<'c, 'w>>;

/// A part of an answer that is not elementary. All fields but arguments,
/// roots, and monomials are constants.
#[derive(Clone)]
pub(super) enum Term {
    /// `coefficient · exp(−shift) · Ei(argument)`, where
    /// `exp(argument) = exp(shift) · monomial`.
    ExponentialIntegral {
        coefficient: F,
        monomial: F,
        argument: F,
        shift: F,
    },
    /// `Σ c(τ) · exp(τ) · Ei(phase − τ)` over the roots `τ` of a monic
    /// irreducible polynomial, with `c(τ) = Σ weights[k] τᵏ` and
    /// `exp(phase) = monomial`.
    ConjugateIntegrals {
        minimal: P,
        weights: Vec<F>,
        monomial: F,
        phase: F,
    },
    /// `coefficient · ∫ monomial · D(root)`, where
    /// `exp(square · root²) = exp(shift) · monomial`.
    ErrorFunction {
        coefficient: F,
        monomial: F,
        root: F,
        square: F,
        shift: F,
    },
    /// `Σₖ (−1)^(k+1) weights[k] Li_(k+1)(argument)`, where the argument is
    /// a constant times an exponential of the given rate, and the
    /// derivative of each weight is the rate times the next one.
    Polylogarithms {
        argument: F,
        rate: F,
        weights: Vec<F>,
    },
    /// `∫ residue · t/(x − pole)` for the generator `t = log(u)` of the
    /// given axis, where `u` is a constant times `Π (x − a)^m`.
    Dilogarithms {
        axis: usize,
        residue: F,
        pole: F,
        factors: Vec<(F, i64)>,
    },
    /// `∫ (cosine · cos(w) + sine · sin(w)) Dz` for the phase
    /// `w = 2 · harmonic · v`, where `tan(v)` is the generator of the given
    /// axis.
    Circular {
        axis: usize,
        harmonic: usize,
        cosine: F,
        sine: F,
        shift: F,
        kind: Circular,
    },
}

#[derive(Clone)]
pub(super) enum Circular {
    /// `Dz = D(argument)/argument` with `argument = w + shift`.
    Integral { argument: F },
    /// `z = root` with `square · root² = w + shift`; the square is rational.
    Fresnel { square: F, root: F },
}

impl Term {
    /// The derivative in the field of the tower, after a check of all that
    /// the description of this term promises; `None` if the check fails.
    pub(super) fn checked_derivative(
        &self,
        tower: &RealTower<'_, '_, '_>,
    ) -> Result<Option<F>, Error> {
        let k = tower.field;
        let constant = |f: &F| tower.letters.is_constant(f);
        // D(exponent) · monomial = D(monomial).
        let is_exponential = |monomial: &F, exponent: &F| -> Result<bool, Error> {
            let left = k.multiply(&tower.derive(exponent)?, monomial)?;
            Ok(!k.is_zero(monomial) && left == tower.derive(monomial)?)
        };
        Ok(match self {
            Self::ExponentialIntegral {
                coefficient,
                monomial,
                argument,
                shift,
            } => {
                if !constant(coefficient)
                    || !constant(shift)
                    || k.is_zero(argument)
                    || !is_exponential(monomial, argument)?
                {
                    return Ok(None);
                }
                let slope = k.divide(&tower.derive(argument)?, argument)?;
                Some(k.multiply(&k.multiply(coefficient, monomial)?, &slope)?)
            }
            Self::ConjugateIntegrals {
                minimal,
                weights,
                monomial,
                phase,
            } => {
                if !minimal.coefficients().iter().chain(weights).all(constant)
                    || weights.len() != minimal.degree_or_zero()
                    || !is_exponential(monomial, phase)?
                {
                    return Ok(None);
                }
                let mut sum = k.zero();
                let traces = conjugate_traces(k, phase, &tower.derive(phase)?, minimal)?;
                for (weight, trace) in weights.iter().zip(&traces) {
                    sum = k.add(&sum, &k.multiply(weight, trace)?)?;
                }
                Some(k.multiply(monomial, &sum)?)
            }
            Self::ErrorFunction {
                coefficient,
                monomial,
                root,
                square,
                shift,
            } => {
                let exponent = k.multiply(square, &k.multiply(root, root)?)?;
                if !constant(coefficient)
                    || !constant(shift)
                    || !constant(square)
                    || k.is_zero(square)
                    || !is_exponential(monomial, &exponent)?
                {
                    return Ok(None);
                }
                Some(k.multiply(&k.multiply(coefficient, monomial)?, &tower.derive(root)?)?)
            }
            Self::Polylogarithms {
                argument,
                rate,
                weights,
            } => {
                let Some(first) = weights.first() else {
                    return Ok(None);
                };
                let complement = k.subtract(&k.one(), argument)?;
                if k.is_zero(&complement)
                    || tower.derive(argument)? != k.multiply(rate, argument)?
                {
                    return Ok(None);
                }
                for (i, weight) in weights.iter().enumerate() {
                    let next = weights.get(i + 1).cloned().unwrap_or_else(|| k.zero());
                    if tower.derive(weight)? != k.multiply(rate, &next)? {
                        return Ok(None);
                    }
                }
                let slope = k.divide(&k.multiply(rate, argument)?, &complement)?;
                Some(k.negate(&k.multiply(first, &slope)?)?)
            }
            Self::Dilogarithms {
                axis,
                residue,
                pole,
                factors,
            } => {
                let x = k.parameter(0)?;
                let mut rate = k.zero();
                for (a, m) in factors {
                    if !constant(a) {
                        return Ok(None);
                    }
                    let term = k.divide(&k.integer(*m)?, &k.subtract(&x, a)?)?;
                    rate = k.add(&rate, &term)?;
                }
                let generator = &tower.generators[*axis];
                if !constant(residue)
                    || !constant(pole)
                    || generator.kind != Kind::Primitive
                    || generator.rate != rate
                {
                    return Ok(None);
                }
                let t = k.multiply(residue, &k.parameter(*axis)?)?;
                Some(k.divide(&t, &k.subtract(&x, pole)?)?)
            }
            Self::Circular {
                axis,
                harmonic,
                cosine,
                sine,
                shift,
                kind,
            } => {
                let generator = &tower.generators[*axis];
                let slope = k.multiply(&generator.rate, &k.integer(2 * *harmonic as i64)?)?;
                let (shifted, motion) = match kind {
                    Circular::Integral { argument } => {
                        if k.is_zero(argument) {
                            return Ok(None);
                        }
                        let motion = k.divide(&tower.derive(argument)?, argument)?;
                        (argument.clone(), motion)
                    }
                    Circular::Fresnel { square, root } => {
                        if k.is_zero(square) || !constant(square) {
                            return Ok(None);
                        }
                        let shifted = k.multiply(square, &k.multiply(root, root)?)?;
                        (shifted, tower.derive(root)?)
                    }
                };
                if generator.kind != Kind::Tangent
                    || ![cosine, sine, shift].into_iter().all(constant)
                    || tower.derive(&shifted)? != slope
                {
                    return Ok(None);
                }
                let [cos, sin] = circular::waves(k, *axis, *harmonic)?;
                let wave = k.add(&k.multiply(cosine, &cos)?, &k.multiply(sine, &sin)?)?;
                Some(k.multiply(&wave, &motion)?)
            }
        })
    }

    /// Elements whose being nonzero the term needs at special values of the
    /// letters, besides its denominators. `Ei` and `Ci` have a pole at 0:
    /// `Ei(a x)` says nothing of `exp(a x)/x` at `a = 0`.
    pub(super) fn divisors(&self, k: &K<'_, '_>) -> Result<Vec<F>, Error> {
        Ok(match self {
            Self::ExponentialIntegral { argument, .. }
            | Self::Circular {
                kind: Circular::Integral { argument },
                ..
            } => vec![argument.clone()],
            Self::ConjugateIntegrals { minimal, phase, .. } => {
                vec![evaluate(k, minimal, phase)?]
            }
            Self::ErrorFunction { square, .. } => vec![square.clone()],
            Self::Dilogarithms { pole, factors, .. } => factors
                .iter()
                .filter(|(a, _)| a != pole)
                .map(|(a, _)| k.subtract(a, pole))
                .collect::<Result<_, _>>()?,
            _ => Vec::new(),
        })
    }

    /// Whether [`Term::write`] has a form for it. Two conjugate constants
    /// are written with a square root if they are real.
    pub(super) fn has_form(&self, k: &K<'_, '_>) -> Result<bool, Error> {
        let Self::ConjugateIntegrals { minimal, .. } = self else {
            return Ok(true);
        };
        let discriminant = quarter_discriminant(k, minimal)?;
        Ok(minimal.degree() == Some(2)
            && k.as_rational(&discriminant).is_some_and(|d| d.signum() > 0))
    }

    /// The elements of the term, whose denominators are conditions.
    pub(super) fn elements(&self) -> Vec<&F> {
        match self {
            Self::ExponentialIntegral {
                coefficient,
                argument,
                shift,
                ..
            } => vec![coefficient, argument, shift],
            Self::ConjugateIntegrals {
                minimal,
                weights,
                phase,
                ..
            } => minimal
                .coefficients()
                .iter()
                .chain(weights)
                .chain(std::iter::once(phase))
                .collect(),
            Self::ErrorFunction {
                coefficient,
                root,
                square,
                shift,
                ..
            } => vec![coefficient, root, square, shift],
            Self::Polylogarithms {
                argument, weights, ..
            } => std::iter::once(argument).chain(weights).collect(),
            Self::Dilogarithms {
                residue,
                pole,
                factors,
                ..
            } => [residue, pole]
                .into_iter()
                .chain(factors.iter().map(|(a, _)| a))
                .collect(),
            Self::Circular {
                cosine,
                sine,
                shift,
                kind,
                ..
            } => [cosine, sine, shift]
                .into_iter()
                .chain(match kind {
                    Circular::Integral { argument } => vec![argument],
                    Circular::Fresnel { square, root } => vec![square, root],
                })
                .collect(),
        }
    }
}

/// What a search found at one level.
pub(super) struct Found {
    pub(super) terms: Vec<Term>,
    /// The search was complete for error functions and for exponential and
    /// logarithmic integrals.
    pub(super) complete: bool,
}

/// Terms for the level of the given generator.
pub(super) fn search(tower: &RealTower<'_, '_, '_>, axis: usize, f: &F) -> Outcome<Found> {
    let generator = &tower.generators[axis];
    let mut found = match (generator.kind, &generator.argument) {
        (Kind::Exponential, Some(u)) => exponential::search(tower, axis, f, u)?,
        (Kind::Primitive, Some(u)) => logarithmic::search(tower, axis, f, u)?,
        (Kind::Tangent, Some(v)) => circular::search(tower, axis, f, v)?,
        _ => Found {
            terms: Vec::new(),
            complete: false,
        },
    };
    found.complete &= is_decided_class(tower);
    Ok(found)
}

/// ℚ(x) with one exponential or one logarithm, without letters. The
/// condition on the argument of a logarithm is checked by its search.
///
/// Why this is enough, from the main theorem of Singer, Saunders, and
/// Caviness: an integral of `f` in `F = ℚ̄(x, t)` is `v + Σ c log w` plus
/// sums of `c ∫ exp(−y²) Dy` and `c ∫ Dy/log(y)`, with `v` and `w` in `F`,
/// and with `y` and its exponential or logarithm algebraic over `F`.
///
/// For `t = exp(u)`: if `w` and `exp(w)` are algebraic over `F`, then
/// `w = r u + c` with `r` rational (Rosenlicht, *On Liouville's theory of
/// elementary functions*, Pacific J. Math. 65 (1976)). So `y² = −r u − c`,
/// or `log y = r u + c`. Under `t ↦ λ t`, the part of `f` of degree `j` in
/// `t` uses only the terms with `r = j`, and none has a normal pole in `t`.
/// If `y` is not in `ℚ̄(x)`, then the trace of `Dy` to that field is 0, and
/// so is the contribution of the term. Several constants `c` can make
/// `−j u − c` a square: `x² + 1/x² ∓ 2 = (x ∓ 1/x)²`. There are at most two,
/// because `y² − z²` and `y² − w²` both constant and not 0 describe a curve
/// of genus 1, which has no rational parametrization. So the constants are
/// rational, and then candidates of the search, or a conjugate pair, which
/// the search reports as not complete. The constants of the logarithmic integrals
/// are values of `−j u` at poles of `f`, for otherwise the term has a
/// simple pole that nothing cancels, or `j u + c` has no zeros.
///
/// For `t = log(u)`: likewise `y² = −r t − c`, and then `y` is not in `F`
/// and its trace is 0; or `log y = r t + c` with `y` a constant times `uʳ`.
/// This is in `F` up to trace only for an integer `r` if `u` is no power.
/// Its term is a constant times `uʳ Dt/(t + c/r)`, with one simple pole in
/// `t` at a constant, whose coefficient the search decomposes.
fn is_decided_class(tower: &RealTower<'_, '_, '_>) -> bool {
    tower.generators.len() == 2 && !tower.letters.any()
}

/// `p²/4 − q` for `τ² + p τ + q`.
fn quarter_discriminant(k: &K<'_, '_>, minimal: &P) -> Result<F, Error> {
    let half = k.divide(&minimal.coefficient(k, 1), &k.integer(2)?)?;
    k.subtract(&k.multiply(&half, &half)?, &minimal.coefficient(k, 0))
}

/// `Σ τᵏ Dw/(w − τ)` over the roots `τ` of the minimal polynomial, for `k`
/// below its degree: with rational constants they span the same terms as
/// the single `Dw/(w − τ)` with conjugate constants.
fn conjugate_traces(k: &K<'_, '_>, w: &F, rate: &F, minimal: &P) -> Result<Vec<F>, Error> {
    let extension = ExtensionField::new(k, minimal)?;
    let tau = extension.generator()?;
    let difference = extension.subtract(&extension.embed(w), &tau)?;
    let mut value = extension.divide(&extension.embed(rate), &difference)?;
    let mut found = Vec::with_capacity(minimal.degree_or_zero());
    for _ in 0..minimal.degree_or_zero() {
        found.push(reduce::trace(k, minimal, &value)?);
        value = extension.multiply(&value, &tau)?;
    }
    Ok(found)
}

/// The monic irreducible factors with constant coefficients.
fn constant_factors(tower: &RealTower<'_, '_, '_>, poly: &P) -> Result<Vec<P>, Error> {
    if poly.degree_or_zero() == 0 {
        return Ok(Vec::new());
    }
    Ok(tower
        .field
        .factor_over_integers(poly)?
        .into_iter()
        .filter(|q| {
            q.coefficients()
                .iter()
                .all(|c| tower.letters.is_constant(c))
        })
        .collect())
}

/// The simple poles of `a/d`, `d` squarefree, at constants.
struct ConstantPoles {
    /// For a pole at `t = β` in the field: `β` and the coefficient of
    /// `1/(t − β)`.
    linear: Vec<(F, F)>,
    /// For conjugate poles: the minimal polynomial of `β`, and the
    /// coefficient as a polynomial in `β`.
    conjugate: Vec<(P, P)>,
}

fn constant_poles(tower: &RealTower<'_, '_, '_>, a: &P, d: &P) -> Outcome<ConstantPoles> {
    let k = tower.field;
    if d.degree_or_zero() > LARGEST_RESULTANT {
        return Err(Stop::Unsupported);
    }
    let slope = p::derivative(k, d)?;
    let mut poles = ConstantPoles {
        linear: Vec::new(),
        conjugate: Vec::new(),
    };
    for factor in constant_factors(tower, d)? {
        if factor.degree_or_zero() == 1 {
            let pole = k.negate(&factor.coefficient(k, 0))?;
            let coefficient = k.divide(&evaluate(k, a, &pole)?, &evaluate(k, &slope, &pole)?)?;
            poles.linear.push((pole, coefficient));
            continue;
        }
        let extension = ExtensionField::new(k, &factor)?;
        let reduce = |poly: &P| p::divide_with_remainder(k, poly, &factor).map(|(_, r)| r);
        let coefficient = extension.divide(&reduce(a)?, &reduce(&slope)?)?;
        poles.conjugate.push((factor, coefficient));
    }
    Ok(poles)
}
