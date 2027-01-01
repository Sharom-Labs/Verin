//! Integrals with letters, and what they say about values of the letters.
//!
//! [`integrate`](crate::integrate) over `ℚ(a, b, …)` answers for letters
//! that are independent of each other. Three kinds of answers carry over to
//! numbers in three ways.
//!
//! - **An integral.** Near a point where the integral, the integrand, and
//!   the algebraic functions are defined, all of them are analytic in the
//!   variable and the letters together. Their identity holds for letters in
//!   general position, so by continuity at every such point. The conditions
//!   are exactly that nothing becomes undefined: see [`Condition`].
//! - **A differential of the first or second kind is left.** The proof is a
//!   computation that takes the same path at every value where no element
//!   vanishes that was found to be different from zero
//!   ([`ParameterField`]). Outside the zeros of those polynomials there is
//!   no elementary integral. On them nothing is said; for one letter the
//!   rational ones among them are computed one by one.
//! - **A class that is not torsion.** This says nothing about any value.
//!   Torsion specializes injectively, but a class of infinite order can
//!   become torsion, and for infinitely many algebraic values it does as a
//!   rule. Silverman's theorem (1983, theorem C) makes specialization
//!   injective for all values of large height if the Jacobian variety has no
//!   constant part, with a bound that is not computed here, and its
//!   hypothesis is not checked here. So the answer is [`Validity::Letters`],
//!   and a value has to be put in before integrating: [`at_values`].

mod conditions;

use verin_arithmetic::Rational;
use verin_polynomials::MultivariateIntegerPolynomial;

use crate::algebra::Extension;
use crate::error::{Error, Result};
use crate::field::{Field, ParameterField, ParameterFraction, RationalField};
use crate::fraction::Fraction;
use crate::integrate::integrate;
use crate::model::AlgebraicIntegrand;
use crate::outcome::{Integral, Limits, Obstruction};
use crate::polynomial::Polynomial;

pub use conditions::Condition;

pub type WithLetters = AlgebraicIntegrand<ParameterFraction>;

pub struct ParametricIntegral<'r> {
    pub integral: Integral<ParameterField<'r>>,
    pub validity: Validity,
}

/// For which values of the letters an answer holds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Validity {
    /// For all that satisfy every condition. Nothing is said about others.
    Where(Vec<Condition>),
    /// For independent letters only, not for any value.
    Letters,
}

/// Integrates with letters. The field is used for its number of letters and
/// its run.
pub fn integrate_with_letters<'r>(
    k: &ParameterField<'r>,
    integrand: &WithLetters,
    limits: &Limits,
) -> Result<ParametricIntegral<'r>> {
    // A record of its own.
    let k = ParameterField::within(k.shared_budget(), k.letter_count());
    // `1/(a x + 1)` is stored as `(1/a)/(x + 1/a)`. It is defined for
    // `a = 0`, but a computation with the stored coefficients is not.
    let of_extensions = integrand.extensions.iter().flat_map(|e| &e.power);
    for c in of_extensions.chain(&integrand.coefficients) {
        for part in [c.numerator(), c.denominator()] {
            for entry in part.coefficients() {
                k.record_input(entry);
            }
        }
    }
    let integral = integrate(&k, integrand, limits)?;
    let validity = match &integral {
        Integral::Elementary(found) => {
            Validity::Where(conditions::of_integral(&k, integrand, found)?)
        }
        Integral::NotElementary(Obstruction::FirstKind | Obstruction::SecondKind) => {
            match k.recorded()? {
                Some(polynomials) => {
                    let mut all: Vec<Condition> =
                        polynomials.into_iter().map(Condition::nonzero).collect();
                    all.extend(conditions::of_integrand(&k, integrand)?);
                    Validity::Where(conditions::simplified(&k, all)?)
                }
                None => Validity::Letters,
            }
        }
        Integral::NotElementary(Obstruction::NotTorsion(_)) | Integral::Incomplete(_) => {
            Validity::Letters
        }
    };
    Ok(ParametricIntegral { integral, validity })
}

/// The integrand with rational numbers for the letters; `None` when a
/// coefficient is undefined there or an algebraic function becomes zero.
///
/// A coefficient `N/D` is taken in lowest terms over `ℤ[a, b, …]`, so a
/// common factor of `N` and `D` in the letters is no obstacle.
pub fn at_values(
    k: &ParameterField<'_>,
    rationals: &RationalField<'_>,
    integrand: &WithLetters,
    values: &[Rational],
) -> Result<Option<AlgebraicIntegrand>> {
    if values.len() != k.letter_count() {
        return Err(Error::InvalidInput("each letter needs one value"));
    }
    let all = |coordinates: &[Fraction<ParameterFraction>]| -> Result<Option<Vec<_>>> {
        let mut result = Vec::with_capacity(coordinates.len());
        for c in coordinates {
            match value_of(k, rationals, c, values)? {
                Some(c) => result.push(c),
                None => return Ok(None),
            }
        }
        Ok(Some(result))
    };
    let mut extensions = Vec::with_capacity(integrand.extensions.len());
    for extension in &integrand.extensions {
        let Some(power) = all(&extension.power)? else {
            return Ok(None);
        };
        if power.iter().all(Fraction::is_zero) {
            return Ok(None);
        }
        extensions.push(Extension {
            degree: extension.degree,
            power,
        });
    }
    Ok(
        all(&integrand.coefficients)?.map(|coefficients| AlgebraicIntegrand {
            extensions,
            coefficients,
        }),
    )
}

fn value_of(
    k: &ParameterField<'_>,
    rationals: &RationalField<'_>,
    c: &Fraction<ParameterFraction>,
    values: &[Rational],
) -> Result<Option<Fraction<Rational>>> {
    let (above, below) = conditions::primitive(k, c)?;
    let value = |p: &[MultivariateIntegerPolynomial]| -> Result<Polynomial<Rational>> {
        let mut coefficients = Vec::with_capacity(p.len());
        for c in p {
            coefficients.push(crate::field::evaluate(c, values, k.run())?);
        }
        Ok(Polynomial::new(rationals, coefficients))
    };
    let below = value(&below)?;
    if below.is_zero() {
        return Ok(None);
    }
    Fraction::new(rationals, value(&above)?, below).map(Some)
}

/// What happens at the values of one letter that a [`Validity::Where`]
/// leaves out.
pub struct Exceptions<'r> {
    /// The rational ones, each with the integral there.
    pub values: Vec<(Rational, AtValue<'r>)>,
    /// Irreducible polynomials of degree above 1 whose roots are the
    /// others. Nothing is said about them.
    pub undecided: Vec<MultivariateIntegerPolynomial>,
}

pub enum AtValue<'r> {
    /// The integrand is undefined for this value.
    Undefined,
    Integral(Box<Integral<RationalField<'r>>>),
}

/// The exceptional values of the only letter. `None` with more letters, and
/// when the answer makes no statement about values.
///
/// The answer where its conditions hold and these values together cover
/// every rational value of the letter: an undecided polynomial has no
/// rational root.
pub fn exceptions<'r>(
    k: &ParameterField<'r>,
    integrand: &WithLetters,
    validity: &Validity,
    limits: &Limits,
) -> Result<Option<Exceptions<'r>>> {
    let (Validity::Where(conditions), 1) = (validity, k.letter_count()) else {
        return Ok(None);
    };
    let rationals = RationalField::within(k.shared_budget());
    let mut result = Exceptions {
        values: Vec::new(),
        undecided: Vec::new(),
    };
    for p in conditions.iter().flat_map(Condition::polynomials) {
        k.run().check()?;
        let Some(value) = conditions::only_root(k, p)? else {
            if !result.undecided.contains(p) {
                result.undecided.push(p.clone());
            }
            continue;
        };
        if result.values.iter().any(|(known, _)| *known == value) {
            continue;
        }
        let point = std::slice::from_ref(&value);
        let found = match at_values(k, &rationals, integrand, point)? {
            Some(integrand) => {
                AtValue::Integral(Box::new(integrate(&rationals, &integrand, limits)?))
            }
            None => AtValue::Undefined,
        };
        result.values.push((value, found));
    }
    Ok(Some(result))
}
