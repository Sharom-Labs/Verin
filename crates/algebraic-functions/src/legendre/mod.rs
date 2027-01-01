//! Integrals `∫ R(x) dx/√P(x)` for a cubic or quartic `P` over ℚ in Legendre's
//! elliptic integrals of the three kinds, on the real intervals where
//! `P > 0`. An optional answer where no elementary integral exists.
//!
//! The steps are those of Labahn and Mutrie, "Reduction of elliptic
//! integrals to Legendre normal form" (1997), with the substitution found
//! from a fixed point instead of a factorization:
//!
//! 1. `coordinate`: an involution of the line that permutes the four
//!    branch points in pairs has two fixed points, roots of a polynomial
//!    of degree at most 6. In the coordinate `v` with the fixed points at 0
//!    and ∞, `dx/√P = ± dv/√G(v²)` with a quadratic `G`.
//! 2. `reduction`: in `V = v²` the even part of the integrand is reduced
//!    to `1`, `V`, and `1/(V − n)`, and the odd part to elementary
//!    functions, by derivatives of `h(V) √G` and `v h(V) √G`.
//! 3. `normal`: `sin φ` as a function of `v` that increases from −1 to 1
//!    on a whole interval, so the amplitude never leaves the principal
//!    strip, and no formula has to be continued across a jump.
//!
//! Every form is checked by differentiation ([`LegendreForm::verify`]).
//!
//! The constants are in `ℚ(p, √D)` with the fixed point `p`. Poles of `R`
//! outside that field are refused.

mod certificate;
mod coordinate;
mod even;
mod normal;
mod real_numbers;
mod reduction;

use verin_arithmetic::Rational;

use crate::error::{Error, Result};
use crate::field::{BaseField, Field, RationalField};
use crate::fraction::Fraction;
use crate::polynomial::{self, Polynomial};

pub use coordinate::Coordinate;
pub use even::{EvenForms, Interval, even_forms};
pub use normal::{ElementaryTerm, Kind, Piece};
pub use real_numbers::{Number, NumberTower, RealNumbers};

/// An integral in Legendre's normal forms.
#[derive(Clone)]
pub struct LegendreForm<'r> {
    pub numbers: RealNumbers<'r>,
    /// One for each part of the line, each with its own constant of
    /// integration: together they cover all points where `P > 0` and the
    /// integrand is finite, except a point where
    /// [`Piece::coordinate`] is infinite.
    pub pieces: Vec<Piece<Number>>,
}

/// Why there is no form.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The radicand is not a square-free cubic or quartic.
    Radicand,
    /// The radicand has no positive values.
    NowherePositive,
    /// The integrand has poles at the roots of this polynomial, which are
    /// not in the field of the substitution.
    Poles(Polynomial<Rational>),
}

/// `∫ R dx/√P`.
pub fn legendre_form<'r>(
    k: &RationalField<'r>,
    integrand: &Fraction<Rational>,
    radicand: &Polynomial<Rational>,
) -> Result<std::result::Result<LegendreForm<'r>, Refusal>> {
    let derivative = polynomial::derivative(k, radicand)?;
    if !matches!(radicand.degree(), Some(3 | 4))
        || !polynomial::gcd(k, radicand, &derivative)?.is_constant()
    {
        return Ok(Err(Refusal::Radicand));
    }
    let Some((numbers, charts)) = coordinate::charts(k, radicand)? else {
        return Ok(Err(Refusal::NowherePositive));
    };
    let poles = match poles(k, &numbers, integrand)? {
        Ok(poles) => poles,
        Err(factor) => return Ok(Err(Refusal::Poles(factor))),
    };
    let mut pieces = Vec::with_capacity(charts.len());
    for chart in &charts {
        k.run().check()?;
        pieces.push(normal::piece(&numbers, chart, integrand, &poles)?);
    }
    let form = LegendreForm { numbers, pieces };
    if !form.verify(integrand, radicand)? {
        return Err(Error::Internal("a Legendre form has another derivative"));
    }
    Ok(Ok(form))
}

/// The finite poles of the integrand; `Err` with a factor of the
/// denominator that has roots outside the field.
fn poles(
    k: &RationalField<'_>,
    numbers: &RealNumbers<'_>,
    integrand: &Fraction<Rational>,
) -> Result<std::result::Result<Vec<Number>, Polynomial<Rational>>> {
    let field = numbers.field();
    let mut poles = Vec::new();
    for factor in k.factor(integrand.denominator())? {
        let over_field = if factor.degree_or_zero() == 1 {
            let root = k.negate(&factor.coefficient(k, 0))?;
            poles.push(numbers.embed(&root));
            continue;
        } else {
            crate::constants::factor_over(field.base(), &field.base().embed_polynomial(&factor))?
        };
        for linear in over_field {
            if linear.degree_or_zero() != 1 {
                return Ok(Err(factor));
            }
            let root = field.base().negate(&linear.coefficient(field.base(), 0))?;
            poles.push(field.embed(&root));
        }
    }
    Ok(Ok(poles))
}
