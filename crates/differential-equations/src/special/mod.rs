//! `z'' = r z` with a rational `r`, in functions with a name: when it comes
//! from the equation of Bessel, Airy, Whittaker, or Gauss by a change of the
//! variable.
//!
//! If `F'' = ρ(ξ) F`, then `z = (ξ')^(-1/2) F(ξ(x))` solves `z'' = r z` with
//! `r = ξ'² ρ(ξ) + (3 ξ''² - 2 ξ' ξ''')/(4 ξ'²)`. This identity between
//! rational functions is the certificate: [`pullback`] computes the right
//! side, from derivatives of rational functions alone, and every answer of
//! [`solve`] has passed it.
//!
//! The change is found from the local data of `r`. At a pole of `ξ` of
//! order `s` Whittaker's equation gives `r` a pole of order `2 s + 2` and
//! `ξ' = 2 √r (1 + O(τˢ))`, which determines the whole polar part of `ξ`
//! (M. Bronstein and S. Lafaille, Solutions of linear ordinary differential
//! equations in terms of special functions, ISSAC 2002, 23-28); the same
//! holds for the square of the argument of a Bessel function with half the
//! order (M. van Hoeij and Q. Yuan, Finding all Bessel type solutions for
//! linear differential equations with rational function coefficients, ISSAC
//! 2010, 37-44). Only a constant and the parameters are left, and these
//! solve linear equations. With regular singular points alone the exponent
//! differences belong to Gauss's equation.
//!
//! What is not searched for, so that no answer is never a proof that there
//! is none: a gauge transformation `y = r₀ F + r₁ F'`, an argument with
//! both even and odd poles, and for Gauss's equation an argument of degree
//! above two (E. Imamoglu and M. van Hoeij, Computing hypergeometric
//! solutions of second order linear differential equations using quotients
//! of formal solutions and integral bases, J. Symbolic Computation 83
//! (2017), 254-271).

mod confluent;
mod gauss;
mod pullback;
mod roots_of_series;

use verin_kernel::Error;

use crate::field::{ConstantField, Fraction, FunctionField};

pub use pullback::{airy_form, bessel_form, gauss_form, schwarzian_part, whittaker_form};

/// A change of the variable and the equation it leads to.
#[derive(Clone, Debug, PartialEq)]
pub enum NamedForm<E> {
    /// `F'' = ξ F`, solved by `Ai(ξ)` and `Bi(ξ)`.
    Airy { argument: Fraction<E> },
    /// `F'' = (1 + (ν² - 1/4)/ξ²) F`, solved by `√ξ I_ν(ξ)` and
    /// `√ξ K_ν(ξ)`, given by `ξ²` and `ν²`.
    Bessel {
        argument_squared: Fraction<E>,
        order_squared: E,
    },
    /// `F'' = (a/4 - k/η + (μ² - 1/4)/η²) F`: Whittaker's equation for
    /// `ξ = √a η` and `κ = k/√a`, solved by `M_{κ, ±μ}(ξ)`. Here `k ≠ 0`.
    Whittaker {
        scale: E,
        argument: Fraction<E>,
        k: E,
        order_squared: E,
    },
    /// Riemann's equation with the squares of the exponent differences at
    /// `0`, `1`, and `∞`.
    Gauss {
        argument: Fraction<E>,
        at_zero: E,
        at_one: E,
        at_infinity: E,
    },
}

/// A form of `z'' = r z`, if one of the searches finds it. `None` proves
/// nothing.
pub fn solve<K: ConstantField>(
    f: &FunctionField<'_, K>,
    r: &Fraction<K::Element>,
) -> Result<Option<NamedForm<K::Element>>, Error> {
    for found in [
        confluent::odd_poles(f, r)?,
        confluent::even_poles(f, r)?,
        gauss::regular(f, r)?,
    ]
    .into_iter()
    .flatten()
    {
        if normal_form_of(f, &found)?.as_ref() == Some(r) {
            return Ok(Some(found));
        }
    }
    Ok(None)
}

/// The `r` that belongs to a form, or `None` when its argument is constant.
pub fn normal_form_of<K: ConstantField>(
    f: &FunctionField<'_, K>,
    form: &NamedForm<K::Element>,
) -> Result<Option<Fraction<K::Element>>, Error> {
    match form {
        NamedForm::Airy { argument } => airy_form(f, argument),
        NamedForm::Bessel {
            argument_squared,
            order_squared,
        } => bessel_form(f, argument_squared, order_squared),
        NamedForm::Whittaker {
            scale,
            argument,
            k,
            order_squared,
        } => whittaker_form(f, scale, argument, k, order_squared),
        NamedForm::Gauss {
            argument,
            at_zero,
            at_one,
            at_infinity,
        } => gauss_form(f, argument, at_zero, at_one, at_infinity),
    }
}
