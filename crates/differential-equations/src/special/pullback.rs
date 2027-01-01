//! The coefficient `r` that a change of the variable gives: the check of
//! every form, by arithmetic and derivatives of rational functions.

use verin_kernel::Error;

use crate::field::{Field, Fraction, FunctionField};

/// `(3 ξ''² - 2 ξ' ξ''')/(4 ξ'²) = ℓ²/4 - ℓ'/2` with `ℓ = ξ''/ξ'`, for the
/// nonzero `slope = ξ'`.
pub fn schwarzian_part<K: Field>(
    f: &FunctionField<'_, K>,
    slope: &Fraction<K::Element>,
) -> Result<Fraction<K::Element>, Error> {
    let k = f.constants;
    let l = f.logarithmic_derivative(slope)?;
    f.subtract(
        &f.scale(&f.multiply(&l, &l)?, &k.ratio(1, 4)?)?,
        &f.scale(&f.derivative(&l)?, &k.ratio(1, 2)?)?,
    )
}

/// `ξ'² ρ + (3 ξ''² - 2 ξ' ξ''')/(4 ξ'²)`.
fn pulled_back<K: Field>(
    f: &FunctionField<'_, K>,
    argument: &Fraction<K::Element>,
    rho: &Fraction<K::Element>,
) -> Result<Option<Fraction<K::Element>>, Error> {
    let slope = f.derivative(argument)?;
    if f.is_zero(&slope) {
        return Ok(None);
    }
    let square = f.multiply(&slope, &slope)?;
    f.add(&f.multiply(&square, rho)?, &schwarzian_part(f, &slope)?)
        .map(Some)
}

pub fn airy_form<K: Field>(
    f: &FunctionField<'_, K>,
    argument: &Fraction<K::Element>,
) -> Result<Option<Fraction<K::Element>>, Error> {
    pulled_back(f, argument, argument)
}

/// For `ξ² = h`: with `A = h''/h'`,
/// `r = A²/4 - A'/2 + h'² (1/(4 h) + (ν² - 1)/(4 h²))`.
pub fn bessel_form<K: Field>(
    f: &FunctionField<'_, K>,
    h: &Fraction<K::Element>,
    order_squared: &K::Element,
) -> Result<Option<Fraction<K::Element>>, Error> {
    let k = f.constants;
    let slope = f.derivative(h)?;
    if f.is_zero(&slope) {
        return Ok(None);
    }
    let quarter = k.ratio(1, 4)?;
    let inverse = f.inverse(h)?;
    let last = k.multiply(&k.subtract(order_squared, &k.one())?, &quarter)?;
    let rho = f.add(
        &f.scale(&inverse, &quarter)?,
        &f.scale(&f.multiply(&inverse, &inverse)?, &last)?,
    )?;
    pulled_back(f, h, &rho)
}

pub fn whittaker_form<K: Field>(
    f: &FunctionField<'_, K>,
    scale: &K::Element,
    argument: &Fraction<K::Element>,
    first: &K::Element,
    order_squared: &K::Element,
) -> Result<Option<Fraction<K::Element>>, Error> {
    let k = f.constants;
    if f.is_zero(&f.derivative(argument)?) {
        return Ok(None);
    }
    let quarter = k.ratio(1, 4)?;
    let inverse = f.inverse(argument)?;
    let last = k.subtract(order_squared, &quarter)?;
    let rho = f.add(
        &f.constant(&k.multiply(scale, &quarter)?),
        &f.add(
            &f.scale(&inverse, &k.negate(first)?)?,
            &f.scale(&f.multiply(&inverse, &inverse)?, &last)?,
        )?,
    )?;
    pulled_back(f, argument, &rho)
}

/// Riemann's equation in the normal form:
/// `4 ρ = (λ² - 1)/ξ² + (μ² - 1)/(ξ - 1)² + (1 - λ² - μ² + ν²)/(ξ (ξ - 1))`.
pub fn gauss_form<K: Field>(
    f: &FunctionField<'_, K>,
    argument: &Fraction<K::Element>,
    at_zero: &K::Element,
    at_one: &K::Element,
    at_infinity: &K::Element,
) -> Result<Option<Fraction<K::Element>>, Error> {
    let k = f.constants;
    if f.is_zero(&f.derivative(argument)?) {
        return Ok(None);
    }
    let one = k.one();
    let inverse = f.inverse(argument)?;
    let other = f.inverse(&f.subtract(argument, &f.one())?)?;
    let mixed = k.add(
        &k.subtract(&k.subtract(&one, at_zero)?, at_one)?,
        at_infinity,
    )?;
    let sum = f.add(
        &f.add(
            &f.scale(
                &f.multiply(&inverse, &inverse)?,
                &k.subtract(at_zero, &one)?,
            )?,
            &f.scale(&f.multiply(&other, &other)?, &k.subtract(at_one, &one)?)?,
        )?,
        &f.scale(&f.multiply(&inverse, &other)?, &mixed)?,
    )?;
    pulled_back(f, argument, &f.scale(&sum, &k.ratio(1, 4)?)?)
}
