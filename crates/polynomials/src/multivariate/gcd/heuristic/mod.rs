//! The heuristic gcd (Char, Geddes, and Gonnet 1989; Geddes, Czapor, and
//! Labahn, section 7.7; evaluation points after Liao and Fateman 1995):
//! evaluate the last variable at an integer `xi`, take the gcd of the
//! images recursively, and read the gcd back from its balanced base-`xi`
//! digits (or a cofactor from its digits, when the gcd's are too large for
//! the point). The rest comes from exact division, which is also the proof.
//!
//! Why a recovered `G` that divides both is the gcd. Let `a`, `b` be
//! primitive in `x_1..x_n`, `gamma = gcd(a(xi), b(xi))` (the recursive
//! result, itself proved the same way), `H` the polynomial whose
//! coefficients are the balanced digits of `gamma` (so `H(xi) = gamma`,
//! coefficients at most `xi/2`), `H = c * G` with `G` primitive, and
//! suppose `G` divides `a` and `b` exactly. Then `G` divides `g = gcd(a,
//! b)`, `g = G * h`, and `g(xi)` divides `gamma`, so `h(xi)` divides `c`:
//! `h(xi)` is an integer with `|h(xi)| <= |c| <= xi/2`. Let `L` be the
//! leading coefficient of `a` in `x_1..x_{n-1}` (a polynomial in `x_n`),
//! with every root below `R = 1 + height(a) / |lc(a)|` (Cauchy) in absolute
//! value, and take `xi >= 2R`. If `h` involved `x_1..x_{n-1}`, its leading
//! coefficient (which divides `L`) would vanish at `xi`; so `h` is in
//! `x_n` alone and divides `L`, and a nonconstant `h` would have `|h(xi)| >
//! (xi - R)^deg >= xi/2`. So `h = ±1`. The same holds with `b`, so the
//! smaller bound of the two suffices. When instead `A` is read back from the
//! digits of the images' cofactor `a(xi) / gamma` and `G = a / A` divides
//! `b`: with `g = G * h` and `gamma = g(xi) * k`, `A = h * (a / g)` and
//! `A(xi) = (a / g)(xi) / k` give `h(xi) * k = 1`, so `h(xi) = ±1`, and the
//! same argument (with `xi >= 4`) gives `h = ±1`. Inputs and images are made primitive
//! first; the integer gcd of the images may carry a spurious integer
//! factor, which is `c` and is dropped.
//!
//! The point is the larger of that bound and a size chosen for success
//! (about the square root of the inputs' heights): the images and the
//! integers at the bottom then grow by a factor of about two in bits per
//! level, not three. A few points are tried; then the caller falls back to
//! Brown's algorithm. Fast when the inputs are sparse or small, since the
//! work is a few big-integer evaluations.

mod digits;

use verin_arithmetic::Integer;
use verin_execution::Run;

use crate::multivariate::exact_division::confirm_division;
use crate::multivariate::variables::{divide_coefficients, height, leading_coefficient, scale};
use crate::{MultivariateIntegerPolynomial, PolynomialError};
use digits::{evaluate, interpolate};

/// Evaluation points tried per level.
const ATTEMPTS: usize = 6;

/// Larger evaluation points are left to Brown's algorithm.
const MAXIMUM_POINT_BITS: u64 = 6000;

type Triple = (
    MultivariateIntegerPolynomial,
    MultivariateIntegerPolynomial,
    MultivariateIntegerPolynomial,
);

/// `(g, a / g, b / g)` for nonzero lexicographic `a`, `b` in the first
/// `level` variables, or `None` when the heuristic gives up.
pub(crate) fn heuristic_gcd(
    a: &MultivariateIntegerPolynomial,
    b: &MultivariateIntegerPolynomial,
    level: usize,
    run: &Run,
) -> Result<Option<Triple>, PolynomialError> {
    run.check()?;
    let count = a.variable_count();
    let left_content = a.content(run)?;
    let right_content = b.content(run)?;
    let content = left_content.gcd(&right_content, run)?;
    let left_scale = divide(&left_content, &content, run)?;
    let right_scale = divide(&right_content, &content, run)?;
    if level == 0 {
        // Constants: the cofactors keep the signs.
        let left_scale = divide(&leading_coefficient(a), &content, run)?;
        let right_scale = divide(&leading_coefficient(b), &content, run)?;
        let gcd = MultivariateIntegerPolynomial::constant(count, a.order(), content);
        let left = MultivariateIntegerPolynomial::constant(count, a.order(), left_scale);
        let right = MultivariateIntegerPolynomial::constant(count, a.order(), right_scale);
        return Ok(Some((gcd, left, right)));
    }
    let a = divide_coefficients(a, &left_content, run)?;
    let b = divide_coefficients(b, &right_content, run)?;
    let variable = level - 1;
    let mut point = first_point(&a, &b, run)?;
    let mut attempt = 0;
    while attempt < ATTEMPTS {
        run.check()?;
        attempt += 1;
        if point.bit_length() > MAXIMUM_POINT_BITS {
            return Ok(None);
        }
        let (Some(left_image), Some(right_image)) = (
            evaluate(&a, variable, &point, run)?,
            evaluate(&b, variable, &point, run)?,
        ) else {
            return Ok(None);
        };
        if !left_image.is_zero() && !right_image.is_zero() {
            let Some(images) = heuristic_gcd(&left_image, &right_image, level - 1, run)? else {
                return Ok(None);
            };
            if let Some((gcd, left, right)) = recover(&a, &b, &images, variable, &point, run)? {
                return Ok(Some((
                    scale(&gcd, &content, run)?,
                    scale(&left, &left_scale, run)?,
                    scale(&right, &right_scale, run)?,
                )));
            }
        }
        point = grow(&point, run)?;
    }
    Ok(None)
}

/// `(g, a / g, b / g)` read back from the images' gcd and cofactors at
/// `point`, or `None`. The gcd's digits come first; when they are too
/// large for the point, a cofactor's digits `A` may still be right, and
/// then `a / A` is the gcd if it divides `b` (see the module notes).
fn recover(
    a: &MultivariateIntegerPolynomial,
    b: &MultivariateIntegerPolynomial,
    images: &Triple,
    variable: usize,
    point: &Integer,
    run: &Run,
) -> Result<Option<Triple>, PolynomialError> {
    let (gcd_image, left_image, right_image) = images;
    // The integer gcd of the images may carry a spurious integer factor:
    // the content of the digits.
    let gcd = interpolate(gcd_image, variable, point, run)?;
    let spurious = gcd.content(run)?;
    let gcd = divide_coefficients(&gcd, &spurious, run)?;
    if let Some(left) = confirm_division(a, &gcd, run)?
        && let Some(right) = confirm_division(b, &gcd, run)?
    {
        return Ok(Some((gcd, left, right)));
    }
    let left = interpolate(left_image, variable, point, run)?;
    if !left.is_zero()
        && let Some(gcd) = confirm_division(a, &left, run)?
        && let Some(right) = confirm_division(b, &gcd, run)?
    {
        return Ok(Some((gcd, left, right)));
    }
    let right = interpolate(right_image, variable, point, run)?;
    if !right.is_zero()
        && let Some(gcd) = confirm_division(b, &right, run)?
        && let Some(left) = confirm_division(a, &gcd, run)?
    {
        return Ok(Some((gcd, left, right)));
    }
    Ok(None)
}

/// The first evaluation point for primitive `a`, `b`: at least the bound
/// that proves the result (`2R`, see the module notes), and otherwise
/// about `min(B, 99 sqrt(B))` with `B` the smaller height, after Liao and
/// Fateman (as SymPy's `heugcd`).
fn first_point(
    a: &MultivariateIntegerPolynomial,
    b: &MultivariateIntegerPolynomial,
    run: &Run,
) -> Result<Integer, PolynomialError> {
    let (a_height, b_height) = (height(a), height(b));
    let a_ratio = divide(&a_height, &leading_coefficient(a).abs(), run)?;
    let b_ratio = divide(&b_height, &leading_coefficient(b).abs(), run)?;
    // floor(height / |lc|) + 1 > height / |lc|, so this is above 2R.
    let ratio = a_ratio.min(b_ratio);
    let bound = ratio.add(&ratio).add(&Integer::from_i64(4));
    let smaller = a_height.min(b_height);
    let root = power_of_two(smaller.bit_length() / 2, run)?;
    let size = smaller.min(root.multiply(&Integer::from_i64(99), run)?);
    Ok(size.max(bound))
}

/// The next point: about `xi^(5/4)`, by Char, Geddes, and Gonnet's growth
/// factor times the fourth root (as SymPy's `heugcd`).
fn grow(point: &Integer, run: &Run) -> Result<Integer, PolynomialError> {
    let root = power_of_two(point.bit_length() / 4, run)?;
    let grown = point
        .multiply(&root, run)?
        .multiply(&Integer::from_i64(73_794), run)?;
    divide(&grown, &Integer::from_i64(27_011), run)
}

/// `2^exponent`.
fn power_of_two(exponent: u64, run: &Run) -> Result<Integer, PolynomialError> {
    let exponent = u32::try_from(exponent).map_err(|_| PolynomialError::ExponentOverflow)?;
    Ok(Integer::from_i64(2).power(exponent, run)?)
}

fn divide(dividend: &Integer, divisor: &Integer, run: &Run) -> Result<Integer, PolynomialError> {
    let (quotient, _) = dividend.divide_floor(divisor, run)?;
    Ok(quotient)
}
