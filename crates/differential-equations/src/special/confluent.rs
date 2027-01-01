//! Equations with irregular singular points: Airy, Bessel, and Whittaker.
//!
//! The polar part of the argument `ξ` (or of `ξ²`) is integrated from `√r`.
//! What is left of `ξ` is a constant `c`. In the equation for the
//! parameters `c`, `c²`, and the parameters appear linearly with rational
//! functions as coefficients, so that linear algebra over the constants
//! finds every solution with `c² = c · c`.

use verin_kernel::Error;

use super::roots_of_series::{expansion, moved, reversed, unit_square_root};
use super::{NamedForm, schwarzian_part};
use crate::field::{ConstantField, ExtensionField, Field, Fraction, FunctionField, roots};
use crate::linear_algebra;
use crate::operator::pole_part;
use crate::polynomial::{self, Polynomial};

/// The most irregular points whose signs are tried.
const POINTS: usize = 10;
/// The highest order of a pole that is expanded.
const ORDER: usize = 60;

/// `(f₀, f₁)` with the meaning of [`constant_shift`], and the others.
struct Shifted<E> {
    c: E,
    others: Vec<E>,
}

/// Constants with `c a₀ + c² a₁ + Σⱼ dⱼ bⱼ = right`, where a solution
/// exists and is unique or one of a line.
fn constant_shift<K: ConstantField>(
    f: &FunctionField<'_, K>,
    a: [&Fraction<K::Element>; 2],
    others: &[&Fraction<K::Element>],
    right: &Fraction<K::Element>,
) -> Result<Option<Shifted<K::Element>>, Error> {
    let k = f.constants;
    let columns: Vec<&Fraction<K::Element>> = a.iter().chain(others).copied().collect();
    let mut common = right.denominator.clone();
    for column in &columns {
        common = polynomial::least_common_multiple(k, &common, &column.denominator)?;
    }
    let whole = |p: &Fraction<K::Element>| -> Result<Polynomial<K::Element>, Error> {
        let (scale, _) = polynomial::divide_with_remainder(k, &common, &p.denominator)?;
        polynomial::multiply(k, &p.numerator, &scale)
    };
    let right = whole(right)?;
    let columns = columns
        .into_iter()
        .map(whole)
        .collect::<Result<Vec<_>, _>>()?;
    let height = columns
        .iter()
        .chain([&right])
        .map(|p| p.coefficients().len())
        .max()
        .unwrap_or(0);
    let rows: Vec<Vec<K::Element>> = (0..height)
        .map(|power| columns.iter().map(|p| p.coefficient(k, power)).collect())
        .collect();
    let values: Vec<K::Element> = (0..height)
        .map(|power| right.coefficient(k, power))
        .collect();
    let Some(one) = linear_algebra::solve(k, &rows, &values, columns.len())? else {
        return Ok(None);
    };
    let free = linear_algebra::null_space(k, rows, columns.len())?;
    let chosen = match free.as_slice() {
        [] => {
            if one[1] != k.multiply(&one[0], &one[0])? {
                return Ok(None);
            }
            one
        }
        [line] => {
            // (c₀ + t c₁)² = e₀ + t e₁
            let quadratic = Polynomial::new(
                k,
                vec![
                    k.subtract(&k.multiply(&one[0], &one[0])?, &one[1])?,
                    k.subtract(
                        &k.multiply(&k.integer(2)?, &k.multiply(&one[0], &line[0])?)?,
                        &line[1],
                    )?,
                    k.multiply(&line[0], &line[0])?,
                ],
            );
            let t = if quadratic.is_zero() {
                k.zero()
            } else {
                match roots(k, &quadratic)?.0.into_iter().next() {
                    Some(t) => t,
                    None => return Ok(None),
                }
            };
            one.iter()
                .zip(line)
                .map(|(a, b)| k.add(a, &k.multiply(&t, b)?))
                .collect::<Result<Vec<_>, _>>()?
        }
        _ => return Ok(None),
    };
    let mut chosen = chosen.into_iter();
    let Some(c) = chosen.next() else {
        return Ok(None);
    };
    Ok(Some(Shifted {
        c,
        // Without c², which is known.
        others: chosen.skip(1).collect(),
    }))
}

/// The irregular finite points of `z'' = r z`, as factors of the
/// denominator with their orders, and the degree of `r` at infinity.
type Irregular<E> = (Vec<(Polynomial<E>, usize)>, i64);

fn irregular_points<K: ConstantField>(
    k: &K,
    r: &Fraction<K::Element>,
) -> Result<Irregular<K::Element>, Error> {
    let mut finite = k.factor(&r.denominator)?;
    finite.retain(|(_, order)| *order > 2);
    Ok((
        finite,
        r.numerator.degree_or_zero() as i64 - r.denominator.degree_or_zero() as i64,
    ))
}

/// `ξ²` for a Bessel function when it has poles of odd order only, and with
/// it Airy's equation.
pub(super) fn odd_poles<K: ConstantField>(
    f: &FunctionField<'_, K>,
    r: &Fraction<K::Element>,
) -> Result<Option<NamedForm<K::Element>>, Error> {
    let k = f.constants;
    if f.is_zero(r) {
        return Ok(None);
    }
    let (finite, degree) = irregular_points(k, r)?;
    // A pole of h of order s is one of r of order s + 2, and at infinity
    // r has the degree s - 2.
    if finite
        .iter()
        .any(|(_, order)| order % 2 == 0 || *order > ORDER)
        || degree > ORDER as i64
        || (degree > -2 && degree.rem_euclid(2) == 0)
        || (finite.is_empty() && degree <= -2)
    {
        return Ok(None);
    }
    let mut h = f.zero();
    for (factor, order) in &finite {
        let extension = ExtensionField::new(k, factor)?;
        let local = in_extension(k, &extension, r)?;
        let s = order - 2;
        let (_, series) = expansion(&extension, &local, s)?;
        // ∫√r = √r₀ Σ qⱼ τ^(j - s/2)/(j - s/2)
        for (j, c) in squared_integral(&extension, &series, s)?.iter().enumerate() {
            h = f.add(&h, &pole_part(f, &extension, c, s - j - 1)?)?;
        }
    }
    if degree > -2 {
        let s = (degree + 2) as usize;
        let (_, series) = expansion(k, &reversed(k, r), s)?;
        let mut whole = vec![k.zero(); s + 1];
        for (j, c) in squared_integral(k, &series, s)?.into_iter().enumerate() {
            whole[s - j] = c;
        }
        h = f.add(&h, &f.polynomial(&Polynomial::new(k, whole)))?;
    }
    // With G = 4 (r - A²/4 + A'/2)/h'²: G h² - h - (ν² - 1) = 0 at h + c.
    let slope = f.derivative(&h)?;
    let g = f.divide(
        &f.scale(
            &f.subtract(r, &schwarzian_part(f, &slope)?)?,
            &k.integer(4)?,
        )?,
        &f.multiply(&slope, &slope)?,
    )?;
    let twice = f.scale(&f.multiply(&g, &h)?, &k.integer(2)?)?;
    let right = f.subtract(&h, &f.multiply(&g, &f.multiply(&h, &h)?)?)?;
    let minus = f.integer(-1)?;
    let Some(Shifted { c, others }) = constant_shift(f, [&twice, &g], &[&minus], &right)? else {
        return Ok(None);
    };
    let h = f.add(&h, &f.constant(&c))?;
    // others[0] = c + ν² - 1
    let order_squared = k.add(&k.subtract(&others[0], &c)?, &k.one())?;
    if order_squared == k.ratio(1, 9)?
        && let Some(argument) = cube_root(f, &f.scale(&h, &k.ratio(9, 4)?)?)?
    {
        // ξ = (2/3) ζ^(3/2)
        return Ok(Some(NamedForm::Airy { argument }));
    }
    Ok(Some(NamedForm::Bessel {
        argument_squared: h,
        order_squared,
    }))
}

/// The first coefficients of `r₀ (Σ qⱼ/(s/2 - j) τʲ)²` for `√(r/r₀) = Σ qⱼ τʲ`
/// and odd `s`, as many as `series` has.
fn squared_integral<K: Field>(
    k: &K,
    series: &[K::Element],
    s: usize,
) -> Result<Vec<K::Element>, Error> {
    let Some(lead) = series.first() else {
        return Ok(Vec::new());
    };
    let root = unit_square_root(k, series)?;
    let integral = root
        .iter()
        .enumerate()
        .map(|(j, q)| k.multiply(q, &k.ratio(2, s as i64 - 2 * j as i64)?))
        .collect::<Result<Vec<_>, _>>()?;
    let mut square = Vec::with_capacity(series.len());
    for index in 0..series.len() {
        let mut sum = k.zero();
        for j in 0..=index {
            sum = k.add(&sum, &k.multiply(&integral[j], &integral[index - j])?)?;
        }
        square.push(k.multiply(&sum, lead)?);
    }
    Ok(square)
}

fn in_extension<K: ConstantField>(
    k: &K,
    extension: &ExtensionField<'_, K>,
    r: &Fraction<K::Element>,
) -> Result<Fraction<Polynomial<K::Element>>, Error> {
    let lifted = Fraction {
        numerator: polynomial::map(k, extension, &r.numerator, |c| Ok(extension.embed(c)))?,
        denominator: polynomial::map(k, extension, &r.denominator, |c| Ok(extension.embed(c)))?,
    };
    moved(extension, &lifted, &extension.generator()?)
}

/// The cube root of a rational function in the field.
fn cube_root<K: ConstantField>(
    f: &FunctionField<'_, K>,
    a: &Fraction<K::Element>,
) -> Result<Option<Fraction<K::Element>>, Error> {
    let k = f.constants;
    if f.is_zero(a) {
        return Ok(None);
    }
    let lead = a.numerator.leading_coefficient(k);
    let cube = Polynomial::new(k, vec![k.negate(&lead)?, k.zero(), k.zero(), k.one()]);
    let Some(lead) = roots(k, &cube)?.0.into_iter().next() else {
        return Ok(None);
    };
    let mut parts = Vec::with_capacity(2);
    for p in [&a.numerator, &a.denominator] {
        let mut root = Polynomial::constant(k, k.one());
        for (factor, multiplicity) in k.factor(p)? {
            if multiplicity % 3 != 0 {
                return Ok(None);
            }
            for _ in 0..multiplicity / 3 {
                root = polynomial::multiply(k, &root, &factor)?;
            }
        }
        parts.push(root);
    }
    let root = f.fraction(&parts[0], &parts[1])?;
    f.scale(&root, &lead).map(Some)
}

/// `η` with poles of any order, when every irregular point has an even
/// order and the leading coefficients of `r` have one class modulo squares.
pub(super) fn even_poles<K: ConstantField>(
    f: &FunctionField<'_, K>,
    r: &Fraction<K::Element>,
) -> Result<Option<NamedForm<K::Element>>, Error> {
    let k = f.constants;
    if f.is_zero(r) {
        return Ok(None);
    }
    let (finite, degree) = irregular_points(k, r)?;
    let at_infinity = degree > -2;
    if finite
        .iter()
        .any(|(_, order)| order % 2 == 1 || *order > ORDER)
        || (at_infinity && degree % 2 != 0)
        || degree > ORDER as i64
        || finite.len() + usize::from(at_infinity) > POINTS
        || (finite.is_empty() && !at_infinity)
    {
        return Ok(None);
    }
    // r = a η'²/4 + …: the scale a from a point in the field, 1 if its
    // leading coefficient is a square.
    let mut lead = None;
    if at_infinity {
        lead = Some(r.numerator.leading_coefficient(k));
    } else if let Some((factor, _)) = finite.iter().find(|(p, _)| p.degree() == Some(1)) {
        let extension = ExtensionField::new(k, factor)?;
        let (_, series) = expansion(&extension, &in_extension(k, &extension, r)?, 1)?;
        lead = series.first().map(|c| c.coefficient(k, 0));
    }
    let scale = match lead {
        Some(lead) if k.square_root(&lead)?.is_none() => lead,
        _ => k.one(),
    };
    let inverse = k.inverse(&scale)?;
    let mut parts = Vec::new();
    for (factor, order) in &finite {
        let extension = ExtensionField::new(k, factor)?;
        let s = order / 2 - 1;
        let (_, series) = expansion(&extension, &in_extension(k, &extension, r)?, s)?;
        let Some(first) = series.first() else {
            continue;
        };
        let first = extension.multiply(first, &extension.embed(&inverse))?;
        let Some(first) = extension.square_root(&first)? else {
            return Ok(None);
        };
        // η' = 2 √(r/a) = 2 first Σ qⱼ τ^(j - s - 1)
        let mut part = f.zero();
        for (j, q) in unit_square_root(&extension, &series)?.iter().enumerate() {
            let c = extension.multiply(q, &first)?;
            let c = extension.multiply(&c, &extension.ratio(-2, (s - j) as i64)?)?;
            part = f.add(&part, &pole_part(f, &extension, &c, s - j - 1)?)?;
        }
        parts.push(part);
    }
    if at_infinity {
        let s = (degree / 2 + 1) as usize;
        let (_, series) = expansion(k, &reversed(k, r), s)?;
        let Some(first) = series.first() else {
            return Ok(None);
        };
        let Some(first) = k.square_root(&k.multiply(first, &inverse)?)? else {
            return Ok(None);
        };
        let mut whole = vec![k.zero(); s + 1];
        for (j, q) in unit_square_root(k, &series)?.iter().enumerate() {
            let c = k.multiply(&k.multiply(q, &first)?, &k.ratio(2, (s - j) as i64)?)?;
            whole[s - j] = c;
        }
        parts.push(f.polynomial(&Polynomial::new(k, whole)));
    }
    // The sign of η does not matter, those of its parts to each other do.
    for signs in 0..1_usize << (parts.len() - 1) {
        f.check()?;
        let mut argument = f.zero();
        for (index, part) in parts.iter().enumerate() {
            argument = if signs >> index & 1 == 1 {
                f.subtract(&argument, part)?
            } else {
                f.add(&argument, part)?
            };
        }
        if let Some(found) = with_parameters(f, r, &scale, &argument)? {
            return Ok(Some(found));
        }
    }
    Ok(None)
}

/// The constant of `η` and the parameters. With
/// `g = (r - S)/η'² - a/4 = -k/η + M/η²` for `M = μ² - 1/4`:
/// `g η² + k η - M = 0` at `η + c`.
fn with_parameters<K: ConstantField>(
    f: &FunctionField<'_, K>,
    r: &Fraction<K::Element>,
    scale: &K::Element,
    argument: &Fraction<K::Element>,
) -> Result<Option<NamedForm<K::Element>>, Error> {
    let k = f.constants;
    let quarter = k.ratio(1, 4)?;
    let slope = f.derivative(argument)?;
    let g = f.subtract(
        &f.divide(
            &f.subtract(r, &schwarzian_part(f, &slope)?)?,
            &f.multiply(&slope, &slope)?,
        )?,
        &f.constant(&k.multiply(scale, &quarter)?),
    )?;
    if f.is_zero(&g) {
        // Exponentials alone, which Kovacic's algorithm finds.
        return Ok(None);
    }
    let product = f.multiply(&g, argument)?;
    let twice = f.scale(&product, &k.integer(2)?)?;
    let right = f.negate(&f.multiply(&product, argument)?)?;
    let one = f.one();
    let found = constant_shift(f, [&twice, &g], &[argument, &one], &right)?;
    let Some(Shifted { c, others }) = found else {
        return Ok(None);
    };
    let argument = f.add(argument, &f.constant(&c))?;
    let first = others[0].clone();
    // others[1] = k c - M
    let last = k.subtract(&k.multiply(&first, &c)?, &others[1])?;
    let order_squared = k.add(&last, &quarter)?;
    if k.is_zero(&first) {
        // ρ = a/4 + M/η² is Bessel's equation in √a η/2.
        let square = f.scale(
            &f.multiply(&argument, &argument)?,
            &k.multiply(scale, &quarter)?,
        )?;
        return Ok(Some(NamedForm::Bessel {
            argument_squared: square,
            order_squared,
        }));
    }
    Ok(Some(NamedForm::Whittaker {
        scale: scale.clone(),
        argument,
        k: first,
        order_squared,
    }))
}
