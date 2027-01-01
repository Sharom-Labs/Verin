//! Powers of `exp(ⅈ u)` written back as sines and cosines, for conditions
//! that a person reads: `(E + 1/E)/2` is `cos(u)`.

use verin_kernel::{Ctx, Error, Expr, Integer};
use verin_polynomials::{Monomial, MultivariateIntegerPolynomial as Polynomial};

use super::atoms::{Atom, AtomReader};
use super::identity::Relations;
use crate::build;
use crate::field::{Field, ParameterFraction};
use crate::reading::polynomial_expression;

/// The real `u` for an atom `exp(ⅈ u)`.
fn angle(ctx: &Ctx<'_>, atom: &Atom) -> Result<Option<Expr>, Error> {
    let Atom::Exponential { argument, parts } = atom else {
        return Ok(None);
    };
    // argument = ⅈ v, v = -ⅈ argument.
    let unit = build::imaginary_unit(ctx)?;
    let turned = build::multiply(ctx, &[build::integer(ctx, -1)?, unit, *argument])?;
    if build::mentions_part(ctx, turned, unit)? || !build::is_real(ctx, turned)? {
        return Ok(None);
    }
    build::multiply(ctx, &[build::ratio(ctx, 1, *parts)?, turned]).map(Some)
}

/// One part of the value: `factor · exp(ⅈ Σ powers · angles)`.
struct Wave {
    powers: Vec<i64>,
    factor: Vec<(Monomial, Integer)>,
}

/// `a` with its exponentials of imaginary arguments as sines and cosines,
/// or `None` when it has none or its denominator is not a single term.
pub(super) fn expression(
    relations: &Relations<'_, '_, '_>,
    a: &ParameterFraction,
) -> Result<Option<Expr>, Error> {
    let k = relations.k;
    let ctx = k.ctx;
    let atoms = &relations.atoms.atoms;
    let angles = atoms
        .iter()
        .map(|atom| angle(ctx, atom))
        .collect::<Result<Vec<_>, _>>()?;
    let [(below, below_coefficient)] = a.denominator.terms() else {
        return Ok(None);
    };
    let moving = |monomial: &Monomial| -> Vec<i64> {
        monomial
            .exponents()
            .iter()
            .zip(&angles)
            .filter(|(_, angle)| angle.is_some())
            .map(|(exponent, _)| i64::from(*exponent))
            .collect()
    };
    let rest = |monomial: &Monomial| -> Monomial {
        let mut rest = monomial.clone();
        for (position, angle) in angles.iter().enumerate() {
            if angle.is_some() {
                rest = rest.with_exponent(position, 0);
            }
        }
        rest
    };
    let shift = moving(below);
    let mut waves: Vec<Wave> = Vec::new();
    for (monomial, coefficient) in a.numerator.terms() {
        let powers: Vec<i64> = moving(monomial)
            .iter()
            .zip(&shift)
            .map(|(power, shift)| power - shift)
            .collect();
        let entry = (rest(monomial), coefficient.clone());
        match waves.iter_mut().find(|wave| wave.powers == powers) {
            Some(wave) => wave.factor.push(entry),
            None => waves.push(Wave {
                powers,
                factor: vec![entry],
            }),
        }
    }
    if waves.iter().all(|wave| wave.powers.iter().all(|n| *n == 0)) {
        return Ok(None);
    }

    let denominator = Polynomial::new(
        k.count,
        a.denominator.order(),
        vec![(rest(below), below_coefficient.clone())],
    )
    .map_err(crate::polynomial_error)?;
    let amplitude = |wave: Option<&Wave>| -> Result<ParameterFraction, Error> {
        let Some(wave) = wave else {
            return Ok(k.zero());
        };
        let numerator = Polynomial::new(k.count, a.numerator.order(), wave.factor.clone())
            .map_err(crate::polynomial_error)?;
        k.polynomial_fraction(numerator, denominator.clone())
    };
    let plain = atoms
        .iter()
        .enumerate()
        .map(|(position, _)| relations.atoms.expression(ctx, position))
        .collect::<Result<Vec<_>, _>>()?;
    let write = |value: &ParameterFraction| -> Result<Expr, Error> {
        let above = polynomial_expression(ctx, &plain, &value.numerator)?;
        let below = polynomial_expression(ctx, &plain, &value.denominator)?;
        build::divide(ctx, above, below)
    };
    let unit = AtomReader {
        k,
        atoms: relations.atoms,
    }
    .imaginary_unit()?;

    let angles: Vec<Expr> = angles.into_iter().flatten().collect();
    let mut done: Vec<Vec<i64>> = Vec::new();
    let mut terms = Vec::new();
    for wave in &waves {
        let opposite: Vec<i64> = wave.powers.iter().map(|n| -n).collect();
        if done.contains(&wave.powers) {
            continue;
        }
        let here = amplitude(Some(wave))?;
        if wave.powers == opposite {
            terms.push(write(&here)?);
            done.push(opposite);
            continue;
        }
        let there = amplitude(waves.iter().find(|other| other.powers == opposite))?;
        let mut parts = Vec::new();
        for (power, angle) in wave.powers.iter().zip(&angles) {
            parts.push(build::multiply(
                ctx,
                &[build::integer(ctx, *power)?, *angle],
            )?);
        }
        let argument = build::add(ctx, &parts)?;
        // p e^(ⅈ v) + q e^(-ⅈ v) = (p + q) cos(v) + ⅈ (p - q) sin(v)
        let cosine = relations.reduce(&k.add(&here, &there)?)?;
        let sine = relations.reduce(&k.multiply(&unit, &k.subtract(&here, &there)?)?)?;
        for (size, name) in [(cosine, "cos"), (sine, "sin")] {
            if !k.is_zero(&size) {
                let wave = build::call(ctx, name, &[argument])?;
                terms.push(build::multiply(ctx, &[write(&size)?, wave])?);
            }
        }
        done.push(opposite);
        done.push(wave.powers.clone());
    }
    build::add(ctx, &terms).map(Some)
}
