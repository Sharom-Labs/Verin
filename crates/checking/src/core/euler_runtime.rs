//! The Euler domain check can prove divisibility by a power without expanding
//! the power. This is a runtime witness search; the extracted checker keeps
//! its direct witnesses and is not needed for this optimization.

use verin_arithmetic::ArithmeticError;
use verin_execution::Run;
use verin_polynomials::{Monomial, MultivariateRationalPolynomial as Q, PolynomialError};

use super::claim::{Ring, checked};
use super::domain_runtime::{Poles, collect};
use super::euler::{self, Side, Term, Wave};
use super::gaussian::Gaussian;
use super::identity::{GaussianPolynomial as Pair, cross_difference, cross_products};
use super::reading::{Fraction, Restrictions};

type Checked<T> = Result<T, ArithmeticError>;

/// Read the numerator only, after the caller has independently matched
/// every possible pole. Do not expand a product of domain obstructions.
pub(crate) fn numerator(width: usize, d: &Gaussian, e: &Term, run: &Run) -> Checked<Pair> {
    Ok(euler::read(&Ring(width), d, e, run)?.f.numerator)
}

pub(crate) fn proves(width: usize, d: &Gaussian, l: &Side, r: &Side, run: &Run) -> Checked<bool> {
    if d.is_zero() {
        return Ok(false);
    }
    let ring = Ring(width);
    let (mut a, mut b) = (Poles::default(), Poles::default());
    let left = inspect(&ring, d, l, &mut a, run)?;
    let right = inspect(&ring, d, r, &mut b, run)?;
    Ok(checked(cross_products(
        &left.numerator,
        &left.denominator,
        &right.numerator,
        &right.denominator,
        run,
    ))? && a.agrees_with(&b, run)?)
}

fn terms(r: &Ring, d: &Gaussian, term: &Term, poles: &mut Poles, run: &Run) -> Checked<()> {
    let mut pending = vec![term];
    while let Some(term) = pending.pop() {
        run.check()?;
        match term {
            Term::Add(a, b) | Term::Multiply(a, b) => pending.extend([a, b].map(Box::as_ref)),
            Term::Power(a, _) => pending.push(a),
            // All other initial wave denominators are monomials in the
            // nonvanishing modes, so they impose no restriction.
            Term::Wave(Wave::Tan | Wave::Tanh, _) => {
                poles.push(checked(remove_units(
                    euler::read(r, d, term, run)?.f.denominator,
                    run,
                ))?);
            }
            _ => (),
        }
    }
    Ok(())
}

fn read(
    r: &Ring,
    d: &Gaussian,
    term: &Term,
    poles: &mut Poles,
    run: &Run,
) -> Checked<Fraction<Pair>> {
    let mut f = euler::read(r, d, term, run)?.f;
    collect(
        std::mem::replace(&mut f.restrictions, Restrictions::Empty),
        run,
        |p| {
            poles.push(checked(remove_units(p, run))?);
            Ok(())
        },
    )?;
    terms(r, d, term, poles, run)?;
    Ok(f)
}

fn inspect(
    r: &Ring,
    d: &Gaussian,
    s: &Side,
    poles: &mut Poles,
    run: &Run,
) -> Checked<Fraction<Pair>> {
    match s {
        Side::Value(e) => read(r, d, e, poles, run),
        Side::UnlessEqual(inner, a, b) => {
            let value = inspect(r, d, inner, poles, run)?;
            let a = read(r, d, a, poles, run)?;
            let b = read(r, d, b, poles, run)?;
            let difference = checked(cross_difference(
                &a.numerator,
                &a.denominator,
                &b.numerator,
                &b.denominator,
                run,
            ))?;
            poles.push(checked(remove_units(difference, run))?);
            Ok(value)
        }
    }
}

/// Columns 3i+1 and 3i+2 are exponential modes, hence never zero. Remove
/// only factors common to *both* Gaussian coordinates; a symbol column
/// (3i) can be zero and is never removed. This computes the same domain as
/// padding both sides with a common product of nonvanishing modes.
fn remove_units(p: Pair, run: &Run) -> Result<Pair, PolynomialError> {
    let width = p.real.variable_count();
    let mut exponents = vec![u32::MAX; width];
    for (m, _) in p.real.terms().iter().chain(p.imaginary.terms()) {
        run.check()?;
        for (i, (&amount, shared)) in m.exponents().iter().zip(&mut exponents).enumerate() {
            *shared = if i % 3 == 0 { 0 } else { (*shared).min(amount) };
        }
    }
    if p.is_zero() || exponents.iter().all(|&e| e == 0) {
        return Ok(p);
    }
    let common = Monomial::new(exponents);
    let shift = |coordinate: &Q| {
        let terms = coordinate
            .terms()
            .iter()
            .map(|(m, c)| {
                run.check()?;
                let shifted = m.divide(&common).ok_or(PolynomialError::NotDivisible)?;
                Ok((shifted, c.clone()))
            })
            .collect::<Result<Vec<_>, PolynomialError>>()?;
        Q::new(width, coordinate.order(), terms, run)
    };
    Ok(Pair {
        real: shift(&p.real)?,
        imaginary: shift(&p.imaginary)?,
    })
}
