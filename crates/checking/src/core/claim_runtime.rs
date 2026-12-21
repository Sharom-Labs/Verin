//! Keep the domain of a rational expression as a union of zero sets. Every
//! denominator in the strict reader comes from an inversion, which already
//! records its numerator and prior denominator as nonzero obligations.

use verin_arithmetic::{ArithmeticError, Rational};
use verin_execution::Run;

use super::claim::{self, Ring, Subject, checked};
use super::closed::Kind;
use super::domain_runtime::{Poles, collect};
use super::identity::{GaussianPolynomial as Pair, cross_difference, cross_products};
use super::reading::{self, Fraction, Restrictions};

type Checked<T> = Result<T, ArithmeticError>;

pub(crate) fn proves(
    width: usize,
    l: &Subject,
    r: &Subject,
    lits: &[Rational],
    run: &Run,
) -> Checked<bool> {
    let ring = Ring(width);
    let (mut a, mut b) = (Poles::default(), Poles::default());
    let left = inspect(&ring, l, claim::value(r), lits, &mut a, run)?;
    let right = inspect(&ring, r, claim::value(l), lits, &mut b, run)?;
    Ok(checked(cross_products(
        &left.numerator,
        &left.denominator,
        &right.numerator,
        &right.denominator,
        run,
    ))? && a.agrees_with(&b, run)?)
}

fn read(
    ring: &Ring,
    value: &Kind,
    other: &Kind,
    lits: &[Rational],
    poles: &mut Poles,
    run: &Run,
) -> Checked<Fraction<Pair>> {
    if !claim::covered(value, other) {
        return Err(ArithmeticError::NotDetermined);
    }
    let mut f = reading::read(ring, value, lits, run)?.ok_or(ArithmeticError::NotDetermined)?;
    collect(
        std::mem::replace(&mut f.restrictions, Restrictions::Empty),
        run,
        |p| {
            poles.push(p);
            Ok(())
        },
    )?;
    Ok(f)
}

fn inspect(
    ring: &Ring,
    s: &Subject,
    other: &Kind,
    lits: &[Rational],
    poles: &mut Poles,
    run: &Run,
) -> Checked<Fraction<Pair>> {
    match s {
        Subject::Value(e) => read(ring, e, other, lits, poles, run),
        Subject::UnlessEqual(inner, l, r) => {
            let value = inspect(ring, inner, other, lits, poles, run)?;
            let a = read(ring, l, other, lits, poles, run)?;
            let b = read(ring, r, other, lits, poles, run)?;
            poles.push(checked(cross_difference(
                &a.numerator,
                &a.denominator,
                &b.numerator,
                &b.denominator,
                run,
            ))?);
            Ok(value)
        }
    }
}
