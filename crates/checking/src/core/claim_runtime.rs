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
    let left = read(&ring, claim::value(l), r, lits, &mut a, run)?;
    let right = read(&ring, claim::value(r), l, lits, &mut b, run)?;
    if !checked(cross_products(
        &left.numerator,
        &left.denominator,
        &right.numerator,
        &right.denominator,
        run,
    ))? {
        return Ok(false);
    }
    // An unequal formal numerator cannot certify the claim, regardless of
    // which explicit guards it carries. Lower the guard polynomials only
    // after the value comparison succeeds.
    inspect_guards(&ring, l, r, lits, &mut a, run)?;
    inspect_guards(&ring, r, l, lits, &mut b, run)?;
    a.agrees_with(&b, run)
}

// An atom retained solely in a nonzero guard is still evaluated before
// a guarded result is defined. Its disappearance from the value alone
// is therefore not a reason to decline the domain proof.
fn covered(value: &Kind, subject: &Subject) -> bool {
    match value {
        Kind::Binary(_, a, b) => covered(a, subject) && covered(b, subject),
        _ => match subject {
            Subject::Value(other) => claim::covered(value, other),
            Subject::UnlessEqual(inner, a, b) => {
                claim::covered(value, a) || claim::covered(value, b) || covered(value, inner)
            }
        },
    }
}

fn read(
    ring: &Ring,
    value: &Kind,
    other: &Subject,
    lits: &[Rational],
    poles: &mut Poles,
    run: &Run,
) -> Checked<Fraction<Pair>> {
    if !covered(value, other) {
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

fn inspect_guards(
    ring: &Ring,
    s: &Subject,
    other: &Subject,
    lits: &[Rational],
    poles: &mut Poles,
    run: &Run,
) -> Checked<()> {
    match s {
        Subject::Value(_) => Ok(()),
        Subject::UnlessEqual(inner, l, r) => {
            inspect_guards(ring, inner, other, lits, poles, run)?;
            let a = read(ring, l, other, lits, poles, run)?;
            let b = read(ring, r, other, lits, poles, run)?;
            poles.push(checked(cross_difference(
                &a.numerator,
                &a.denominator,
                &b.numerator,
                &b.denominator,
                run,
            ))?);
            Ok(())
        }
    }
}
