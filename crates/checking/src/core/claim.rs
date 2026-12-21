//! Exact equality of partial scalar expressions. The input is a mechanical
//! lowering of handles; the reader, guard tests and domain checks run here.
use super::closed::Kind;
use super::gaussian::Gaussian;
use super::identity::{
    GaussianPolynomial as Pair, Obstruction, cross_difference, cross_products, vanish_together,
};
use super::reading::{self, ReadingAlgebra, Restrictions};
use verin_arithmetic::{ArithmeticError, Rational};
use verin_execution::Run;
use verin_polynomials::{
    MonomialOrder::Lexicographic, MultivariateRationalPolynomial as Q, PolynomialError,
};

type Checked<T> = Result<T, ArithmeticError>;

pub(super) fn checked<T>(x: Result<T, PolynomialError>) -> Checked<T> {
    match x {
        Ok(v) => Ok(v),
        Err(PolynomialError::Interrupted(i)) => Err(ArithmeticError::Interrupted(i)),
        Err(_) => Err(ArithmeticError::NotDetermined),
    }
}

pub(crate) struct Ring(pub(crate) usize);

impl ReadingAlgebra<Pair> for Ring {
    fn constant(&self, g: Gaussian) -> Pair {
        Pair {
            real: Q::constant(self.0, Lexicographic, g.real),
            imaginary: Q::constant(self.0, Lexicographic, g.imaginary),
        }
    }
    #[allow(clippy::manual_map)] // Option::map is opaque in the extracted dictionary.
    fn variable(&self, i: usize) -> Option<Pair> {
        match Q::variable(self.0, Lexicographic, i) {
            Some(real) => Some(Pair {
                real,
                imaginary: Q::constant(self.0, Lexicographic, Rational::ZERO),
            }),
            None => None,
        }
    }

    fn zero_polynomial(&self, p: &Pair) -> bool {
        p.is_zero()
    }

    // Decline this optional optimization: x^0 keeps the denominator
    // obligation even for a denominator equal to one.
    fn one_polynomial(&self, _: &Pair) -> bool {
        false
    }

    fn sum(&self, a: &Pair, b: &Pair, run: &Run) -> Checked<Pair> {
        checked(a.add(b, run))
    }

    fn product(&self, a: &Pair, b: &Pair, run: &Run) -> Checked<Option<Pair>> {
        Ok(Some(checked(a.multiply(b, run))?))
    }

    fn natural_power(&self, a: &Pair, n: u64, run: &Run) -> Checked<Option<Pair>> {
        if n == 0 {
            return Ok(Some(self.constant(Gaussian::ONE)));
        }
        Ok(Some(checked(a.positive_power(n, run))?))
    }
}

/// Each `UnlessEqual` adds the guard `left != right`. A missing argument
/// makes the guard false. No atom may disappear by cancellation.
pub(crate) enum Subject {
    Value(Kind),
    UnlessEqual(Box<Subject>, Kind, Kind),
}

fn contains(e: &Kind, i: usize) -> bool {
    match e {
        Kind::Atom(j) => *j == i,
        Kind::Binary(_, a, b) => contains(a, i) || contains(b, i),
        _ => false,
    }
}

pub(super) fn covered(e: &Kind, by: &Kind) -> bool {
    match e {
        Kind::Atom(i) => contains(by, *i),
        Kind::Binary(_, a, b) => covered(a, by) && covered(b, by),
        Kind::Literal(_) => true,
        _ => false,
    }
}

pub(super) fn value(s: &Subject) -> &Kind {
    match s {
        Subject::Value(e) => e,
        Subject::UnlessEqual(inner, _, _) => value(inner),
    }
}

pub(super) fn collect(rs: &Restrictions<Pair>, acc: Pair, run: &Run) -> Checked<Pair> {
    match rs {
        Restrictions::Empty => Ok(acc),
        Restrictions::Both(l, r) => collect(r, collect(l, acc, run)?, run),
        Restrictions::Nonzero(p, tail) => collect(tail, checked(acc.multiply(p, run))?, run),
    }
}

struct Form {
    top: Pair,
    bottom: Pair,
    domain: Pair,
}

fn read(ring: &Ring, e: &Kind, other: &Kind, lits: &[Rational], run: &Run) -> Checked<Form> {
    if !covered(e, other) {
        return Err(ArithmeticError::NotDetermined);
    }
    let Some(f) = reading::read(ring, e, lits, run)? else {
        return Err(ArithmeticError::NotDetermined);
    };
    let domain = collect(&f.restrictions, f.denominator.clone(), run)?;
    Ok(Form {
        top: f.numerator,
        bottom: f.denominator,
        domain,
    })
}

fn inspect(ring: &Ring, s: &Subject, other: &Kind, lits: &[Rational], run: &Run) -> Checked<Form> {
    match s {
        Subject::Value(e) => read(ring, e, other, lits, run),
        Subject::UnlessEqual(inner, l, r) => {
            let x = inspect(ring, inner, other, lits, run)?;
            let a = read(ring, l, other, lits, run)?;
            let b = read(ring, r, other, lits, run)?;
            let diff = checked(cross_difference(&a.top, &a.bottom, &b.top, &b.bottom, run))?;
            let guard = checked(a.domain.multiply(&b.domain, run))?;
            let guard = checked(guard.multiply(&diff, run))?;
            let domain = checked(x.domain.multiply(&guard, run))?;
            Ok(Form {
                top: x.top,
                bottom: x.bottom,
                domain,
            })
        }
    }
}

pub(super) fn factor(p: Pair) -> Obstruction {
    let a = p.real.witness_exponent();
    let b = p.imaginary.witness_exponent();
    Obstruction {
        polynomial: p,
        exponent: if a > b { a } else { b },
    }
}

pub(crate) fn proves(
    width: usize,
    l: &Subject,
    r: &Subject,
    lits: &[Rational],
    run: &Run,
) -> Checked<bool> {
    let ring = Ring(width);
    let a = inspect(&ring, l, value(r), lits, run)?;
    let b = inspect(&ring, r, value(l), lits, run)?;
    if !checked(cross_products(&a.top, &a.bottom, &b.top, &b.bottom, run))? {
        return Ok(false);
    }
    let x = factor(a.domain);
    let y = factor(b.domain);
    let left = std::slice::from_ref(&x);
    let right = std::slice::from_ref(&y);
    if !checked(vanish_together(left, right, run))? {
        return Ok(false);
    }
    checked(vanish_together(right, left, run))
}
