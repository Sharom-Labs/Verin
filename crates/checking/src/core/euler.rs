//! Rational functions on exponential coordinates. The proposed lattice
//! denominator is a hint: every frequency must be an exact integer.
use super::claim::{Ring, checked, collect, factor};
use super::gaussian::Gaussian;
use super::identity::{
    GaussianPolynomial as Pair, Obstruction, cross_difference, cross_products, vanish_together,
};
use super::reading::{self, Fraction, ReadingAlgebra, Restrictions};
use verin_arithmetic::{ArithmeticError, Rational};
use verin_execution::Run;

type Checked<T> = Result<T, ArithmeticError>;
use ArithmeticError::NotDetermined as Decline;

/// Basis zero is the constant one. A scale is a literal, not a proposed
/// value for a subexpression. Sums and scales can nest in either order.
#[derive(Clone)]
pub(crate) enum Linear {
    Basis(usize),
    Sum(Box<Linear>, Box<Linear>),
    Scale(Gaussian, Box<Linear>),
}

pub(crate) enum Wave {
    Exp,
    Sin,
    Cos,
    Tan,
    Sinh,
    Cosh,
    Tanh,
}

pub(crate) enum Term {
    Constant(Gaussian),
    Symbol(usize),
    Wave(Wave, Linear),
    Add(Box<Term>, Box<Term>),
    Multiply(Box<Term>, Box<Term>),
    Power(Box<Term>, i64),
}

pub(crate) enum Side {
    Value(Term),
    UnlessEqual(Box<Side>, Term, Term),
}

struct Ratio {
    p: Pair,
    q: Pair,
}
pub(super) struct Reading {
    pub(super) f: Fraction<Pair>,
    unit: Pair,
}
struct Form {
    top: Pair,
    bottom: Pair,
    domain: Pair,
    unit: Pair,
}

fn one(r: &Ring) -> Pair {
    r.constant(Gaussian::ONE)
}
fn var(r: &Ring, i: usize) -> Checked<Pair> {
    match r.variable(i) {
        Some(x) => Ok(x),
        None => Err(Decline),
    }
}
fn mul(a: &Pair, b: &Pair, run: &Run) -> Checked<Pair> {
    checked(a.multiply(b, run))
}

fn mode(r: &Ring, i: usize, k: &Rational, run: &Run) -> Checked<Ratio> {
    if let Some(1) = k.denominator().to_i64()
        && let Some(n) = k.numerator().to_i64()
    {
        if n == 0 {
            return Ok(Ratio {
                p: one(r),
                q: one(r),
            });
        }
        let x = var(r, i)?;
        if n > 0 {
            return Ok(Ratio {
                p: checked(x.positive_power(n as u64, run))?,
                q: one(r),
            });
        }
        if n >= -4096 {
            return Ok(Ratio {
                p: one(r),
                q: checked(x.positive_power((-n) as u64, run))?,
            });
        }
    }
    Err(Decline)
}
fn join(a: Ratio, b: Ratio, run: &Run) -> Checked<Ratio> {
    Ok(Ratio {
        p: mul(&a.p, &b.p, run)?,
        q: mul(&a.q, &b.q, run)?,
    })
}
fn linear(r: &Ring, x: &Linear, k: &Gaussian, run: &Run) -> Checked<Ratio> {
    match x {
        Linear::Basis(i) => {
            let a = mode(r, 3 * *i + 1, &k.real, run)?;
            let b = mode(r, 3 * *i + 2, &k.imaginary, run)?;
            join(a, b, run)
        }
        Linear::Sum(a, b) => join(linear(r, a, k, run)?, linear(r, b, k, run)?, run),
        Linear::Scale(c, a) => linear(r, a, &k.multiply(c, run)?, run),
    }
}
fn fraction(p: Pair, q: Pair, unit: Pair) -> Checked<Reading> {
    if q.is_zero() {
        return Err(Decline);
    }
    Ok(Reading {
        f: Fraction {
            numerator: p,
            denominator: q,
            restrictions: Restrictions::Empty,
        },
        unit,
    })
}
fn wave(r: &Ring, d: &Gaussian, w: &Wave, x: &Linear, run: &Run) -> Checked<Reading> {
    let circular = matches!(w, Wave::Sin | Wave::Cos | Wave::Tan);
    let v = if circular {
        linear(r, x, &d.multiply(&Gaussian::UNIT, run)?, run)?
    } else {
        linear(r, x, d, run)?
    };
    let unit = mul(&v.p, &v.q, run)?;
    if matches!(w, Wave::Exp) {
        return fraction(v.p, v.q, unit);
    }
    let p = mul(&v.p, &v.p, run)?;
    let q = mul(&v.q, &v.q, run)?;
    let sum = checked(p.add(&q, run))?;
    let diff = checked(p.subtract(&q, run))?;
    let i = r.constant(Gaussian::UNIT);
    let twice = checked(unit.add(&unit, run))?;
    match w {
        Wave::Exp => Err(Decline),
        Wave::Sin => fraction(diff, mul(&twice, &i, run)?, unit),
        Wave::Cos | Wave::Cosh => fraction(sum, twice, unit),
        Wave::Tan => fraction(diff, mul(&sum, &i, run)?, unit),
        Wave::Sinh => fraction(diff, twice, unit),
        Wave::Tanh => fraction(diff, sum, unit),
    }
}
fn finish(f: Option<Fraction<Pair>>, unit: Pair) -> Checked<Reading> {
    match f {
        Some(f) => Ok(Reading { f, unit }),
        None => Err(Decline),
    }
}
pub(super) fn read(r: &Ring, d: &Gaussian, e: &Term, run: &Run) -> Checked<Reading> {
    match e {
        Term::Constant(g) => fraction(r.constant(g.clone()), one(r), one(r)),
        Term::Symbol(i) => fraction(var(r, 3 * *i)?, one(r), one(r)),
        Term::Wave(w, x) => wave(r, d, w, x, run),
        Term::Add(l, b) => {
            let a = read(r, d, l, run)?;
            let b = read(r, d, b, run)?;
            finish(reading::sum(r, a.f, b.f, run)?, mul(&a.unit, &b.unit, run)?)
        }
        Term::Multiply(l, b) => {
            let a = read(r, d, l, run)?;
            let b = read(r, d, b, run)?;
            finish(
                reading::product(r, a.f, b.f, run)?,
                mul(&a.unit, &b.unit, run)?,
            )
        }
        Term::Power(base, k) => {
            let a = read(r, d, base, run)?;
            finish(reading::raised(r, a.f, *k, run)?, a.unit)
        }
    }
}
fn form(r: &Ring, d: &Gaussian, e: &Term, run: &Run) -> Checked<Form> {
    let a = read(r, d, e, run)?;
    let domain = collect(&a.f.restrictions, a.f.denominator.clone(), run)?;
    Ok(Form {
        top: a.f.numerator,
        bottom: a.f.denominator,
        domain,
        unit: a.unit,
    })
}
fn inspect(r: &Ring, d: &Gaussian, s: &Side, run: &Run) -> Checked<Form> {
    match s {
        Side::Value(e) => form(r, d, e, run),
        Side::UnlessEqual(inner, l, b) => {
            let x = inspect(r, d, inner, run)?;
            let a = form(r, d, l, run)?;
            let b = form(r, d, b, run)?;
            let diff = checked(cross_difference(&a.top, &a.bottom, &b.top, &b.bottom, run))?;
            let ab = mul(&a.domain, &b.domain, run)?;
            let guard = mul(&ab, &diff, run)?;
            let domain = mul(&x.domain, &guard, run)?;
            let u = mul(&a.unit, &b.unit, run)?;
            let unit = mul(&x.unit, &u, run)?;
            Ok(Form {
                top: x.top,
                bottom: x.bottom,
                domain,
                unit,
            })
        }
    }
}
/// Try low-multiplicity divisibility witnesses before the degree bound.
/// Clearing Laurent denominators can make that bound much larger than
/// the multiplicities of the actual domain factors. Only an exact
/// division witnesses the inclusion, regardless of the exponent used.
fn domain_inclusion(target: &mut Obstruction, source: &Obstruction, run: &Run) -> Checked<bool> {
    let bound = target.exponent;
    target.exponent = 1;
    let source = std::slice::from_ref(source);
    loop {
        let result = checked(vanish_together(std::slice::from_ref(target), source, run));
        if target.exponent == bound {
            return result;
        }
        match result {
            Err(Decline) => {
                target.exponent = if target.exponent < 4 {
                    (2 * target.exponent).min(bound)
                } else {
                    bound
                };
            }
            other => return other,
        }
    }
}

/// Clearing the coordinate hyperplanes on *both* sides avoids cancelling
/// monomials: the common padding is proved nonzero at every specialization.
pub(crate) fn proves(width: usize, d: &Gaussian, l: &Side, r: &Side, run: &Run) -> Checked<bool> {
    if d.is_zero() {
        return Ok(false);
    }
    let ring = Ring(width);
    let a = inspect(&ring, d, l, run)?;
    let b = inspect(&ring, d, r, run)?;
    if !checked(cross_products(&a.top, &a.bottom, &b.top, &b.bottom, run))? {
        return Ok(false);
    }
    let unit = mul(&a.unit, &b.unit, run)?;
    let mut x = factor(mul(&a.domain, &unit, run)?);
    let mut y = factor(mul(&b.domain, &unit, run)?);
    if !domain_inclusion(&mut x, &y, run)? {
        return Ok(false);
    }
    domain_inclusion(&mut y, &x, run)
}

/// For claims explicitly restricted to the intersection of two domains.
/// Never use this for a derivative result: it could introduce new holes.
pub(crate) fn agrees(width: usize, d: &Gaussian, l: &Term, r: &Side, run: &Run) -> Checked<bool> {
    if d.is_zero() {
        return Ok(false);
    }
    let ring = Ring(width);
    let a = form(&ring, d, l, run)?;
    let b = inspect(&ring, d, r, run)?;
    checked(cross_products(&a.top, &a.bottom, &b.top, &b.bottom, run))
}
