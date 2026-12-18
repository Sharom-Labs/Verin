//! Real root certificates. The search supplies a signed remainder chain
//! and its quotients. No division or polynomial gcd is trusted here.
use super::algebra::CertificateAlgebra;
use super::claim::Ring;
use super::gaussian::Gaussian;
use super::identity::GaussianPolynomial as Pair;
use super::reading::ReadingAlgebra;
use super::solutions::{Coeffs, Dual, ExactRing, horner};
use ArithmeticError::NotDetermined as No;
use cedar_arithmetic::{ArithmeticError, Rational as Q};
use cedar_execution::Run;
type Check<T> = Result<T, ArithmeticError>;

pub(crate) enum Chain {
    End,
    Step(Coeffs, Coeffs, Box<Chain>),
}

// At every step p + r = k q; the next step certifies r, with the
// empty suffix denoting zero. Thus r is the *negative* remainder.
fn sequence(p: &Dual, chain: &Chain, lits: &[Q], run: &Run) -> Check<Pair> {
    let ring = Ring(1);
    match chain {
        Chain::End => Ok(ring.constant(Gaussian::ZERO)),
        Chain::Step(next, quotient, tail) => {
            let q = horner(next, true, lits, run)?;
            if q.degree >= p.degree {
                return Err(No);
            }
            let r = sequence(&q, tail, lits, run)?;
            let k = horner(quotient, false, lits, run)?;
            let sum = ring.sum(&p.p, &r, run)?;
            let Some(prod) = ring.product(&q.p, &k.p, run)? else {
                return Err(No);
            };
            if !ExactRing(run).equal(&sum, &prod) {
                return Err(No);
            }
            Ok(q.p)
        }
    }
}
fn at(p: &Coeffs, x: &Q, lits: &[Q], run: &Run) -> Check<Q> {
    match p {
        Coeffs::Last(i) => {
            if *i < lits.len() {
                Ok(lits[*i].clone())
            } else {
                Err(No)
            }
        }
        Coeffs::More(i, t) => {
            if *i >= lits.len() {
                return Err(No);
            }
            let v = at(t, x, lits, run)?;
            Ok(lits[*i].add(&x.multiply(&v, run)?, run)?)
        }
    }
}
fn variations(chain: &Chain, x: &Q, negative: bool, lits: &[Q], run: &Run) -> Check<usize> {
    match chain {
        Chain::End => Ok(0),
        Chain::Step(q, _, tail) => {
            let y = at(q, x, lits, run)?;
            if y.is_zero() {
                return variations(tail, x, negative, lits, run);
            }
            let sign = y.numerator().is_negative();
            let n = variations(tail, x, sign, lits, run)?;
            if sign == negative { Ok(n) } else { Ok(n + 1) }
        }
    }
}
fn endpoint(p: &Coeffs, chain: &Chain, x: &Q, lits: &[Q], run: &Run) -> Check<usize> {
    let y = at(p, x, lits, run)?;
    if y.is_zero() {
        return Err(No);
    }
    variations(chain, x, y.numerator().is_negative(), lits, run)
}
pub(crate) fn less(a: &Q, b: &Q, run: &Run) -> Check<bool> {
    Ok(a.subtract(b, run)?.numerator().is_negative())
}
pub(crate) struct Interval {
    pub lo: Q,
    pub hi: Q,
}
pub(crate) fn isolate(
    p: &Coeffs,
    chain: &Chain,
    area: &Interval,
    lits: &[Q],
    run: &Run,
) -> Check<bool> {
    let a = &area.lo;
    let b = &area.hi;
    if a == b {
        return Ok(at(p, a, lits, run)?.is_zero());
    }
    if !less(a, b, run)? {
        return Err(No);
    }
    let h = horner(p, true, lits, run)?;
    let q = sequence(&h, chain, lits, run)?;
    if !ExactRing(run).equal(&h.d, &q) {
        return Err(No);
    }
    let left = endpoint(p, chain, a, lits, run)?;
    let right = endpoint(p, chain, b, lits, run)?;
    Ok(left == right + 1)
}

// Touching ends are safe if at least one interval is open there.
pub(crate) fn separated(a: &Interval, b: &Interval, run: &Run) -> Check<bool> {
    if less(&a.hi, &b.lo, run)? {
        return Ok(true);
    }
    if a.hi != b.lo {
        return Ok(false);
    }
    if less(&a.lo, &a.hi, run)? {
        return Ok(true);
    }
    less(&b.lo, &b.hi, run)
}

// A quotient tower is presented by its triangular defining equations.
// Recheck a zero remainder as an ideal combination, so the power-basis
// layout, pivot choices and dimension never enter the proof.
use super::closed::Kind;
use super::solutions::{Combination, residual, substitute};
pub(crate) fn annuls(
    width: usize,
    p: &Coeffs,
    e: &Kind,
    c: Combination,
    lits: &[Q],
    run: &Run,
) -> Check<bool> {
    let h = horner(p, true, lits, run)?;
    let target = substitute(&h.tree, std::slice::from_ref(e));
    residual(width, target, c, lits, run)
}

// The proposed bounds need not be tight. Verify them using directed
// inequalities, including the branch choice of real square roots.
pub(crate) fn inside(x: &Q, a: &Interval, run: &Run) -> Check<bool> {
    if less(x, &a.lo, run)? {
        return Ok(false);
    }
    if less(&a.hi, x, run)? {
        return Ok(false);
    }
    Ok(true)
}
pub(crate) fn contains(a: &Interval, b: &Interval, run: &Run) -> Check<bool> {
    if less(&b.lo, &a.lo, run)? {
        return Ok(false);
    }
    if less(&a.hi, &b.hi, run)? {
        return Ok(false);
    }
    Ok(true)
}
pub(crate) fn sum(a: &Interval, b: &Interval, c: &Interval, run: &Run) -> Check<bool> {
    contains(
        c,
        &Interval {
            lo: a.lo.add(&b.lo, run)?,
            hi: a.hi.add(&b.hi, run)?,
        },
        run,
    )
}
fn corner(x: &Q, y: &Q, c: &Interval, run: &Run) -> Check<bool> {
    inside(&x.multiply(y, run)?, c, run)
}
pub(crate) fn product(a: &Interval, b: &Interval, c: &Interval, run: &Run) -> Check<bool> {
    if !corner(&a.lo, &b.lo, c, run)? {
        return Ok(false);
    }
    if !corner(&a.hi, &b.lo, c, run)? {
        return Ok(false);
    }
    if !corner(&a.lo, &b.hi, c, run)? {
        return Ok(false);
    }
    corner(&a.hi, &b.hi, c, run)
}
pub(crate) fn radical(a: &Interval, c: &Interval, run: &Run) -> Check<bool> {
    if c.lo.numerator().is_negative() {
        return Ok(false);
    }
    if c.hi.numerator().is_negative() {
        return Ok(false);
    }
    contains(
        &Interval {
            lo: c.lo.multiply(&c.lo, run)?,
            hi: c.hi.multiply(&c.hi, run)?,
        },
        a,
        run,
    )
}

pub(crate) enum Rows {
    End,
    More(Coeffs, Chain, Interval, Box<Rows>),
}
fn rows(xs: &Rows, lits: &[Q], run: &Run) -> Check<usize> {
    match xs {
        Rows::End => Ok(0),
        Rows::More(p, chain, a, tail) => {
            if !isolate(p, chain, a, lits, run)? {
                return Err(No);
            }
            if let Rows::More(_, _, b, _) = &**tail
                && !separated(a, b, run)?
            {
                return Err(No);
            }
            Ok(1 + rows(tail, lits, run)?)
        }
    }
}
// `product` is the literal product of the decoded factors, repeated
// with multiplicity. The witness polynomial is the input, not a fresh
// expansion. A maximal distinct count excludes repeated/shared roots.
pub(crate) fn verify(
    product: Kind,
    w: &super::solutions::Witness,
    xs: &Rows,
    lits: &[Q],
    run: &Run,
) -> Check<bool> {
    let n = super::solutions::count(product, w, lits, run)?;
    Ok(rows(xs, lits, run)? == n)
}

pub(crate) mod complex;
