//! Recheck solution certificates without relying on the solver, polynomial
//! search, or simplification. Atom indices below the substitution length
//! are the unknowns, in order. Replacements are simultaneous, not recursive.
use super::algebra::{CertificateAlgebra, Cofactors, gcd_cofactors};
use super::claim::{self, Ring, Subject};
use super::closed::{self, Exact, Kind, Op};
use super::gaussian::Gaussian;
use super::identity::GaussianPolynomial as Pair;
use super::reading::ReadingAlgebra;
use ArithmeticError::NotDetermined as Decline;
use verin_arithmetic::{ArithmeticError, Rational};
use verin_execution::Run;
type Check<T> = Result<T, ArithmeticError>;

fn copy(op: &Op) -> Op {
    use super::closed::Comparison::*;
    match op {
        Op::Add => Op::Add,
        Op::Multiply => Op::Multiply,
        #[allow(clippy::manual_map)]
        Op::Power(r) => Op::Power(match r {
            None => None,
            Some(q) => Some(q.clone()),
        }),
        Op::Compare(r, b) => Op::Compare(
            match r {
                Equal => Equal,
                NotEqual => NotEqual,
                Less => Less,
                LessEqual => LessEqual,
            },
            *b,
        ),
    }
}
fn binary(op: Op, a: Kind, b: Kind) -> Kind {
    Kind::Binary(op, Box::new(a), Box::new(b))
}
fn rebuild(e: &Kind, values: &[Kind], replace: bool) -> Kind {
    match e {
        Kind::Atom(i) => {
            if replace && *i < values.len() {
                rebuild(&values[*i], values, false)
            } else {
                Kind::Atom(*i)
            }
        }
        Kind::Literal(i) => Kind::Literal(*i),
        Kind::Undefined => Kind::Undefined,
        Kind::Boolean(b) => Kind::Boolean(*b),
        Kind::Binary(op, a, b) => binary(
            copy(op),
            rebuild(a, values, replace),
            rebuild(b, values, replace),
        ),
        Kind::Select(c, a, b) => Kind::Select(
            Box::new(rebuild(c, values, replace)),
            Box::new(rebuild(a, values, replace)),
            Box::new(rebuild(b, values, replace)),
        ),
    }
}
pub(crate) fn substitute(e: &Kind, values: &[Kind]) -> Kind {
    rebuild(e, values, true)
}

/// A sum of case equations times proposed cofactor trees. The base is a
/// checked zero literal, padded only with total symbol slots.
pub(crate) enum Combination {
    Zero(usize),
    Pad(usize, Box<Combination>),
    Plus(Kind, Kind, Box<Combination>),
}
fn combine(c: Combination, lits: &[Rational]) -> Check<Kind> {
    match c {
        Combination::Zero(i) => {
            if coefficient(i, lits)?.is_zero() {
                Ok(Kind::Literal(i))
            } else {
                Err(Decline)
            }
        }
        Combination::Pad(i, tail) => Ok(binary(Op::Multiply, Kind::Atom(i), combine(*tail, lits)?)),
        Combination::Plus(g, q, tail) => Ok(binary(
            Op::Add,
            binary(Op::Multiply, g, q),
            combine(*tail, lits)?,
        )),
    }
}
pub(crate) fn residual(
    width: usize,
    e: Kind,
    c: Combination,
    lits: &[Rational],
    run: &Run,
) -> Check<bool> {
    claim::proves(
        width,
        &Subject::Value(e),
        &Subject::Value(combine(c, lits)?),
        lits,
        run,
    )
}

// Stage 4b's multiply-back test, instantiated with the concrete Stage 3
// ring. Equality is subtraction and the proved zero test, not sampled.
pub(super) struct ExactRing<'a>(pub(super) &'a Run);
impl ReadingAlgebra<Pair> for ExactRing<'_> {
    fn constant(&self, g: Gaussian) -> Pair {
        Ring(1).constant(g)
    }
    fn variable(&self, i: usize) -> Option<Pair> {
        Ring(1).variable(i)
    }
    fn zero_polynomial(&self, p: &Pair) -> bool {
        p.is_zero()
    }
    fn one_polynomial(&self, _: &Pair) -> bool {
        false
    }
    fn sum(&self, x: &Pair, y: &Pair, r: &Run) -> Check<Pair> {
        Ring(1).sum(x, y, r)
    }
    fn product(&self, x: &Pair, y: &Pair, r: &Run) -> Check<Option<Pair>> {
        Ring(1).product(x, y, r)
    }
    fn natural_power(&self, x: &Pair, n: u64, r: &Run) -> Check<Option<Pair>> {
        Ring(1).natural_power(x, n, r)
    }
}
impl CertificateAlgebra<Pair> for ExactRing<'_> {
    fn equal(&self, x: &Pair, y: &Pair) -> bool {
        match x.subtract(y, self.0) {
            Ok(d) => d.is_zero(),
            Err(_) => false,
        }
    }
}

/// Constant-first serialization of a RationalPolynomial into literal slots.
pub(crate) enum Coeffs {
    Last(usize),
    More(usize, Box<Coeffs>),
}
pub(crate) struct Dual {
    pub(crate) tree: Kind,
    pub(crate) p: Pair,
    pub(crate) d: Pair,
    pub(crate) degree: usize,
}
fn coefficient(i: usize, lits: &[Rational]) -> Check<Gaussian> {
    if i >= lits.len() {
        return Err(Decline);
    }
    Ok(Gaussian::real(lits[i].clone()))
}
pub(crate) fn horner(a: &Coeffs, nonzero: bool, lits: &[Rational], run: &Run) -> Check<Dual> {
    let ring = Ring(1);
    match a {
        Coeffs::Last(i) => {
            let c = coefficient(*i, lits)?;
            if nonzero && c.is_zero() {
                return Err(Decline);
            }
            Ok(Dual {
                tree: Kind::Literal(*i),
                p: ring.constant(c),
                d: ring.constant(Gaussian::ZERO),
                degree: 0,
            })
        }
        Coeffs::More(i, tail) => {
            let c = ring.constant(coefficient(*i, lits)?);
            let b = horner(tail, nonzero, lits, run)?;
            let Some(x) = ring.variable(0) else {
                return Err(Decline);
            };
            let xp = claim::checked(x.multiply(&b.p, run))?;
            let xd = claim::checked(x.multiply(&b.d, run))?;
            Ok(Dual {
                tree: binary(
                    Op::Add,
                    Kind::Literal(*i),
                    binary(Op::Multiply, Kind::Atom(0), b.tree),
                ),
                p: ring.sum(&c, &xp, run)?,
                d: ring.sum(&b.p, &xd, run)?,
                degree: b.degree + 1,
            })
        }
    }
}
pub(crate) struct Witness {
    pub p: Coeffs,
    pub g: Coeffs,
    pub a: Coeffs,
    pub b: Coeffs,
    pub s: Coeffs,
    pub t: Coeffs,
}
pub(crate) fn count(e: Kind, w: &Witness, lits: &[Rational], run: &Run) -> Check<usize> {
    let p = horner(&w.p, true, lits, run)?;
    if !claim::proves(1, &Subject::Value(e), &Subject::Value(p.tree), lits, run)? {
        return Err(Decline);
    }
    let g = horner(&w.g, true, lits, run)?;
    let a = horner(&w.a, false, lits, run)?;
    let b = horner(&w.b, false, lits, run)?;
    let s = horner(&w.s, false, lits, run)?;
    let t = horner(&w.t, false, lits, run)?;
    let c = Cofactors {
        a: &p.p,
        b: &p.d,
        gcd: &g.p,
        a_cofactor: &a.p,
        b_cofactor: &b.p,
    };
    if let Some(true) = gcd_cofactors(&ExactRing(run), c, Some((&s.p, &t.p)), run)?
        && g.degree <= p.degree
    {
        Ok(p.degree - g.degree)
    } else {
        Err(Decline)
    }
}

pub(crate) enum Members {
    End,
    Next(Kind, Box<Members>),
}
fn number(e: &Kind, lits: &[Rational], run: &Run) -> Check<Gaussian> {
    match closed::eval(e, lits, run)? {
        Exact::Number(g) => Ok(g),
        _ => Err(Decline),
    }
}
fn distinct(x: &Gaussian, rest: &Members, lits: &[Rational], run: &Run) -> Check<bool> {
    match rest {
        Members::End => Ok(true),
        Members::Next(y, tail) => {
            if x.subtract(&number(y, lits, run)?, run)?.is_zero() {
                return Ok(false);
            }
            distinct(x, tail, lits, run)
        }
    }
}
pub(crate) fn members(e: &Kind, roots: &Members, lits: &[Rational], run: &Run) -> Check<usize> {
    match roots {
        Members::End => Ok(0),
        Members::Next(y, tail) => {
            let x = number(y, lits, run)?;
            let r = substitute(e, std::slice::from_ref(y));
            if !number(&r, lits, run)?.is_zero() || !distinct(&x, tail, lits, run)? {
                return Err(Decline);
            }
            Ok(1 + members(e, tail, lits, run)?)
        }
    }
}

/// A true verdict certifies the *set*, not just every element. Preserve
/// the independently certified count for refuting too-short answers even
/// when the proposed members are outside exact evaluation.
pub(crate) fn solve(
    e: Kind,
    roots: &Members,
    w: &Witness,
    lits: &[Rational],
    run: &Run,
) -> Check<(usize, bool)> {
    let found = members(&e, roots, lits, run);
    let n = count(e, w, lits, run)?;
    match found {
        Ok(m) => Ok((n, m == n)),
        Err(Decline) => Ok((n, false)),
        Err(err) => Err(err),
    }
}
