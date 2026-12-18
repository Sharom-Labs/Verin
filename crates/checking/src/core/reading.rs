//! Strict rational-function reading of the Stage 2b tree. The polynomial
//! representation is a parameter: this module decides which products,
//! powers and nonzero conditions to emit, not how to store a polynomial.

use cedar_arithmetic::{ArithmeticError, Rational};
use cedar_execution::Run;

use super::closed::{self, Exact, Kind, Op};
use super::gaussian::Gaussian;

type Checked<T> = Result<T, ArithmeticError>;

/// An algebra of polynomials of one fixed width, with bounded operations.
/// A declined polynomial operation declines the reading, not the identity.
pub(crate) trait ReadingAlgebra<P> {
    fn constant(&self, value: Gaussian) -> P;
    fn variable(&self, index: usize) -> Option<P>;
    fn zero_polynomial(&self, value: &P) -> bool;
    fn one_polynomial(&self, value: &P) -> bool;
    fn sum(&self, a: &P, b: &P, run: &Run) -> Checked<P>;
    fn product(&self, a: &P, b: &P, run: &Run) -> Checked<Option<P>>;
    fn natural_power(&self, a: &P, n: u64, run: &Run) -> Checked<Option<P>>;
}

/// A catenable list of obstructions. Joining two readings does not copy
/// their domain conditions. Flattening this tree is only a storage choice.
pub(crate) enum Restrictions<P> {
    Empty,
    Both(Box<Restrictions<P>>, Box<Restrictions<P>>),
    Nonzero(P, Box<Restrictions<P>>),
}

pub(crate) struct Fraction<P> {
    pub numerator: P,
    pub denominator: P,
    pub restrictions: Restrictions<P>,
}

fn whole<P, A: ReadingAlgebra<P>>(algebra: &A, numerator: P) -> Fraction<P> {
    Fraction {
        numerator,
        denominator: algebra.constant(Gaussian::ONE),
        restrictions: Restrictions::Empty,
    }
}

pub(crate) fn product<P, A: ReadingAlgebra<P>>(
    algebra: &A,
    a: Fraction<P>,
    b: Fraction<P>,
    run: &Run,
) -> Checked<Option<Fraction<P>>> {
    let Some(numerator) = algebra.product(&a.numerator, &b.numerator, run)? else {
        return Ok(None);
    };
    let Some(denominator) = algebra.product(&a.denominator, &b.denominator, run)? else {
        return Ok(None);
    };
    if algebra.zero_polynomial(&denominator) {
        return Ok(None);
    }
    Ok(Some(Fraction {
        numerator,
        denominator,
        restrictions: Restrictions::Both(Box::new(a.restrictions), Box::new(b.restrictions)),
    }))
}

pub(crate) fn sum<P, A: ReadingAlgebra<P>>(
    algebra: &A,
    a: Fraction<P>,
    b: Fraction<P>,
    run: &Run,
) -> Checked<Option<Fraction<P>>> {
    let Some(left) = algebra.product(&a.numerator, &b.denominator, run)? else {
        return Ok(None);
    };
    let Some(right) = algebra.product(&b.numerator, &a.denominator, run)? else {
        return Ok(None);
    };
    let Some(denominator) = algebra.product(&a.denominator, &b.denominator, run)? else {
        return Ok(None);
    };
    let numerator = algebra.sum(&left, &right, run)?;
    if algebra.zero_polynomial(&denominator) {
        return Ok(None);
    }
    Ok(Some(Fraction {
        numerator,
        denominator,
        restrictions: Restrictions::Both(Box::new(a.restrictions), Box::new(b.restrictions)),
    }))
}

#[allow(clippy::manual_range_contains)] // Keep range traits out of extraction.
pub(crate) fn raised<P, A: ReadingAlgebra<P>>(
    algebra: &A,
    a: Fraction<P>,
    exponent: i64,
    run: &Run,
) -> Checked<Option<Fraction<P>>> {
    // All callers use bounded exponents. Check here too, so the magnitude
    // calculation cannot overflow even at i64::MIN.
    if exponent < -4096 || exponent > 4096 {
        return Ok(None);
    }
    let power = if exponent < 0 {
        (-exponent) as u64
    } else {
        exponent as u64
    };
    if exponent < 0 && algebra.zero_polynomial(&a.numerator) {
        // Never let an identically zero reciprocal into cross products.
        return Ok(None);
    }
    let Some(top) = algebra.natural_power(&a.numerator, power, run)? else {
        return Ok(None);
    };
    let Some(bottom) = algebra.natural_power(&a.denominator, power, run)? else {
        return Ok(None);
    };
    let mut restrictions = a.restrictions;
    let (numerator, denominator) = if exponent < 0 {
        restrictions = Restrictions::Nonzero(a.denominator, Box::new(restrictions));
        restrictions = Restrictions::Nonzero(a.numerator, Box::new(restrictions));
        (bottom, top)
    } else {
        if exponent == 0 && !algebra.one_polynomial(&a.denominator) {
            // Even exponent zero must preserve undefinedness of the base.
            restrictions = Restrictions::Nonzero(a.denominator, Box::new(restrictions));
        }
        (top, bottom)
    };
    if algebra.zero_polynomial(&denominator) {
        return Ok(None);
    }
    Ok(Some(Fraction {
        numerator,
        denominator,
        restrictions,
    }))
}

fn integer(e: &Kind, literals: &[Rational]) -> Option<i64> {
    let Kind::Literal(i) = e else { return None };
    if *i >= literals.len() {
        return None;
    }
    let q = &literals[*i];
    if let Some(1) = q.denominator().to_i64() {
        q.numerator().to_i64()
    } else {
        None
    }
}

pub(crate) fn read<P, A: ReadingAlgebra<P>>(
    algebra: &A,
    e: &Kind,
    literals: &[Rational],
    run: &Run,
) -> Checked<Option<Fraction<P>>> {
    match e {
        Kind::Literal(i) if *i < literals.len() => Ok(Some(whole(
            algebra,
            algebra.constant(Gaussian::real(literals[*i].clone())),
        ))),
        Kind::Atom(i) => match algebra.variable(*i) {
            Some(p) => Ok(Some(whole(algebra, p))),
            None => Ok(None),
        },
        Kind::Binary(Op::Power(_), a, b) => {
            if let Some(exponent) = integer(b, literals) {
                let Some(base) = read(algebra, a, literals, run)? else {
                    return Ok(None);
                };
                raised(algebra, base, exponent, run)
            } else {
                // The adapter currently uses this for I. Reuse the proved
                // exact evaluator, not an adapter-supplied constant value.
                let (Kind::Literal(_), Kind::Literal(_)) = (&**a, &**b) else {
                    return Ok(None);
                };
                match closed::eval(e, literals, run)? {
                    Exact::Number(v) => Ok(Some(whole(algebra, algebra.constant(v)))),
                    _ => Ok(None),
                }
            }
        }
        Kind::Binary(op, a, b) => match op {
            Op::Add | Op::Multiply => {
                let Some(left) = read(algebra, a, literals, run)? else {
                    return Ok(None);
                };
                let Some(right) = read(algebra, b, literals, run)? else {
                    return Ok(None);
                };
                if let Op::Add = op {
                    sum(algebra, left, right, run)
                } else {
                    product(algebra, left, right, run)
                }
            }
            _ => Ok(None),
        },
        _ => Ok(None),
    }
}
