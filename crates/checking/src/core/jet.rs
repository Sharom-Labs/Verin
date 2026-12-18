//! Sparse jets in z, L and a parameter. z is a local uniformizer (so a
//! Puiseux power has integral degree); L can grow, but slower than every
//! negative power. Precision k means O(z^k L^N) for some N, not O(z^k).
//! The final comparison checks power k as well, including its log degree.
use super::gaussian::Gaussian;
use ArithmeticError::NotDetermined as Decline;
use cedar_arithmetic::ArithmeticError;
use cedar_execution::Run;

type Check<T> = Result<T, ArithmeticError>;

pub(crate) struct Mono {
    pub degree: usize,
    pub logs: usize,
    pub param: usize,
    pub scalar: Gaussian,
}

enum Sparse {
    End,
    More(Mono, Box<Sparse>),
}
use Sparse::{End, More};

pub(crate) enum Germ {
    Leaf(Mono),
    Add(Box<Germ>, Box<Germ>),
    Mul(Box<Germ>, Box<Germ>),
    /// Divide out z^k. A hint only: the discarded prefix must vanish.
    Remove(usize, Box<Germ>),
    /// exp(u) or log(1-u), at a vanishing u.
    Compose(bool, Box<Germ>),
}

fn cons(m: Mono, tail: Sparse) -> Check<Sparse> {
    if m.scalar.is_zero() {
        return Ok(tail);
    }
    Ok(More(m, Box::new(tail)))
}
fn insert(m: Mono, s: Sparse, fuel: usize, run: &Run) -> Check<Sparse> {
    if fuel == 0 {
        return Err(Decline);
    }
    match s {
        End => cons(m, End),
        More(a, tail) => {
            if m.degree == a.degree && m.logs == a.logs && m.param == a.param {
                let c = m.scalar.add(&a.scalar, run)?;
                cons(Mono { scalar: c, ..m }, *tail)
            } else {
                Ok(More(a, Box::new(insert(m, *tail, fuel - 1, run)?)))
            }
        }
    }
}
fn sum(a: Sparse, b: Sparse, run: &Run) -> Check<Sparse> {
    match a {
        End => Ok(b),
        More(x, r) => sum(*r, insert(x, b, 128, run)?, run),
    }
}
fn unit(c: Gaussian) -> Mono {
    Mono {
        degree: 0,
        logs: 0,
        param: 0,
        scalar: c,
    }
}
fn row(x: &Mono, b: &Sparse, out: Sparse, cap: usize, run: &Run) -> Check<Sparse> {
    match b {
        End => Ok(out),
        More(y, r) => {
            let degree = x.degree + y.degree;
            if degree >= cap {
                return row(x, r, out, cap, run);
            }
            let m = Mono {
                degree,
                logs: x.logs + y.logs,
                param: x.param + y.param,
                scalar: x.scalar.multiply(&y.scalar, run)?,
            };
            row(x, r, insert(m, out, 128, run)?, cap, run)
        }
    }
}
fn product(a: &Sparse, b: &Sparse, out: Sparse, cap: usize, run: &Run) -> Check<Sparse> {
    match a {
        End => Ok(out),
        More(x, r) => product(r, b, row(x, b, out, cap, run)?, cap, run),
    }
}
fn remove(k: usize, a: Sparse) -> Check<Sparse> {
    match a {
        End => Ok(End),
        More(x, r) => {
            if x.degree < k {
                return Err(Decline);
            }
            Ok(More(
                Mono {
                    degree: x.degree - k,
                    ..x
                },
                Box::new(remove(k, *r)?),
            ))
        }
    }
}
fn fits(a: &Sparse, k: usize, l: usize) -> bool {
    match a {
        End => true,
        More(x, r) => {
            if x.degree < k {
                return false;
            }
            if x.degree == k && x.logs > l {
                return false;
            }
            fits(r, k, l)
        }
    }
}
struct State {
    power: Sparse,
    weight: Gaussian,
    total: Sparse,
}
/// At step n the power is u^n and weight is 1/n!. For log(1-u),
/// use -1/n instead, with no constant term.
fn taylor(log: bool, u: &Sparse, n: i64, cap: usize, run: &Run) -> Check<State> {
    if n == 0 {
        let total = if log {
            End
        } else {
            More(unit(Gaussian::ONE), Box::new(End))
        };
        return Ok(State {
            power: More(unit(Gaussian::ONE), Box::new(End)),
            weight: Gaussian::ONE,
            total,
        });
    }
    let prev = taylor(log, u, n - 1, cap, run)?;
    let power = product(&prev.power, u, End, cap, run)?;
    let c = if log {
        Gaussian::from_i64(-1)
    } else {
        prev.weight
    };
    let inv = Gaussian::from_i64(n).reciprocal(run)?;
    let weight = c.multiply(&inv, run)?;
    let total = row(&unit(weight.clone()), &power, prev.total, cap, run)?;
    Ok(State {
        power,
        weight,
        total,
    })
}
fn read(e: &Germ, cap: usize, run: &Run) -> Check<Sparse> {
    match e {
        Germ::Leaf(x) => cons(
            Mono {
                scalar: x.scalar.clone(),
                ..*x
            },
            End,
        ),
        Germ::Add(a, b) => sum(read(a, cap, run)?, read(b, cap, run)?, run),
        Germ::Mul(a, b) => product(&read(a, cap, run)?, &read(b, cap, run)?, End, cap, run),
        Germ::Remove(k, a) => remove(*k, read(a, cap + *k, run)?),
        Germ::Compose(log, a) => {
            if cap > 128 {
                return Err(Decline);
            }
            let u = read(a, cap, run)?;
            if !fits(&u, 1, usize::MAX) {
                return Err(Decline);
            }
            Ok(taylor(*log, &u, cap as i64, cap, run)?.total)
        }
    }
}
/// Include the order itself to check the logarithmic weight of the O term.
pub(crate) fn check(source: &Germ, claimed: &Germ, k: usize, l: usize, run: &Run) -> Check<bool> {
    let cap = k + 1;
    let a = read(source, cap, run)?;
    let b = read(claimed, cap, run)?;
    let diff = row(&unit(Gaussian::from_i64(-1)), &b, a, cap, run)?;
    Ok(fits(&diff, k, l))
}

use super::closed::{self, Comparison, Exact, Kind};
use cedar_arithmetic::Rational;

/// The proposed value is not supplied by a Taylor jet or by a sampler.
/// It must denote a finite number in the extracted closed evaluator.
pub(crate) fn finite(e: &Germ, answer: &Kind, literals: &[Rational], run: &Run) -> Check<bool> {
    match closed::eval(answer, literals, run)? {
        Exact::Number(c) => check(e, &Germ::Leaf(unit(c)), 1, 0, run),
        _ => Ok(false),
    }
}

pub(crate) enum Direction {
    Positive,
    Negative,
    Unsigned,
}

/// `e` represents z^p times the function, with z positive for signed
/// directions. Check an untrusted leading term by bounding the residual.
pub(crate) fn pole(e: &Germ, p: usize, c: &Gaussian, dir: &Direction, run: &Run) -> Check<bool> {
    if p == 0 {
        return Ok(false);
    }
    let sign = match dir {
        Direction::Positive => closed::truth(&Comparison::Less, &Gaussian::ZERO, c, run)?,
        Direction::Negative => closed::truth(&Comparison::Less, c, &Gaussian::ZERO, run)?,
        Direction::Unsigned => closed::truth(&Comparison::NotEqual, c, &Gaussian::ZERO, run)?,
    };
    match sign {
        Exact::Boolean(true) => check(e, &Germ::Leaf(unit(c.clone())), 1, 0, run),
        _ => Ok(false),
    }
}
