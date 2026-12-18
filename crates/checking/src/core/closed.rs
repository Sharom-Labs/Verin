//! Exact evaluation only. No point sampler, enclosure hooks or context.
//! Atoms are partial: even their definedness is unknown. A root attached to
//! a power is a proposal, never evidence (see `Gaussian::power_with_root`).

use super::gaussian::{Gaussian, PowerResult};
use cedar_arithmetic::{ArithmeticError, Rational};
use cedar_execution::Run;

// Distinct type names keep Aeneas discriminant instances disjoint from translation.
pub use ClosedKind as Kind;
pub use Comparison as Relation;

pub enum Comparison {
    Equal,
    NotEqual,
    Less,
    LessEqual,
}

pub enum Op {
    Add,
    Multiply,
    Power(Option<Rational>),
    // Undefined sides are false in guards, undefined in piecewise tests.
    Compare(Relation, bool),
}

pub enum ClosedKind {
    Literal(usize),
    Atom(usize),
    Undefined,
    Boolean(bool),
    Binary(Op, Box<Kind>, Box<Kind>),
    Select(Box<Kind>, Box<Kind>, Box<Kind>),
}

pub enum Exact {
    Number(Gaussian),
    Boolean(bool),
    Undefined,
    Unknown,
}

pub enum Property {
    Equation(Kind, Kind, Kind),
    Assume(Kind, Kind, Kind),
    Step(Kind, Kind, Kind),
    Value(Gaussian, Kind),
}

fn power(
    x: &Gaussian,
    y: &Gaussian,
    root: &Option<Rational>,
    run: &Run,
) -> Result<Exact, ArithmeticError> {
    // Decide the domain at zero before narrowing the exponent or declining
    // non-real powers. Cedar admits 0^0 and 0^w for positive real part.
    if x.is_zero() {
        if y.is_zero() {
            return Ok(Exact::Number(Gaussian::ONE));
        }
        if y.real.is_zero() || y.real.numerator().is_negative() {
            return Ok(Exact::Undefined);
        }
        return Ok(Exact::Number(Gaussian::ZERO));
    }
    if !y.is_real() {
        return Ok(Exact::Unknown);
    }
    let Some(p) = y.real.numerator().to_i64() else {
        return Ok(Exact::Unknown);
    };
    let Some(q) = y.real.denominator().to_i64() else {
        return Ok(Exact::Unknown);
    };
    // Option::clone is opaque to extraction.
    #[allow(clippy::manual_map)]
    let proposal = match root {
        None => None,
        Some(v) => Some(v.clone()),
    };
    Ok(match x.power_with_root(p, q, proposal, run)? {
        PowerResult::Value(v) => Exact::Number(v),
        PowerResult::Undefined => Exact::Undefined,
        PowerResult::NotExact => Exact::Unknown,
    })
}

pub(super) fn truth(
    r: &Relation,
    x: &Gaussian,
    y: &Gaussian,
    run: &Run,
) -> Result<Exact, ArithmeticError> {
    if let Relation::Equal = r {
        return Ok(Exact::Boolean(x == y));
    }
    if let Relation::NotEqual = r {
        return Ok(Exact::Boolean(!(x == y)));
    }
    if !x.is_real() || !y.is_real() {
        return Ok(Exact::Unknown);
    }
    let diff = x.real.subtract(&y.real, run)?;
    let negative = diff.numerator().is_negative();
    Ok(Exact::Boolean(if let Relation::Less = r {
        negative
    } else {
        negative || diff.is_zero()
    }))
}

fn apply(op: &Op, x: &Gaussian, y: &Gaussian, run: &Run) -> Result<Exact, ArithmeticError> {
    match op {
        Op::Add => Ok(Exact::Number(x.add(y, run)?)),
        Op::Multiply => Ok(Exact::Number(x.multiply(y, run)?)),
        Op::Power(root) => power(x, y, root, run),
        Op::Compare(r, _) => truth(r, x, y, run),
    }
}

fn missing(op: &Op) -> Exact {
    match op {
        Op::Compare(_, false) => Exact::Boolean(false),
        _ => Exact::Undefined,
    }
}

fn binary(op: &Op, a: &Exact, b: &Exact, run: &Run) -> Result<Exact, ArithmeticError> {
    match (a, b) {
        (Exact::Number(x), Exact::Number(y)) => apply(op, x, y, run),
        (Exact::Undefined, _) | (_, Exact::Undefined) => Ok(missing(op)),
        _ => Ok(Exact::Unknown),
    }
}

pub fn eval(e: &Kind, literals: &[Rational], run: &Run) -> Result<Exact, ArithmeticError> {
    match e {
        Kind::Atom(_) => Ok(Exact::Unknown),
        Kind::Undefined => Ok(Exact::Undefined),
        Kind::Boolean(b) => Ok(Exact::Boolean(*b)),
        Kind::Literal(i) => {
            if *i < literals.len() {
                Ok(Exact::Number(Gaussian::real(literals[*i].clone())))
            } else {
                Ok(Exact::Unknown)
            }
        }
        Kind::Binary(op, a, b) => {
            binary(op, &eval(a, literals, run)?, &eval(b, literals, run)?, run)
        }
        Kind::Select(c, a, b) => match eval(c, literals, run)? {
            Exact::Boolean(true) => eval(a, literals, run),
            Exact::Boolean(false) => eval(b, literals, run),
            Exact::Undefined => Ok(Exact::Undefined),
            _ => Ok(Exact::Unknown),
        },
    }
}

fn agrees(x: &Gaussian, y: &Exact) -> bool {
    match y {
        Exact::Number(v) => x == v,
        _ => false,
    }
}

fn equation(
    c: &Kind,
    a: &Kind,
    b: &Kind,
    assume: bool,
    literals: &[Rational],
    run: &Run,
) -> Result<bool, ArithmeticError> {
    match eval(c, literals, run)? {
        Exact::Boolean(true) => match eval(a, literals, run)? {
            Exact::Number(x) => Ok(agrees(&x, &eval(b, literals, run)?)),
            _ => Ok(false),
        },
        Exact::Boolean(false) if assume => Ok(matches!(eval(b, literals, run)?, Exact::Undefined)),
        _ => Ok(false),
    }
}

pub fn eval_property(
    p: &Property,
    literals: &[Rational],
    run: &Run,
) -> Result<bool, ArithmeticError> {
    match p {
        Property::Equation(c, a, b) | Property::Step(c, a, b) => {
            equation(c, a, b, false, literals, run)
        }
        Property::Assume(c, a, b) => equation(c, a, b, true, literals, run),
        Property::Value(x, e) => Ok(agrees(x, &eval(e, literals, run)?)),
    }
}

/// Exact constant term for the coupled sine/cosine Taylor recurrence.
/// In particular a removable singularity at zero needs no enclosure.
pub fn sine_cosine(x: &Gaussian) -> Option<(Gaussian, Gaussian)> {
    if x.is_zero() {
        Some((Gaussian::ZERO, Gaussian::ONE))
    } else {
        None
    }
}
