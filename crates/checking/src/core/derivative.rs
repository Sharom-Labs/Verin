//! First derivatives in the Euler field. Symbol 1 varies; block 0 is
//! the affine constant. A log slot names its value at the current point,
//! not a constant function. Its slope is computed from the argument.
use super::euler::{self, Linear, Side, Term, Wave};
use super::gaussian::Gaussian;
use cedar_arithmetic::ArithmeticError;
use cedar_execution::Run;

pub(crate) enum Function {
    Exp,
    Sin,
    Cos,
}
pub(crate) enum Input {
    Constant(Gaussian),
    Symbol(usize),
    Wave(Function, Linear),
    Log(usize, Box<Input>),
    Add(Box<Input>, Box<Input>),
    Product(Box<Input>, Box<Input>),
    Quotient(Box<Input>, Box<Input>),
    Power(Box<Input>, i64),
}

/// Slit(i) concerns the argument of log slot i. Unlike ordinary poles,
/// this cannot be discharged by comparing polynomial zero sets.
pub(crate) enum Needs {
    None,
    Slit(usize, Box<Needs>),
    Both(Box<Needs>, Box<Needs>),
}
fn needs(e: &Input) -> Needs {
    match e {
        Input::Log(i, u) => Needs::Slit(*i, Box::new(needs(u))),
        Input::Add(a, b) | Input::Product(a, b) | Input::Quotient(a, b) => {
            Needs::Both(Box::new(needs(a)), Box::new(needs(b)))
        }
        Input::Power(u, _) => needs(u),
        _ => Needs::None,
    }
}
fn add(a: Term, b: Term) -> Term {
    Term::Add(Box::new(a), Box::new(b))
}
fn mul(a: Term, b: Term) -> Term {
    Term::Multiply(Box::new(a), Box::new(b))
}
fn pow(a: Term, n: i64) -> Term {
    Term::Power(Box::new(a), n)
}
fn div(a: Term, b: Term) -> Term {
    mul(a, pow(b, -1))
}
fn neg(a: Term) -> Term {
    mul(Term::Constant(Gaussian::from_i64(-1)), a)
}
fn seed(i: usize) -> Term {
    if i == 1 {
        Term::Constant(Gaussian::ONE)
    } else {
        Term::Constant(Gaussian::ZERO)
    }
}
fn copy(x: &Linear) -> Linear {
    match x {
        Linear::Basis(i) => Linear::Basis(*i),
        Linear::Scale(c, a) => Linear::Scale(c.clone(), Box::new(copy(a))),
        Linear::Sum(a, b) => Linear::Sum(Box::new(copy(a)), Box::new(copy(b))),
    }
}
fn rate(x: &Linear) -> Term {
    match x {
        Linear::Basis(i) => seed(*i),
        Linear::Scale(c, a) => mul(Term::Constant(c.clone()), rate(a)),
        Linear::Sum(a, b) => add(rate(a), rate(b)),
    }
}
fn value(e: &Input) -> Term {
    match e {
        Input::Constant(c) => Term::Constant(c.clone()),
        Input::Symbol(i) | Input::Log(i, _) => Term::Symbol(*i),
        Input::Wave(f, x) => Term::Wave(
            match f {
                Function::Exp => Wave::Exp,
                Function::Sin => Wave::Sin,
                Function::Cos => Wave::Cos,
            },
            copy(x),
        ),
        Input::Add(a, b) => add(value(a), value(b)),
        Input::Product(a, b) => mul(value(a), value(b)),
        Input::Quotient(a, b) => div(value(a), value(b)),
        Input::Power(a, n) => pow(value(a), *n),
    }
}
fn slope(e: &Input) -> Term {
    match e {
        Input::Constant(_) => Term::Constant(Gaussian::ZERO),
        Input::Symbol(i) => seed(*i),
        Input::Wave(f, x) => mul(
            match f {
                Function::Exp => Term::Wave(Wave::Exp, copy(x)),
                Function::Sin => Term::Wave(Wave::Cos, copy(x)),
                Function::Cos => neg(Term::Wave(Wave::Sin, copy(x))),
            },
            rate(x),
        ),
        Input::Log(_, a) => div(slope(a), value(a)),
        Input::Add(a, b) => add(slope(a), slope(b)),
        Input::Product(a, b) => add(mul(slope(a), value(b)), mul(value(a), slope(b))),
        Input::Quotient(a, b) => div(
            add(mul(slope(a), value(b)), neg(mul(value(a), slope(b)))),
            pow(value(b), 2),
        ),
        Input::Power(a, n) => {
            if *n == 0 {
                Term::Constant(Gaussian::ZERO)
            } else {
                mul(
                    mul(
                        Term::Constant(Gaussian::from_i64(*n)),
                        pow(value(a), *n - 1),
                    ),
                    slope(a),
                )
            }
        }
    }
}

pub(crate) fn check(
    width: usize,
    d: &Gaussian,
    e: &Input,
    answer: &Side,
    run: &Run,
) -> Result<Option<Needs>, ArithmeticError> {
    if euler::proves(width, d, &Side::Value(slope(e)), answer, run)? {
        Ok(Some(needs(e)))
    } else {
        Ok(None)
    }
}
