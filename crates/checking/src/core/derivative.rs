//! First derivatives in the Euler field. Symbol 1 varies; block 0 is
//! the affine constant. A log slot names its value at the current point,
//! not a constant function. Its slope is computed from the argument.
use super::euler::{self, Linear, Side, Term, Wave};
use super::gaussian::Gaussian;
use cedar_arithmetic::ArithmeticError;
use cedar_execution::Run;

pub(crate) enum Oscillation {
    Exp,
    Sin,
    Cos,
}
pub(crate) enum Input {
    Constant(Gaussian),
    Symbol(usize),
    Wave(Oscillation, Linear),
    Chain(Oscillation, usize, Box<Input>),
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
        Input::Chain(_, _, u) | Input::Power(u, _) => needs(u),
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
fn wave(f: &Oscillation, x: Linear) -> Term {
    Term::Wave(
        match f {
            Oscillation::Exp => Wave::Exp,
            Oscillation::Sin => Wave::Sin,
            Oscillation::Cos => Wave::Cos,
        },
        x,
    )
}
fn wave_slope(f: &Oscillation, x: Linear) -> Term {
    match f {
        Oscillation::Exp => Term::Wave(Wave::Exp, x),
        Oscillation::Sin => Term::Wave(Wave::Cos, x),
        Oscillation::Cos => neg(Term::Wave(Wave::Sin, x)),
    }
}
fn value(e: &Input) -> Term {
    match e {
        Input::Constant(c) => Term::Constant(c.clone()),
        Input::Symbol(i) | Input::Log(i, _) => Term::Symbol(*i),
        Input::Wave(f, x) => wave(f, copy(x)),
        Input::Chain(f, i, _) => wave(f, Linear::Basis(*i)),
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
        Input::Wave(f, x) => mul(wave_slope(f, copy(x)), rate(x)),
        Input::Chain(f, i, u) => mul(wave_slope(f, Linear::Basis(*i)), slope(u)),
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
    answer: Side,
    run: &Run,
) -> Result<Option<Needs>, ArithmeticError> {
    // Compare on the slope domain: its value is defined at every regular
    // source point, but the answer may extend across a cancelled hole.
    // Strict zeroth power keeps exactly those poles (including 0^0 = 1).
    let restricted = Side::UnlessEqual(
        Box::new(answer),
        pow(slope(e), 0),
        Term::Constant(Gaussian::ZERO),
    );
    if euler::proves(width, d, &Side::Value(slope(e)), &restricted, run)? {
        Ok(Some(needs(e)))
    } else {
        Ok(None)
    }
}

/// A primitive may extend through a hole in the integrand. Compare only
/// where both readings are defined, still checking every branch obligation.
pub(crate) fn primitive(
    width: usize,
    d: &Gaussian,
    e: &Input,
    integrand: &Side,
    run: &Run,
) -> Result<Option<Needs>, ArithmeticError> {
    if euler::agrees(width, d, &slope(e), integrand, run)? {
        Ok(Some(needs(e)))
    } else {
        Ok(None)
    }
}

/// Each partial has its own Euler coordinates with its column variable in
/// slot 1. The adapter supplies cells in row-major order, never a sample.
pub(crate) struct Partial {
    pub width: usize,
    pub scale: Gaussian,
    pub source: Input,
    pub answer: Side,
}

pub(crate) enum Grid {
    End,
    More(Box<Partial>, Box<Grid>),
}

// Unlike a scalar derivative, a guard on a matrix restricts *all* its
// entries. Do not silently drop the cut obligation from a single partial.
fn cut_free(n: &Needs) -> bool {
    match n {
        Needs::None => true,
        Needs::Both(a, b) => cut_free(a) && cut_free(b),
        Needs::Slit(_, _) => false,
    }
}

fn cells(grid: Grid, count: usize, run: &Run) -> Result<bool, ArithmeticError> {
    match grid {
        Grid::End => Ok(count == 0),
        Grid::More(cell, tail) => {
            if count == 0 {
                return Ok(false);
            }
            let Partial {
                width,
                scale,
                source,
                answer,
            } = *cell;
            let Some(n) = check(width, &scale, &source, answer, run)? else {
                return Ok(false);
            };
            if !cut_free(&n) {
                return Ok(false);
            }
            cells(*tail, count - 1, run)
        }
    }
}

pub(crate) fn grid(
    rows: usize,
    columns: usize,
    entries: Grid,
    run: &Run,
) -> Result<bool, ArithmeticError> {
    if rows == 0 || columns == 0 {
        return Ok(false);
    }
    let Some(count) = rows.checked_mul(columns) else {
        return Ok(false);
    };
    cells(entries, count, run)
}
