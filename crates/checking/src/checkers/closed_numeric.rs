//! Closed evaluation; unlike the sample-point checkers this mode never
//! assigns values to symbols or to undefined functions.

use verin_arithmetic::{Ball, Rational};
use verin_kernel::{Ctx, Error, ErrorKind, Expr, IdMap};

use super::evaluate::{Evaluation, Evaluator};

/// One guaranteed component at the requested working precision.
pub enum RealComponent {
    Exact(Rational),
    Enclosed(Ball),
}

/// A box proves non-reality only when its imaginary component excludes zero.
/// If the box cannot distinguish a real from a non-real value, refine it.
pub enum ClosedEvaluation {
    Real(RealComponent),
    Complex(Box<[RealComponent; 2]>),
    Undecided,
    Unsupported,
}

pub fn evaluate_closed(ctx: &Ctx<'_>, value: Expr, bits: u64) -> Result<ClosedEvaluation, Error> {
    use ClosedEvaluation::{Complex, Real, Undecided, Unsupported};
    use RealComponent::{Enclosed, Exact};
    let symbols = IdMap::default();
    let mut evaluator = Evaluator::new(ctx, &symbols, Some(bits), 0).without_function_samples();
    Ok(match evaluator.value(value) {
        Ok(Evaluation::Value(value)) if value.is_real() => Real(Exact(value.real)),
        Ok(Evaluation::Value(value)) => {
            Complex(Box::new([Exact(value.real), Exact(value.imaginary)]))
        }
        Ok(Evaluation::Approximate(value)) if value.is_real() => Real(Enclosed(value.real)),
        Ok(Evaluation::Approximate(value)) if value.imaginary.contains_zero() => Undecided,
        Ok(Evaluation::Approximate(value)) => {
            Complex(Box::new([Enclosed(value.real), Enclosed(value.imaginary)]))
        }
        Ok(Evaluation::Undecided) => Undecided,
        Ok(Evaluation::Undefined) => {
            return Err(Error::new(
                ErrorKind::Undefined { condition: None },
                "the expression is undefined",
            ));
        }
        Ok(Evaluation::Unknown) => Unsupported,
        Err(error) if error.kind == ErrorKind::PrecisionNotReached => Undecided,
        Err(error) => return Err(error),
    })
}
