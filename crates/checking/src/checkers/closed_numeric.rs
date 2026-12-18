//! Closed real evaluation. Unlike the sample-point checkers, this mode
//! does not assign values to symbols or to undefined functions.

use verin_arithmetic::{Ball, Rational};
use verin_kernel::{Ctx, Error, ErrorKind, Expr, IdMap};

use super::evaluate::{Evaluation, Evaluator};

/// Information obtained at one working precision. No evidence level is
/// implied, and a wider or undetermined box must not be treated as a value.
pub enum RealEvaluation {
    Exact(Rational),
    Enclosed(Ball),
    Undecided,
    Unsupported,
}

pub fn evaluate_real(ctx: &Ctx<'_>, value: Expr, bits: u64) -> Result<RealEvaluation, Error> {
    let symbols = IdMap::default();
    let mut evaluator = Evaluator::new(ctx, &symbols, Some(bits), 0).without_function_samples();
    Ok(match evaluator.value(value) {
        Ok(Evaluation::Value(value)) if value.is_real() => RealEvaluation::Exact(value.real),
        Ok(Evaluation::Approximate(value)) if value.is_real() => {
            RealEvaluation::Enclosed(value.real)
        }
        // The box may still include zero imaginary part. Refine rather than
        // declaring a non-real value before proving it.
        Ok(Evaluation::Approximate(value)) if value.imaginary.contains_zero() => {
            RealEvaluation::Undecided
        }
        Ok(Evaluation::Undecided) => RealEvaluation::Undecided,
        Ok(Evaluation::Undefined) => {
            return Err(Error::new(
                ErrorKind::Undefined { condition: None },
                "the expression is undefined",
            ));
        }
        Ok(_) => RealEvaluation::Unsupported,
        Err(error) if error.kind == ErrorKind::PrecisionNotReached => RealEvaluation::Undecided,
        Err(error) => return Err(error),
    })
}
