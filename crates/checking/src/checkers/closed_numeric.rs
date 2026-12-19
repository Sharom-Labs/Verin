//! Closed evaluation; unlike the sample-point checkers this mode never
//! assigns values to symbols or to undefined functions.

use std::cell::RefCell;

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
    ClosedRefinement::new(ctx, value).evaluate(bits)
}

/// Evaluate the same closed expression at successive precisions. A guard
/// already decided by an exact value or a separating enclosure remains
/// decided at every precision. Unresolved guards and approximate values
/// are always retried. The session is scoped to one source and context.
#[doc(hidden)]
pub struct ClosedRefinement<'c, 'w> {
    ctx: &'c Ctx<'w>,
    value: Expr,
    guards: RefCell<IdMap<Expr, bool>>,
}

impl<'c, 'w> ClosedRefinement<'c, 'w> {
    pub fn new(ctx: &'c Ctx<'w>, value: Expr) -> Self {
        Self {
            ctx,
            value,
            guards: RefCell::default(),
        }
    }

    pub fn evaluate(&self, bits: u64) -> Result<ClosedEvaluation, Error> {
        let ctx = self.ctx;
        use ClosedEvaluation::{Complex, Real, Undecided, Unsupported};
        use RealComponent::{Enclosed, Exact};
        let symbols = IdMap::default();
        let mut evaluator = Evaluator::new(ctx, &symbols, Some(bits), 0).without_function_samples();
        if !ctx.recording() {
            evaluator.closed_guards = Some(&self.guards);
        }
        Ok(match evaluator.closed_root(self.value) {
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
}
