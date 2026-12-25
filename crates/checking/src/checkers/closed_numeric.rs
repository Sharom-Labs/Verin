//! Closed evaluation; unlike the sample-point checkers this mode never
//! assigns values to symbols or to undefined functions.

use std::cell::RefCell;

use verin_arithmetic::{Ball, Dyadic, Integer, Rational};
use verin_kernel::{BuiltinFunction as B, Ctx, Error, ErrorKind, Expr, IdMap, NodeView};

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
    Complex([RealComponent; 2]),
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
            Ok(Evaluation::Value(value)) => Complex([Exact(value.real), Exact(value.imaginary)]),
            Ok(Evaluation::Approximate(mut value)) => {
                if value.real.contains_zero() || value.imaginary.contains_zero() {
                    let zero = || Ball::from_dyadic(Dyadic::ZERO);
                    match sum_axis(ctx, self.value, &mut evaluator)? {
                        Some(Axis::Real) => value.imaginary = zero(),
                        Some(Axis::Imaginary) => value.real = zero(),
                        None => {}
                    }
                }
                if value.is_real() {
                    Real(Enclosed(value.real))
                } else if value.imaginary.contains_zero() {
                    Undecided
                } else {
                    Complex([Enclosed(value.real), Enclosed(value.imaginary)])
                }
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

/// Radius arithmetic does not keep dependencies between evaluated terms.
/// Recognise exact reflection identities of the operands before trying to
/// make a ball centred on a zero component relatively narrower.
enum Axis {
    Real,
    Imaginary,
}

fn sum_axis(
    ctx: &Ctx<'_>,
    sum: Expr,
    evaluator: &mut Evaluator<'_, '_>,
) -> Result<Option<Axis>, Error> {
    let NodeView::Call {
        function,
        arguments: &[a, b],
    } = ctx.view(sum)?
    else {
        return Ok(None);
    };
    if function != B::Add.id() {
        return Ok(None);
    }
    let (
        NodeView::Call {
            function: fa,
            arguments: aa,
        },
        NodeView::Call {
            function: fb,
            arguments: bb,
        },
    ) = (ctx.view(a)?, ctx.view(b)?)
    else {
        return Ok(None);
    };
    if fa != fb {
        return Ok(None);
    }
    if Some(fa) == ctx.registry().function("log")
        && let (&[x], &[y]) = (aa, bb)
        && let (Evaluation::Value(x), Evaluation::Value(y)) =
            (evaluator.value(x)?, evaluator.value(y)?)
        && !x.imaginary.is_zero()
        && x.imaginary == y.imaginary.negate()
        && x.real == y.real
    {
        // Log respects conjugation strictly off its real branch cut.
        return Ok(Some(Axis::Real));
    }
    if fa == B::Power.id()
        && let (&[base, a], &[same_base, b]) = (aa, bb)
        && base == same_base
        && matches!(ctx.view(base)?, NodeView::Integer(n) if *n == Integer::from_i64(-1))
        && let (NodeView::Rational(a), NodeView::Rational(b)) = (ctx.view(a)?, ctx.view(b)?)
    {
        // exp(iπa) and exp(iπb) are conjugates if a+b is even, and
        // negative conjugates if it is odd.
        let sum = a.add(b, ctx.run())?;
        if sum.is_integer() {
            let odd = sum
                .numerator()
                .magnitude_limbs()
                .first()
                .is_some_and(|word| word & 1 != 0);
            return Ok(Some(if odd { Axis::Imaginary } else { Axis::Real }));
        }
    }
    Ok(None)
}
