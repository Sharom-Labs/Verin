//! The sign of a real constant from guaranteed enclosures: `log(5) - log(3)`
//! or `1 - log(3)/log(5)`, which no fact gives. The functions' own
//! enclosure hooks (the registry property `"enclosure"`, a precision and
//! one complex box per argument as eight integers in, one box out) evaluate
//! calls; sums, products, and powers are ball arithmetic. A sign is reported
//! only when the ball excludes zero, so an answer is never a guess; a
//! constant that is zero (or too close to it) stays undecided.

use verin_arithmetic::{Ball, Dyadic, Integer};
use verin_kernel::{
    BuiltinFunction, Ctx, Error, ErrorKind, Expr, FactBits, FunctionId, NodeView, PropertyValue,
    StandardDomain, Value,
};

/// The working precisions tried, in bits.
const PRECISIONS: [u64; 3] = [64, 256, 1024];
/// The largest integer exponent evaluated by repeated multiplication.
const LARGEST_EXPONENT: i64 = 4096;

/// The sign of `c` when it is a real constant whose enclosure excludes
/// zero; `None` otherwise.
pub(crate) fn enclosed_sign(ctx: &Ctx<'_>, c: Expr) -> Result<Option<i8>, Error> {
    if !is_real(ctx, c)? {
        return Ok(None);
    }
    for precision in PRECISIONS {
        let Some(ball) = Balls { ctx, precision }.of(c)? else {
            return Ok(None);
        };
        if !ball.contains_zero() {
            let zero = Ball::from_dyadic(Dyadic::from_parts(Integer::ZERO, 0).map_err(arithmetic)?);
            return Ok(match ball.compare(&zero) {
                Some(std::cmp::Ordering::Greater) => Some(1),
                Some(std::cmp::Ordering::Less) => Some(-1),
                _ => None,
            });
        }
    }
    Ok(None)
}

/// Whether the enclosure of the real constant `c` contains zero at a
/// precision where a constant that is not zero is expected to differ from
/// it; `None` when `c` can't be evaluated.
pub(crate) fn contains_zero(ctx: &Ctx<'_>, c: Expr) -> Result<Option<bool>, Error> {
    let precision = PRECISIONS[1];
    Ok(Balls { ctx, precision }
        .of(c)?
        .map(|ball| ball.contains_zero()))
}

fn is_real(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(ctx
        .facts(e)?
        .domain
        .standard
        .contains(StandardDomain::REALS))
}

fn arithmetic(error: verin_arithmetic::ArithmeticError) -> Error {
    Error::from(error)
}

struct Balls<'c, 'w> {
    ctx: &'c Ctx<'w>,
    precision: u64,
}

impl Balls<'_, '_> {
    /// An enclosure of the real constant `e`; `None` where it can't be
    /// evaluated (a symbol, a function without a hook, a non-real value).
    fn of(&self, e: Expr) -> Result<Option<Ball>, Error> {
        self.ctx.check()?;
        let precision = self.precision;
        let run = self.ctx.run();
        Ok(match self.ctx.view(e)? {
            NodeView::Integer(n) => Some(Ball::from_integer(n, precision).map_err(arithmetic)?),
            NodeView::Rational(q) => {
                Some(Ball::from_rational(q, precision, run).map_err(arithmetic)?)
            }
            NodeView::Guarded { value, .. } => self.of(value)?,
            NodeView::Function(function) => self.hooked(function, &[], e)?,
            NodeView::Call {
                function,
                arguments,
            } => {
                if function == BuiltinFunction::Add.id() {
                    let mut total: Option<Ball> = None;
                    for &term in arguments {
                        let Some(ball) = self.of(term)? else {
                            return Ok(None);
                        };
                        total = Some(match total {
                            None => ball,
                            Some(sum) => sum.add(&ball, precision).map_err(arithmetic)?,
                        });
                    }
                    total
                } else if function == BuiltinFunction::Multiply.id() {
                    let mut total: Option<Ball> = None;
                    for &factor in arguments {
                        let Some(ball) = self.of(factor)? else {
                            return Ok(None);
                        };
                        total = Some(match total {
                            None => ball,
                            Some(product) => product
                                .multiply(&ball, precision, run)
                                .map_err(arithmetic)?,
                        });
                    }
                    total
                } else if function == BuiltinFunction::Power.id() {
                    self.power(arguments[0], arguments[1])?
                } else {
                    self.hooked(function, arguments, e)?
                }
            }
            _ => None,
        })
    }

    fn power(&self, base: Expr, exponent: Expr) -> Result<Option<Ball>, Error> {
        let precision = self.precision;
        let run = self.ctx.run();
        let Some(b) = self.of(base)? else {
            return Ok(None);
        };
        if let NodeView::Integer(n) = self.ctx.view(exponent)?
            && let Some(n) = n.to_i64()
            && n.abs() <= LARGEST_EXPONENT
        {
            let raised = b.power(n.abs(), precision, run).map_err(arithmetic)?;
            if n >= 0 {
                return Ok(Some(raised));
            }
            if raised.contains_zero() {
                return Ok(None);
            }
            let one = Ball::from_integer(&Integer::ONE, precision).map_err(arithmetic)?;
            return Ok(Some(
                one.divide(&raised, precision, run).map_err(arithmetic)?,
            ));
        }
        // A positive base: exp(exponent · log base), real.
        let zero = Ball::from_integer(&Integer::ZERO, precision).map_err(arithmetic)?;
        if b.contains_zero() || b.compare(&zero) != Some(std::cmp::Ordering::Greater) {
            return Ok(None);
        }
        let Some(w) = self.of(exponent)? else {
            return Ok(None);
        };
        let Some(logarithm) = self.call(BuiltinFunction::Log.id(), &[b])? else {
            return Ok(None);
        };
        let product = w.multiply(&logarithm, precision, run).map_err(arithmetic)?;
        self.call(BuiltinFunction::Exp.id(), &[product])
    }

    /// A call through its hook, on real arguments, when the call is real.
    fn hooked(
        &self,
        function: FunctionId,
        arguments: &[Expr],
        e: Expr,
    ) -> Result<Option<Ball>, Error> {
        if !is_real(self.ctx, e)? {
            return Ok(None);
        }
        let mut balls = Vec::with_capacity(arguments.len());
        for &argument in arguments {
            if !is_real(self.ctx, argument)? {
                return Ok(None);
            }
            let Some(ball) = self.of(argument)? else {
                return Ok(None);
            };
            balls.push(ball);
        }
        if function == BuiltinFunction::Log.id() {
            // Real only for a positive argument (the call's facts say so).
            let facts = self.ctx.facts(arguments[0])?;
            if !facts.bits.contains(FactBits::POSITIVE) {
                let zero =
                    Ball::from_integer(&Integer::ZERO, self.precision).map_err(arithmetic)?;
                if balls[0].compare(&zero) != Some(std::cmp::Ordering::Greater) {
                    return Ok(None);
                }
            }
        }
        self.call(function, &balls)
    }

    /// `function(arguments)` on real balls through its hook: the real part
    /// of the box (the caller knows the value is real).
    fn call(&self, function: FunctionId, arguments: &[Ball]) -> Result<Option<Ball>, Error> {
        let Some(key) = self.ctx.registry().property_key("enclosure") else {
            return Ok(None);
        };
        let Some(PropertyValue::Native(hook)) = self.ctx.property(function, key) else {
            return Ok(None);
        };
        let mut values = Vec::with_capacity(arguments.len() + 1);
        values.push(Value::Integer(Integer::from_i64(self.precision as i64)));
        let zero = Ball::from_integer(&Integer::ZERO, self.precision).map_err(arithmetic)?;
        for ball in arguments {
            let mut parts = Vec::with_capacity(8);
            for part in [ball, &zero] {
                for dyadic in [part.midpoint(), part.radius()] {
                    parts.push(Value::Integer(dyadic.mantissa().clone()));
                    parts.push(Value::Integer(Integer::from_i64(dyadic.exponent())));
                }
            }
            values.push(Value::List(parts));
        }
        let result = match hook(self.ctx, &values) {
            Ok(result) => result,
            Err(error) => {
                return match error.kind {
                    ErrorKind::Undefined { .. }
                    | ErrorKind::PrecisionNotReached
                    | ErrorKind::InvalidArgument { .. } => Ok(None),
                    _ => Err(error),
                };
            }
        };
        let Value::List(parts) = result else {
            return Ok(None);
        };
        let [
            Value::Integer(mantissa),
            Value::Integer(exponent),
            Value::Integer(radius_mantissa),
            Value::Integer(radius_exponent),
            ..,
        ] = parts.as_slice()
        else {
            return Ok(None);
        };
        let (Some(exponent), Some(radius_exponent)) = (exponent.to_i64(), radius_exponent.to_i64())
        else {
            return Ok(None);
        };
        let midpoint = Dyadic::from_parts(mantissa.clone(), exponent).map_err(arithmetic)?;
        let radius =
            Dyadic::from_parts(radius_mantissa.clone(), radius_exponent).map_err(arithmetic)?;
        Ok(Some(Ball::new(midpoint, &radius).map_err(arithmetic)?))
    }
}
