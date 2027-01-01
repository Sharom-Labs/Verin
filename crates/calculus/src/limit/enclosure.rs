//! The sign of a real constant from guaranteed enclosures: `log(5) - log(3)`
//! or `1 - log(3)/log(5)`, which no fact gives, and whether a complex one
//! (`exp(ⅈ) - 1`) is nonzero. The functions' own
//! enclosure hooks (the registry property `"enclosure"`, a precision and
//! one complex box per argument as eight integers in, one box out) evaluate
//! calls; sums, products, and powers are ball arithmetic. A sign is reported
//! only when the ball excludes zero, so an answer is never a guess; a
//! constant that is zero (or too close to it) stays undecided.

use std::cell::RefCell;

use verin_arithmetic::{Ball, Dyadic, Integer};
use verin_kernel::{
    BuiltinFunction, Ctx, Error, ErrorKind, Expr, FactBits, FunctionId, IdMap, NodeView,
    PropertyValue, StandardDomain, Value,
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
        let Some(ball) = Balls::new(ctx, precision).of(c)? else {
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

/// Whether the constant `c`, real or complex, is nonzero because the
/// enclosure of its real or its imaginary part excludes zero.
pub(crate) fn excludes_zero(ctx: &Ctx<'_>, c: Expr) -> Result<bool, Error> {
    for precision in PRECISIONS {
        match Balls::new(ctx, precision).complex(c)? {
            Some(parts) if parts.iter().any(|part| !part.contains_zero()) => return Ok(true),
            Some(_) => {}
            None => return Ok(false),
        }
    }
    Ok(false)
}

/// Whether the constant `c` is not real because the enclosure of its
/// imaginary part excludes zero.
pub(crate) fn off_real_line(ctx: &Ctx<'_>, c: Expr) -> Result<bool, Error> {
    for precision in PRECISIONS {
        match Balls::new(ctx, precision).complex(c)? {
            Some([_, imaginary]) if !imaginary.contains_zero() => return Ok(true),
            Some(_) => {}
            None => return Ok(false),
        }
    }
    Ok(false)
}

/// Whether the enclosure of the constant `c` contains zero at a precision
/// where a constant that is not zero is expected to differ from it; `None`
/// when `c` can't be evaluated.
pub(crate) fn contains_zero(ctx: &Ctx<'_>, c: Expr) -> Result<Option<bool>, Error> {
    let precision = PRECISIONS[1];
    Ok(Balls::new(ctx, precision)
        .complex(c)?
        .map(|parts| parts.iter().all(Ball::contains_zero)))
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
    /// The enclosures of calls, by [`Balls::of`] and [`Balls::complex`]: a
    /// constant can repeat a part so often that walking it as a tree doesn't
    /// end.
    real: RefCell<IdMap<Expr, Option<Ball>>>,
    both: RefCell<IdMap<Expr, Option<[Ball; 2]>>>,
}

impl<'c, 'w> Balls<'c, 'w> {
    fn new(ctx: &'c Ctx<'w>, precision: u64) -> Self {
        Balls {
            ctx,
            precision,
            real: RefCell::default(),
            both: RefCell::default(),
        }
    }

    fn zero(&self) -> Result<Ball, Error> {
        Ball::from_integer(&Integer::ZERO, self.precision).map_err(arithmetic)
    }

    /// Enclosures of the real and the imaginary part of the constant `e`;
    /// `None` where it can't be evaluated.
    fn complex(&self, e: Expr) -> Result<Option<[Ball; 2]>, Error> {
        if let Some(found) = self.both.borrow().get(&e) {
            return Ok(found.clone());
        }
        let found = self.complex_new(e)?;
        self.both.borrow_mut().insert(e, found.clone());
        Ok(found)
    }

    fn complex_new(&self, e: Expr) -> Result<Option<[Ball; 2]>, Error> {
        if is_real(self.ctx, e)?
            && let Some(ball) = self.of(e)?
        {
            return Ok(Some([ball, self.zero()?]));
        }
        self.ctx.check()?;
        let precision = self.precision;
        let (function, arguments) = match self.ctx.view(e)? {
            NodeView::Guarded { value, .. } => return self.complex(value),
            NodeView::Function(function) => (function, &[][..]),
            NodeView::Call {
                function,
                arguments,
            } => (function, arguments),
            _ => return Ok(None),
        };
        if function == BuiltinFunction::Power.id()
            && let NodeView::Integer(n) = self.ctx.view(arguments[1])?
        {
            let (Some(n), Some(base)) = (n.to_i64(), self.complex(arguments[0])?) else {
                return Ok(None);
            };
            return self.complex_power(base, n);
        }
        let mut parts = Vec::with_capacity(arguments.len());
        for &argument in arguments {
            let Some(part) = self.complex(argument)? else {
                return Ok(None);
            };
            parts.push(part);
        }
        if function == BuiltinFunction::Add.id() {
            let mut total = [self.zero()?, self.zero()?];
            for part in &parts {
                for (sum, term) in total.iter_mut().zip(part) {
                    *sum = sum.add(term, precision).map_err(arithmetic)?;
                }
            }
            return Ok(Some(total));
        }
        if function == BuiltinFunction::Multiply.id() {
            let one = Ball::from_integer(&Integer::ONE, precision).map_err(arithmetic)?;
            let mut total = [one, self.zero()?];
            for part in &parts {
                total = self.complex_product(&total, part)?;
            }
            return Ok(Some(total));
        }
        if function == BuiltinFunction::Power.id() {
            // exp(w·log b), off the branch point.
            let [base, exponent] = parts.as_slice() else {
                return Ok(None);
            };
            if base.iter().all(Ball::contains_zero) {
                return Ok(None);
            }
            let Some(logarithm) =
                self.boxed(BuiltinFunction::Log.id(), std::slice::from_ref(base))?
            else {
                return Ok(None);
            };
            let product = self.complex_product(exponent, &logarithm)?;
            return self.boxed(BuiltinFunction::Exp.id(), &[product]);
        }
        self.boxed(function, &parts)
    }

    fn complex_product(&self, a: &[Ball; 2], b: &[Ball; 2]) -> Result<[Ball; 2], Error> {
        let precision = self.precision;
        let product =
            |x: &Ball, y: &Ball| x.multiply(y, precision, self.ctx.run()).map_err(arithmetic);
        Ok([
            product(&a[0], &b[0])?
                .add(&product(&a[1], &b[1])?.negate(), precision)
                .map_err(arithmetic)?,
            product(&a[0], &b[1])?
                .add(&product(&a[1], &b[0])?, precision)
                .map_err(arithmetic)?,
        ])
    }

    /// `base^n` by repeated squaring; `None` for a reciprocal of a box that
    /// contains zero.
    fn complex_power(&self, base: [Ball; 2], n: i64) -> Result<Option<[Ball; 2]>, Error> {
        if n.unsigned_abs() > LARGEST_EXPONENT as u64 {
            return Ok(None);
        }
        let precision = self.precision;
        let one = Ball::from_integer(&Integer::ONE, precision).map_err(arithmetic)?;
        let mut result = [one, self.zero()?];
        let mut square = base;
        let mut rest = n.unsigned_abs();
        while rest > 0 {
            if rest % 2 == 1 {
                result = self.complex_product(&result, &square)?;
            }
            rest /= 2;
            if rest > 0 {
                square = self.complex_product(&square, &square)?;
            }
        }
        if n >= 0 {
            return Ok(Some(result));
        }
        // conj(z)/|z|²
        let run = self.ctx.run();
        let squared = |part: &Ball| part.power(2, precision, run).map_err(arithmetic);
        let norm = squared(&result[0])?
            .add(&squared(&result[1])?, precision)
            .map_err(arithmetic)?;
        if norm.contains_zero() {
            return Ok(None);
        }
        let divided = |part: &Ball| part.divide(&norm, precision, run).map_err(arithmetic);
        Ok(Some([divided(&result[0])?, divided(&result[1].negate())?]))
    }

    /// An enclosure of the real constant `e`; `None` where it can't be
    /// evaluated (a symbol, a function without a hook, a non-real value).
    fn of(&self, e: Expr) -> Result<Option<Ball>, Error> {
        if !matches!(self.ctx.view(e)?, NodeView::Call { .. }) {
            return self.of_new(e);
        }
        if let Some(found) = self.real.borrow().get(&e) {
            return Ok(found.clone());
        }
        let found = self.of_new(e)?;
        self.real.borrow_mut().insert(e, found.clone());
        Ok(found)
    }

    fn of_new(&self, e: Expr) -> Result<Option<Ball>, Error> {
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
        let mut boxes = Vec::with_capacity(arguments.len());
        for ball in arguments {
            boxes.push([ball.clone(), self.zero()?]);
        }
        Ok(self.boxed(function, &boxes)?.map(|[real, _]| real))
    }

    /// `function(arguments)` on complex boxes through its hook.
    fn boxed(
        &self,
        function: FunctionId,
        arguments: &[[Ball; 2]],
    ) -> Result<Option<[Ball; 2]>, Error> {
        let Some(key) = self.ctx.registry().property_key("enclosure") else {
            return Ok(None);
        };
        let Some(PropertyValue::Native(hook)) = self.ctx.property(function, key) else {
            return Ok(None);
        };
        let mut values = Vec::with_capacity(arguments.len() + 1);
        values.push(Value::Integer(Integer::from_i64(self.precision as i64)));
        for argument in arguments {
            let mut parts = Vec::with_capacity(8);
            for part in argument {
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
        let [real @ .., _, _, _, _] = parts.as_slice() else {
            return Ok(None);
        };
        let imaginary = &parts[real.len()..];
        let (Some(real), Some(imaginary)) = (ball(real)?, ball(imaginary)?) else {
            return Ok(None);
        };
        Ok(Some([real, imaginary]))
    }
}

/// A ball from the mantissas and exponents of its midpoint and radius.
fn ball(parts: &[Value]) -> Result<Option<Ball>, Error> {
    let [
        Value::Integer(mantissa),
        Value::Integer(exponent),
        Value::Integer(radius_mantissa),
        Value::Integer(radius_exponent),
    ] = parts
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
