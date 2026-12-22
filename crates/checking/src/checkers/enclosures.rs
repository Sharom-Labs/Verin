//! Guaranteed enclosures of functions, reached through the registry: a
//! function whose owner registered the per-function property `"enclosure"`
//! (a native hook taking a precision and one complex box per argument as
//! eight integers, returning one box) can be evaluated on boxes. No compile
//! dependency on the crates that own the functions.

use std::cmp::Ordering;

use verin_arithmetic::{Ball, Dyadic, Integer, Rational};
use verin_kernel::{
    BuiltinFunction, Ctx, Error, ErrorKind, FunctionId, Implementation, PropertyKey, PropertyValue,
    Value,
};

use super::boxes::ComplexBox;
use super::compare::sign;
use super::evaluate::Evaluation;
use super::gaussian::Gaussian;

/// The registry property holding a function's enclosure hook.
pub(crate) const ENCLOSURE: &str = "enclosure";

/// A unary hook for a precision and one (real) or two (complex) exact
/// dyadics, each given by a mantissa and exponent. The result is the usual
/// box, or for a real point an odd word `m` bounding the result between
/// `(m - 1) * 2^-61` and `(m + 1) * 2^-61`.
const POINT_ENCLOSURE: &str = "point_enclosure";

/// An enclosure that receives scalar boxes and lists of scalar boxes.
const GROUPED_ENCLOSURE: &str = "grouped_enclosure";

/// An enclosure taking precision, a one-based coordinate, and scalar boxes.
const FIRST_PARTIAL_ENCLOSURE: &str = "first_partial_enclosure";

/// The registry property of functions whose calls are constants whatever
/// their arguments' form (`root(#1 ↦ p(#1), k)`): a hook taking a
/// precision and the call itself, returning one box. A short integer instead
/// certifies the real value within one unit of that midpoint on the 2^-61
/// grid.
pub(crate) const CONSTANT_ENCLOSURE: &str = "constant_enclosure";

/// The enclosure hooks of one registry.
pub(crate) struct Enclosures<'c, 'w> {
    ctx: &'c Ctx<'w>,
    key: Option<PropertyKey>,
    constant_key: Option<PropertyKey>,
    grouped_key: Option<PropertyKey>,
}

fn encode_ball(ball: &Ball, out: &mut Vec<Value>) {
    for dyadic in [ball.midpoint(), ball.radius()] {
        out.push(Value::Integer(dyadic.mantissa().clone()));
        out.push(Value::Integer(Integer::from_i64(dyadic.exponent())));
    }
}

pub(super) fn encode(value: &ComplexBox) -> Value {
    let mut parts = Vec::with_capacity(8);
    encode_ball(&value.real, &mut parts);
    encode_ball(&value.imaginary, &mut parts);
    Value::List(parts)
}

fn decode_ball(parts: [Value; 4]) -> Option<Ball> {
    let [
        Value::Integer(mantissa),
        Value::Integer(exponent),
        Value::Integer(radius_mantissa),
        Value::Integer(radius_exponent),
    ] = parts
    else {
        return None;
    };
    let midpoint = Dyadic::from_parts(mantissa, exponent.to_i64()?).ok()?;
    let radius = Dyadic::from_parts(radius_mantissa, radius_exponent.to_i64()?).ok()?;
    Ball::new(midpoint, &radius).ok()
}

fn decode(value: Value) -> Option<ComplexBox> {
    let Value::List(parts) = value else {
        return None;
    };
    // The result is owned. Transfer its mantissas into the dyadics
    // instead of allocating a second copy of every wide integer.
    let [a, b, c, d, e, f, g, h]: [Value; 8] = parts.try_into().ok()?;
    Some(ComplexBox {
        real: decode_ball([a, b, c, d])?,
        imaginary: decode_ball([e, f, g, h])?,
    })
}

pub(super) fn decode_result(value: Value) -> Result<ComplexBox, Error> {
    decode(value).ok_or_else(invalid_box)
}

#[cold]
fn invalid_box() -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: ENCLOSURE.into(),
        },
        "an enclosure hook returned an invalid box",
    )
}

/// The evaluation a box computation gives: `Undefined` where the value is
/// undefined at every point, `Undecided` where the boxes are too wide
/// (more precision may decide), `Unknown` where the hook refuses the input.
pub(crate) fn classify(result: Result<ComplexBox, Error>) -> Result<Evaluation, Error> {
    match result {
        Ok(value) => Ok(Evaluation::Approximate(value)),
        Err(error) => match error.kind {
            ErrorKind::Undefined { .. } => Ok(Evaluation::Undefined),
            ErrorKind::PrecisionNotReached => Ok(Evaluation::Undecided),
            ErrorKind::InvalidArgument { .. } => Ok(Evaluation::Unknown),
            _ => Err(error),
        },
    }
}

impl<'c, 'w> Enclosures<'c, 'w> {
    pub(crate) fn new(ctx: &'c Ctx<'w>) -> Self {
        Enclosures {
            ctx,
            key: ctx.registry().property_key(ENCLOSURE),
            constant_key: ctx.registry().property_key(CONSTANT_ENCLOSURE),
            grouped_key: ctx.registry().property_key(GROUPED_ENCLOSURE),
        }
    }

    pub(super) fn grouped_hook(&self, function: FunctionId) -> Option<Implementation> {
        match self.ctx.property(function, self.grouped_key?) {
            Some(PropertyValue::Native(hook)) => Some(*hook),
            _ => None,
        }
    }

    pub(crate) fn constant_hook(&self, function: FunctionId) -> Option<Implementation> {
        match self.ctx.property(function, self.constant_key?) {
            Some(PropertyValue::Native(hook)) => Some(*hook),
            _ => None,
        }
    }

    pub(super) fn partial_hook(&self, function: FunctionId) -> Option<Implementation> {
        let key = self.ctx.registry().property_key(FIRST_PARTIAL_ENCLOSURE)?;
        match self.ctx.property(function, key) {
            Some(PropertyValue::Native(hook)) => Some(*hook),
            _ => None,
        }
    }

    /// The box of a constant call through its hook.
    pub(crate) fn call_constant(
        &self,
        hook: Implementation,
        call: verin_kernel::Expr,
        precision: u64,
    ) -> Result<ComplexBox, Error> {
        let values = [
            Value::Integer(Integer::from_i64(precision as i64)),
            Value::Expr(call),
        ];
        let result = hook(self.ctx, &values)?;
        if let Value::Integer(prefix) = &result
            && let Some(word) = prefix.to_i64()
        {
            const EXPONENT: i64 = -61;
            // Normalize in the word before handing the parts to Dyadic.
            // Its generic integer shift can allocate even for one limb.
            let zeros = word.trailing_zeros().min(63);
            let midpoint = Dyadic::from_parts(
                Integer::from_i64(word >> zeros),
                EXPONENT + i64::from(zeros),
            )?;
            return Ok(ComplexBox::real(Ball::new(
                midpoint,
                &Dyadic::power_of_two(EXPONENT),
            )?));
        }
        decode(result).ok_or_else(|| {
            Error::new(
                ErrorKind::InvalidArgument {
                    parameter: CONSTANT_ENCLOSURE.into(),
                },
                "a constant enclosure hook returned something other than a box or short prefix",
            )
        })
    }

    pub(crate) fn hook(&self, function: FunctionId) -> Option<Implementation> {
        match self.ctx.property(function, self.key?) {
            Some(PropertyValue::Native(hook)) => Some(*hook),
            _ => None,
        }
    }

    /// Pass an exact short point without first building an intermediately
    /// boxed value and encoding it as a heap-allocated argument.
    pub(crate) fn point(
        &self,
        function: FunctionId,
        value: &Gaussian,
        precision: u64,
    ) -> Option<Result<ComplexBox, Error>> {
        if precision > 64 {
            return None;
        }
        let component = |q: &Rational| {
            let denominator = q.denominator().to_i64()? as u64;
            if !denominator.is_power_of_two() || q.numerator().bit_length() > precision {
                return None;
            }
            let exponent = -i64::from(denominator.trailing_zeros());
            let numerator = q.numerator();
            let (mantissa, exponent) = if let Some(word) = numerator.to_i64() {
                // Strip trailing zeros in the word, not with a shifting
                // allocation in the receiver's dyadic constructor.
                let zeros = word.trailing_zeros().min(63);
                (
                    Integer::from_i64(word >> zeros),
                    exponent + i64::from(zeros),
                )
            } else {
                (numerator.clone(), exponent)
            };
            Some([
                Value::Integer(mantissa),
                Value::Integer(Integer::from_i64(exponent)),
            ])
        };
        let [a, b] = component(&value.real)?;
        let key = self.ctx.registry().property_key(POINT_ENCLOSURE)?;
        let PropertyValue::Native(hook) = self.ctx.property(function, key)? else {
            return None;
        };
        let bits = Value::Integer(Integer::from_u64(precision));
        if value.is_real() {
            return Some(hook(self.ctx, &[bits, a, b]).and_then(|result| {
                if let Value::Integer(m) = result {
                    if !m.to_i64().is_some_and(|m| m & 1 != 0) {
                        return Err(invalid_box());
                    }
                    let midpoint = Dyadic::from_parts(m, -61)?;
                    Ok(ComplexBox::real(Ball::new(
                        midpoint,
                        &Dyadic::power_of_two(-61),
                    )?))
                } else {
                    decode_result(result)
                }
            }));
        }
        let [c, d] = component(&value.imaginary)?;
        Some(hook(self.ctx, &[bits, a, b, c, d]).and_then(decode_result))
    }

    /// Try the runtime small-degree root on a positive exact rational.
    pub(crate) fn rational_power(
        &self,
        base: &Rational,
        exponent: &Rational,
        precision: u64,
    ) -> Option<Result<ComplexBox, Error>> {
        let key = self
            .ctx
            .registry()
            .property_key("rational_power_enclosure")?;
        let PropertyValue::Native(hook) = self.ctx.property(BuiltinFunction::Power.id(), key)?
        else {
            return None;
        };
        let bits = Value::Integer(Integer::from_u64(precision));
        let [n, d, p, q] = [
            base.numerator(),
            base.denominator(),
            exponent.numerator(),
            exponent.denominator(),
        ]
        .map(|x| Value::Integer(x.clone()));
        Some(hook(self.ctx, &[bits, n, d, p, q]).and_then(decode_result))
    }

    /// `function(arguments)` on boxes through its hook.
    pub(crate) fn call(
        &self,
        hook: Implementation,
        arguments: &[ComplexBox],
        precision: u64,
    ) -> Result<ComplexBox, Error> {
        let bits = Value::Integer(Integer::from_u64(precision));
        let result = match arguments {
            [] => hook(self.ctx, &[bits]),
            [x] => hook(self.ctx, &[bits, encode(x)]),
            [x, y] => hook(self.ctx, &[bits, encode(x), encode(y)]),
            _ => {
                let mut values = Vec::with_capacity(arguments.len() + 1);
                values.push(bits);
                values.extend(arguments.iter().map(encode));
                hook(self.ctx, &values)
            }
        }?;
        decode_result(result)
    }

    /// The principal power `base^exponent` on boxes, by Verin's power
    /// semantics: `x^0 = 1`, integer powers by multiplication, and
    /// otherwise `exp(exponent · log base)` (Mathlib's `cpow`, argument in
    /// `(-π, π]`) for a base that excludes zero. `exponent_integer` is the
    /// exponent when it is an exact integer.
    pub(crate) fn power(
        &self,
        base: &ComplexBox,
        exponent: &ComplexBox,
        exponent_integer: Option<i64>,
        precision: u64,
    ) -> Result<Evaluation, Error> {
        let run = self.ctx.run();
        if let Some(integer) = exponent_integer {
            return match base.integer_power(integer, precision, run) {
                Ok(Some(value)) => Ok(Evaluation::Approximate(value)),
                Ok(None) => Ok(Evaluation::Unknown),
                Err(error) => classify(Err(error)),
            };
        }
        if base.is_zero() {
            // Zero for a positive real part, `0^0 = 1`, and undefined
            // otherwise (as the exact checker decides it).
            return Ok(match sign(&exponent.real) {
                Some(Ordering::Greater) => Evaluation::Approximate(base.clone()),
                Some(Ordering::Less) => Evaluation::Undefined,
                Some(Ordering::Equal) => match sign(&exponent.imaginary) {
                    Some(Ordering::Equal) => Evaluation::Approximate(ComplexBox::one()),
                    Some(_) => Evaluation::Undefined,
                    None => Evaluation::Undecided,
                },
                None => Evaluation::Undecided,
            });
        }
        if base.contains_zero() {
            return Ok(Evaluation::Undecided);
        }
        let (Some(exp), Some(log)) = (
            self.hook(BuiltinFunction::Exp.id()),
            self.hook(BuiltinFunction::Log.id()),
        ) else {
            return Ok(Evaluation::Unknown);
        };
        let result = self
            .call(log, std::slice::from_ref(base), precision)
            .and_then(|logarithm| exponent.multiply(&logarithm, precision, run))
            .and_then(|product| self.call(exp, &[product], precision));
        classify(result)
    }
}
