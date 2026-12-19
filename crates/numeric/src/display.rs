//! One-line presentation of stored numbers; never a reconstruction form.

use verin_arithmetic::{Dyadic, Integer, Rational, Rounding};
use verin_checking::checkers::{ClosedEvaluation, RealComponent};
use verin_kernel::{Ctx, Error, ErrorKind, Expr, NodeView, Value};

use crate::{evaluate, precision, value};

#[derive(PartialEq, Eq)]
enum Decimal {
    Binary64(u64),
    Outside(String),
}

impl Decimal {
    fn of(ctx: &Ctx<'_>, value: &Rational) -> Result<Self, Error> {
        if value.is_zero() {
            return Ok(Self::Binary64(0));
        }
        let sign = u64::from(value.signum() < 0) << 63;
        let magnitude = value.abs();
        let power = |exp| Dyadic::from_parts(Integer::ONE, exp).map(|d| d.to_rational());
        let least = power(-1074)?;
        let largest = Dyadic::from_parts(Integer::from_u64((1 << 53) - 1), 971)?.to_rational();
        if magnitude < least || magnitude > largest {
            let (mantissa, exponent) = precision::decimal_parts(ctx, value, 17)?;
            return Ok(Self::Outside(scientific(&mantissa, exponent)));
        }
        if magnitude < power(-1022)? {
            // Round directly on the subnormal grid, not first to 53 bits.
            // A carry to bit 52 is exactly the smallest normal's encoding.
            let scaled = magnitude.divide(&least, ctx.run())?;
            let significand = precision::nearest_integer(ctx, &scaled)?
                .to_i64()
                .expect("53 bits");
            return Ok(Self::Binary64(sign | significand as u64));
        }
        let (dyadic, _) = Dyadic::from_rational(&magnitude, 53, Rounding::Nearest, ctx.run())?;
        let width = dyadic.mantissa().bit_length();
        let exponent = (dyadic.exponent() + width as i64 - 1 + 1023) as u64;
        let significand = (dyadic.mantissa().to_i64().expect("53 bits") as u64) << (53 - width);
        Ok(Self::Binary64(
            sign | exponent << 52 | significand & ((1 << 52) - 1),
        ))
    }

    fn outside(&self) -> bool {
        matches!(self, Self::Outside(..))
    }

    fn text(&self, abbreviated: bool) -> String {
        match self {
            Self::Binary64(raw) => {
                let number = f64::from_bits(*raw);
                let mut text = if number != 0.0 && (number.abs() < 1e-4 || number.abs() >= 1e16) {
                    format!("{number:e}")
                } else {
                    format!("{number:?}")
                };
                if abbreviated {
                    text.push('…');
                }
                text
            }
            Self::Outside(text) => text.clone(),
        }
    }
}

fn scientific(mantissa: &Integer, exponent: i64) -> String {
    let digits = mantissa.abs().to_decimal();
    let exponent = exponent + digits.len() as i64 - 1;
    let sign = if mantissa.is_negative() { "-" } else { "" };
    let tail = digits[1..].trim_end_matches('0');
    if tail.is_empty() {
        format!("{sign}{}e{exponent}…", &digits[..1])
    } else {
        format!("{sign}{}.{tail}e{exponent}…", &digits[..1])
    }
}

enum Components {
    Real(Decimal),
    Complex(Decimal, Decimal),
}

impl Components {
    fn presentation(&self, abbreviated: bool) -> (String, bool) {
        match self {
            Self::Real(real) => (real.text(abbreviated), real.outside()),
            Self::Complex(real, imaginary) => {
                let imaginary_text = imaginary.text(abbreviated);
                let (sign, coefficient) = imaginary_text
                    .strip_prefix('-')
                    .map_or(('+', imaginary_text.as_str()), |positive| ('-', positive));
                (
                    format!("({} {sign} {coefficient}·ⅈ)", real.text(abbreviated)),
                    real.outside() || imaginary.outside(),
                )
            }
        }
    }
}

fn agreed(ctx: &Ctx<'_>, lo: &Rational, hi: &Rational) -> Result<Option<Decimal>, Error> {
    let lower = Decimal::of(ctx, lo)?;
    Ok((lo == hi || lower == Decimal::of(ctx, hi)?).then_some(lower))
}

fn bounds(ctx: &Ctx<'_>, interval: Expr) -> Result<Option<Decimal>, Error> {
    if let NodeView::Call {
        arguments: [lo, hi, _, _],
        ..
    } = ctx.view(interval)?
    {
        let rational = |e| match ctx.view(e)? {
            NodeView::Rational(q) => Ok(q.clone()),
            NodeView::Integer(n) => Ok(Rational::from_integer(n.clone())),
            _ => Err(invalid()),
        };
        return agreed(ctx, &rational(*lo)?, &rational(*hi)?);
    }
    Err(invalid())
}

fn enclosed(ctx: &Ctx<'_>, interval: Expr) -> Result<Option<Components>, Error> {
    if let NodeView::Call {
        function,
        arguments: [real, imaginary],
    } = ctx.view(interval)?
        && ctx.registry().function(crate::rectangle::COMPLEX_INTERVAL) == Some(function)
    {
        return Ok(bounds(ctx, *real)?
            .zip(bounds(ctx, *imaginary)?)
            .map(|(r, i)| Components::Complex(r, i)));
    }
    Ok(bounds(ctx, interval)?.map(Components::Real))
}

fn refine(ctx: &Ctx<'_>, source: Expr) -> Result<Option<Components>, Error> {
    let part = |value| match value {
        RealComponent::Exact(value) => Decimal::of(ctx, &value).map(Some),
        RealComponent::Enclosed(ball) => {
            let (lo, hi) = ball.enclosure();
            agreed(ctx, &lo, &hi)
        }
    };
    match evaluate::refine(ctx, source, 53, |result| match result {
        ClosedEvaluation::Real(real) => Ok(part(real)?.map(Components::Real)),
        ClosedEvaluation::Complex(pair) => {
            let [real, imaginary] = pair;
            Ok(part(real)?
                .zip(part(imaginary)?)
                .map(|(r, i)| Components::Complex(r, i)))
        }
        _ => Ok(None),
    }) {
        Ok(digits) => Ok(Some(digits)),
        Err(error) if matches!(error.kind, ErrorKind::PrecisionNotReached) => Ok(None),
        Err(error) => Err(error),
    }
}

pub(crate) fn hook(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let [Value::Expr(expression)] = args else {
        return Err(invalid());
    };
    let NodeView::Call { arguments, .. } = ctx.view(*expression)? else {
        return Err(invalid());
    };
    let (digits, precision, interval) = if let Some(float) = value::read_float(ctx, *expression)? {
        (
            Some(Components::Real(Decimal::of(ctx, &float.to_rational())?)),
            arguments[2],
            None,
        )
    } else if let Some((source, witness)) = value::read_approximation(ctx, *expression)? {
        let interval = value::materialize_enclosure(ctx, witness)?;
        let digits = match enclosed(ctx, interval)? {
            Some(digits) => Some(digits),
            None => refine(ctx, source)?,
        };
        (digits, arguments[1], Some(interval))
    } else {
        return Err(invalid());
    };
    let NodeView::Integer(precision) = ctx.view(precision)? else {
        return Err(invalid());
    };
    let abbreviated = interval.is_some() || precision.to_i64().expect("valid precision") > 53;
    let (text, outside) = match digits {
        Some(digits) => {
            let (text, outside) = digits.presentation(abbreviated);
            (Value::Text(text), outside)
        }
        None => (Value::Nothing, false),
    };
    Ok(Value::List(vec![
        text,
        Value::Bool(outside),
        Value::Integer(precision.clone()),
        interval.map_or(Value::Nothing, Value::Expr),
    ]))
}

fn invalid() -> Error {
    Error::new(ErrorKind::Internal, "invalid numeric presentation")
}
