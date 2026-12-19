//! The two readings of a host literal; both are exact before Verin rounds.

use verin_arithmetic::{Dyadic, Integer, Rational};
use verin_kernel::{Ctx, Error, ErrorKind, Expr, Value};

use crate::{evaluate, invalid, literal, precision::Precision, value};

enum Reading {
    Printed,
    Stored,
}

pub(crate) fn rounded(
    ctx: &Ctx<'_>,
    input: &Value,
    read_as: &Value,
    precision: Precision,
) -> Result<Expr, Error> {
    let bits = precision.bits;
    if let Value::Expr(e) = input {
        if !matches!(read_as, Value::Nothing) {
            return Err(invalid(
                "read_as",
                "read_as does not apply to a Verin value; omit it",
            ));
        }
        return evaluate::rounded(ctx, *e, bits);
    }
    let reading = match read_as {
        Value::Nothing => None,
        Value::Text(name) if name == "printed" => Some(Reading::Printed),
        Value::Text(name) if name == "stored" => Some(Reading::Stored),
        Value::Text(name) => return Err(unknown(name)),
        _ => {
            return Err(invalid(
                "read_as",
                "use read_as=\"printed\" or read_as=\"stored\"",
            ));
        }
    };
    let (text, binary) = match input {
        Value::Text(text) => (text, None),
        Value::List(parts) => match parts.as_slice() {
            [
                Value::Text(text),
                Value::Integer(numerator),
                Value::Integer(denominator),
            ] => (text, Some((numerator, denominator))),
            _ => {
                return Err(invalid(
                    "value",
                    "expected printed text and a stored binary ratio",
                ));
            }
        },
        _ => {
            return Err(invalid(
                "value",
                "Float takes a Verin value, decimal text, or host float",
            ));
        }
    };
    let printed = || literal::parse(ctx, text, "value");
    let stored = || {
        if let Some((n, d)) = binary {
            if d.signum() <= 0
                || d.magnitude_limbs()
                    .iter()
                    .map(|word| word.count_ones() as u64)
                    .sum::<u64>()
                    != 1
            {
                return Err(invalid(
                    "value",
                    "a stored binary ratio needs a positive power-of-two denominator",
                ));
            }
            return Ok(Rational::new(n.clone(), d.clone(), ctx.run())?);
        }
        // Validate the decimal grammar first, as on the printed path. Rust's
        // finite binary64 parse uses the same nearest-even conversion as Python.
        printed()?;
        let host: f64 = text
            .trim()
            .parse()
            .map_err(|_| invalid("value", "not a finite decimal literal"))?;
        stored_double(host)
    };
    let round = |value| -> Result<Dyadic, Error> {
        Ok(Dyadic::from_rational(&value, bits, value::rounding(ctx), ctx.run())?.0)
    };
    let number = match reading {
        Some(Reading::Printed) => round(printed()?)?,
        Some(Reading::Stored) => round(stored()?)?,
        None => {
            let printed = round(printed()?)?;
            let stored = match stored() {
                Ok(rational) => description(&round(rational)?)?,
                Err(error) if matches!(error.kind, ErrorKind::InvalidArgument { .. }) => {
                    error.message
                }
                Err(error) => return Err(error),
            };
            let requested = match precision.digits() {
                Some(digits) => format!("{digits} decimal digits ({bits} bits)"),
                None => format!("{bits} bits"),
            };
            return Err(invalid(
                "read_as",
                &format!(
                    "choose read_as for {text:?} at {requested}: read_as=\"printed\" gives {}; read_as=\"stored\" gives {stored}",
                    description(&printed)?,
                ),
            ));
        }
    };
    value::float(ctx, &number, bits)
}

fn stored_double(host: f64) -> Result<Rational, Error> {
    if !host.is_finite() {
        return Err(invalid(
            "value",
            "no finite binary64 value (the decimal overflows)",
        ));
    }
    let raw = host.to_bits();
    let exponent = ((raw >> 52) & 0x7ff) as i64;
    let fraction = raw & ((1 << 52) - 1);
    let (mantissa, exponent) = if exponent == 0 {
        (fraction, -1074)
    } else {
        (fraction | (1 << 52), exponent - 1075)
    };
    let mantissa = if raw >> 63 == 0 {
        mantissa as i64
    } else {
        -(mantissa as i64)
    };
    Ok(Dyadic::from_parts(Integer::from_i64(mantissa), exponent)?.to_rational())
}

fn description(value: &Dyadic) -> Result<String, Error> {
    value::check_rational_size(value)?;
    let exact = value.to_rational();
    let n = exact.numerator().to_decimal();
    let d = exact.denominator().to_decimal();
    Ok(if d == "1" { n } else { format!("{n}/{d}") })
}

fn unknown(name: &str) -> Error {
    // The candidate strings are fixed and short; keep only one row of the
    // edit-distance table, even when the misspelling is long.
    fn distance(name: &str, candidate: &str) -> usize {
        let mut row = [0, 1, 2, 3, 4, 5, 6, 7];
        for (i, c) in name.chars().enumerate() {
            let mut diagonal = row[0];
            row[0] = i + 1;
            for (j, d) in candidate.chars().enumerate() {
                let above = row[j + 1];
                row[j + 1] = (diagonal + usize::from(!c.eq_ignore_ascii_case(&d)))
                    .min(above + 1)
                    .min(row[j] + 1);
                diagonal = above;
            }
        }
        row[candidate.len()]
    }
    let closest = ["printed", "stored"]
        .into_iter()
        .min_by_key(|candidate| distance(name, candidate))
        .unwrap();
    Error::new(
        ErrorKind::UnknownName {
            name: name.into(),
            suggestions: vec![closest.into()],
        },
        format!("unknown read_as value {name:?}; did you mean {closest:?}?"),
    )
}
