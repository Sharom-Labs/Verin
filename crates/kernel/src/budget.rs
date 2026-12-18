use std::time::Duration;

use crate::{Ctx, Error, ErrorKind, Integer, NodeView, Value};

/// A stop rule for an operation that can return its best result so far.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Budget {
    Work(u64),
    Time(std::time::Duration),
    Both {
        work: u64,
        time: std::time::Duration,
    },
}

impl Budget {
    /// Decode the dispatch representation of a budget. `Nothing` means
    /// there is no explicit stop rule.
    pub fn from_value(
        ctx: &Ctx<'_>,
        value: &Value,
        parameter: &str,
    ) -> Result<Option<Self>, Error> {
        Ok(match parse(ctx, value, parameter)? {
            (Some(work), Some(time)) => Some(Self::Both { work, time }),
            (Some(work), None) => Some(Self::Work(work)),
            (None, Some(time)) => Some(Self::Time(time)),
            (None, None) => None,
        })
    }

    /// Encode the dispatch representation without rounding its duration.
    pub fn into_value(self) -> Value {
        let work = |n| Value::Integer(Integer::from_i128(i128::from(n)));
        let time = |d: std::time::Duration| {
            Value::List(vec![
                Value::Text("duration_nanoseconds".to_owned()),
                Value::Integer(Integer::from_i128(d.as_nanos() as i128)),
            ])
        };
        match self {
            Self::Work(n) => work(n),
            Self::Time(d) => time(d),
            Self::Both { work: n, time: d } => Value::List(vec![
                Value::List(vec![Value::Text("work".to_owned()), work(n)]),
                Value::List(vec![Value::Text("time".to_owned()), time(d)]),
            ]),
        }
    }
}

fn parse(
    ctx: &Ctx<'_>,
    value: &Value,
    parameter: &str,
) -> Result<(Option<u64>, Option<Duration>), Error> {
    let malformed = || {
        Error::new(
            ErrorKind::InvalidArgument {
                parameter: parameter.to_owned(),
            },
            "budget takes nonnegative work units, a duration, or a mapping of work and time limits",
        )
    };
    let work = |value: &Value| match value {
        Value::Integer(n) if !n.is_negative() => Ok(n
            .to_i128()
            .and_then(|n| u64::try_from(n).ok())
            .unwrap_or(u64::MAX)),
        _ => Err(malformed()),
    };
    let time = |value: &Value| -> Result<Duration, Error> {
        let nanos = match value {
            Value::List(items) => match items.as_slice() {
                [Value::Text(tag), Value::Integer(n)] if tag == "duration_nanoseconds" => {
                    n.to_i128()
                }
                _ => None,
            },
            // C passes its time limit in seconds. A rational expression
            // represents fractional seconds without changing the work unit.
            Value::Integer(n) => n.to_i128().and_then(|n| n.checked_mul(1_000_000_000)),
            Value::Expr(e) => match ctx.view(*e)? {
                NodeView::Integer(n) => n.to_i128().and_then(|n| n.checked_mul(1_000_000_000)),
                NodeView::Rational(q) if !q.numerator().is_negative() => q
                    .numerator()
                    .to_i128()
                    .and_then(|n| n.checked_mul(1_000_000_000))
                    .zip(q.denominator().to_i128())
                    .map(|(n, d)| n / d),
                _ => None,
            },
            _ => None,
        }
        .filter(|&n| n >= 0)
        .ok_or_else(malformed)?;
        let secs = u64::try_from(nanos / 1_000_000_000).map_err(|_| malformed())?;
        Ok(Duration::new(secs, (nanos % 1_000_000_000) as u32))
    };
    match value {
        Value::Nothing => Ok((None, None)),
        Value::Integer(_) => Ok((Some(work(value)?), None)),
        Value::List(items) if matches!(items.first(), Some(Value::Text(_))) => {
            Ok((None, Some(time(value)?)))
        }
        Value::Expr(e) => match ctx.view(*e)? {
            NodeView::Integer(n) => Ok((Some(work(&Value::Integer(n.clone()))?), None)),
            _ => Ok((None, Some(time(value)?))),
        },
        Value::List(items) if !items.is_empty() => {
            let mut w = None;
            let mut t = None;
            for pair in items {
                match pair {
                    Value::List(pair) => match pair.as_slice() {
                        [Value::Text(key), limit] if key == "work" && w.is_none() => {
                            w = Some(work(limit)?)
                        }
                        [Value::Text(key), limit] if key == "time" && t.is_none() => {
                            t = Some(time(limit)?)
                        }
                        _ => return Err(malformed()),
                    },
                    _ => return Err(malformed()),
                }
            }
            Ok((w, t))
        }
        _ => Err(malformed()),
    }
}
