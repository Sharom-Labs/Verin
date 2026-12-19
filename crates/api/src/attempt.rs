//! Search diagnostics returned by structural inspection.

use verin_kernel::{Error, ErrorKind, Expr, Value};

/// The outcome of an algorithm's search, distinct from a derivation `Step`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Attempt {
    pub method: String,
    pub outcome: String,
    pub reason: String,
}

impl Attempt {
    fn into_value(self) -> Value {
        Value::List(vec![
            Value::Text(self.method),
            Value::Text(self.outcome),
            Value::Text(self.reason),
        ])
    }

    fn from_value(value: Value) -> Option<Self> {
        let Value::List(fields) = value else {
            return None;
        };
        let [
            Value::Text(method),
            Value::Text(outcome),
            Value::Text(reason),
        ] = <[Value; 3]>::try_from(fields).ok()?
        else {
            return None;
        };
        Some(Self {
            method,
            outcome,
            reason,
        })
    }
}

/// An unevaluated part and the information needed to retry it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IncompletePart {
    pub part: Expr,
    pub reason: String,
    pub hint: String,
    pub attempts: Vec<Attempt>,
}

impl From<verin_kernel::IncompletePart> for IncompletePart {
    fn from(value: verin_kernel::IncompletePart) -> Self {
        Self {
            part: value.part,
            reason: value.reason,
            hint: value.hint,
            attempts: Vec::new(),
        }
    }
}

impl IncompletePart {
    #[doc(hidden)]
    pub fn from_value(operation: &str, value: Value) -> Result<Self, Error> {
        if let Value::List(mut fields) = value {
            let attempts = match fields.len() {
                3 => Some(Vec::new()),
                4 => match fields.pop() {
                    Some(Value::List(records)) => {
                        records.into_iter().map(Attempt::from_value).collect()
                    }
                    _ => None,
                },
                _ => None,
            };
            if let (
                Some(attempts),
                Ok([Value::Expr(part), Value::Text(reason), Value::Text(hint)]),
            ) = (attempts, <[Value; 3]>::try_from(fields))
            {
                return Ok(Self {
                    part,
                    reason,
                    hint,
                    attempts,
                });
            }
        }
        Err(Error::new(
            ErrorKind::Internal,
            format!("operation `{operation}` returned a malformed incomplete part"),
        ))
    }

    #[doc(hidden)]
    pub fn into_value(self) -> Value {
        Value::List(vec![
            Value::Expr(self.part),
            Value::Text(self.reason),
            Value::Text(self.hint),
            Value::List(self.attempts.into_iter().map(Attempt::into_value).collect()),
        ])
    }
}
