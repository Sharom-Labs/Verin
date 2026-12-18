//! Resource caps for a single operation. These are dispatch metadata, not
//! mathematical arguments, so a different cap can reuse a cache checkpoint.

use std::time::Duration;

/// Caps in addition to the enclosing scope's resource limits. `None` leaves
/// that resource governed by the scope; zero is an explicit cap.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CallBudget {
    pub time: Option<Duration>,
    /// Process memory cap, in bytes.
    pub memory: Option<u64>,
}

impl CallBudget {
    /// Decode the shared binding representation: a list of name/value pairs.
    /// Time is an exact integer count of nanoseconds; memory is in bytes.
    /// This does not invoke an operation or charge its budget.
    #[doc(hidden)]
    pub fn from_value(value: &verin_kernel::Value) -> Result<Self, verin_kernel::Error> {
        use verin_kernel::{Error, ErrorKind, Value};

        fn invalid() -> Error {
            Error::new(
                ErrorKind::InvalidArgument {
                    parameter: "budget".into(),
                },
                "pass a nonnegative time duration and/or a memory limit in bytes as budget",
            )
        }

        let mut budget = Self::default();
        let entries = match value {
            Value::Nothing => return Ok(budget),
            Value::List(entries) => entries,
            _ => return Err(invalid()),
        };
        for entry in entries {
            let Value::List(pair) = entry else {
                return Err(invalid());
            };
            let [Value::Text(key), Value::Integer(limit)] = pair.as_slice() else {
                return Err(invalid());
            };
            let limit = limit.to_i128().filter(|n| *n >= 0).ok_or_else(invalid)?;
            match key.as_str() {
                "time" if budget.time.is_none() => {
                    let seconds = u64::try_from(limit / 1_000_000_000).map_err(|_| invalid())?;
                    budget.time = Some(Duration::new(seconds, (limit % 1_000_000_000) as u32));
                }
                "memory" if budget.memory.is_none() => {
                    budget.memory = Some(u64::try_from(limit).map_err(|_| invalid())?);
                }
                _ => return Err(invalid()),
            }
        }
        Ok(budget)
    }
}
