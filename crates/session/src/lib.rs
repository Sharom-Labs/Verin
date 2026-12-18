//! Internal, binding-independent services. No C pointers or host objects.
mod computation;
mod inspect;
mod work;
use cedar::{Error, ErrorKind, Integer, Value};
pub use cedar_checking::Recording;
pub use computation::{Generation, Session, Shared};
pub use inspect::{certificate, step, structure};
pub use work::{load, save};

fn invalid(parameter: &str, message: impl Into<String>) -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: parameter.into(),
        },
        message,
    )
}
fn number(n: usize) -> Value {
    Value::Integer(Integer::from_i64(n as i64))
}
fn text(s: &str) -> Value {
    Value::Text(s.to_owned())
}
fn list(v: impl IntoIterator<Item = Value>) -> Value {
    Value::List(v.into_iter().collect())
}
fn fields<const N: usize>(items: [(&str, Value); N]) -> Value {
    list(
        items
            .into_iter()
            .map(|(key, value)| list([text(key), value])),
    )
}

#[rustfmt::skip]
#[path="generated/settings.rs"]
pub mod settings;
