use verin_arithmetic::Integer;

use crate::{Certificate, CostFunction, Expr};

/// A three-valued answer. `Unknown` means "couldn't decide", never "depends".
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Truth {
    True,
    False,
    Unknown,
    /// A resource stop could not decide the proposition. No truth is asserted.
    UnknownWith(Expr),
}

/// An argument or result of a dispatched operation.
///
/// The generated typed API converts to and from these; the Python and C
/// bindings convert host values through one table-driven path.
#[derive(Clone, Debug, PartialEq)]
pub enum Value {
    Expr(Expr),
    Bool(bool),
    Truth(Truth),
    Integer(Integer),
    Text(String),
    List(Vec<Value>),
    Certificate(Box<Certificate>),
    Nothing,
    /// An in-process callback; cannot be deferred, cached or serialized.
    CostFunction(CostFunction),
}
