//! Rust adapters for the input alternatives declared in the shared schema.

use verin_kernel::{Expr, Value};

/// One name or an ordered list of indeterminate names.
pub trait RingNames {
    #[doc(hidden)]
    fn into_value(self) -> Value;
}
impl RingNames for &str {
    fn into_value(self) -> Value {
        Value::Text(self.to_owned())
    }
}
impl RingNames for &[&str] {
    fn into_value(self) -> Value {
        Value::List(self.iter().map(|s| Value::Text((*s).to_owned())).collect())
    }
}
impl<const N: usize> RingNames for &[&str; N] {
    fn into_value(self) -> Value {
        self.as_slice().into_value()
    }
}

/// A single point (for a univariate polynomial) or keyed evaluation points.
pub trait RingValues {
    #[doc(hidden)]
    fn into_value(self) -> Value;
}
impl RingValues for Expr {
    fn into_value(self) -> Value {
        Value::Expr(self)
    }
}
impl RingValues for &[(Expr, Expr)] {
    fn into_value(self) -> Value {
        Value::List(
            self.iter()
                .map(|&(key, value)| Value::List(vec![Value::Expr(key), Value::Expr(value)]))
                .collect(),
        )
    }
}
impl<const N: usize> RingValues for &[(Expr, Expr); N] {
    fn into_value(self) -> Value {
        self.as_slice().into_value()
    }
}

/// An existing matrix or a slice of rows for matrix construction.
pub trait MatrixInput {
    #[doc(hidden)]
    fn into_value(self) -> Value;
}
impl MatrixInput for Expr {
    fn into_value(self) -> Value {
        Value::Expr(self)
    }
}
impl MatrixInput for &[Vec<Expr>] {
    fn into_value(self) -> Value {
        Value::List(
            self.iter()
                .map(|row| Value::List(row.iter().copied().map(Value::Expr).collect()))
                .collect(),
        )
    }
}
impl<const N: usize> MatrixInput for &[Vec<Expr>; N] {
    fn into_value(self) -> Value {
        self.as_slice().into_value()
    }
}
impl MatrixInput for &Vec<Vec<Expr>> {
    fn into_value(self) -> Value {
        self.as_slice().into_value()
    }
}

/// An expression (such as a set) or a tuple of expressions.
pub trait ExpressionOrTuple {
    #[doc(hidden)]
    fn into_value(self) -> Value;
}
impl ExpressionOrTuple for Expr {
    fn into_value(self) -> Value {
        Value::Expr(self)
    }
}
impl ExpressionOrTuple for &[Expr] {
    fn into_value(self) -> Value {
        Value::List(self.iter().copied().map(Value::Expr).collect())
    }
}
impl ExpressionOrTuple for &Vec<Expr> {
    fn into_value(self) -> Value {
        self.as_slice().into_value()
    }
}
impl<const N: usize> ExpressionOrTuple for &[Expr; N] {
    fn into_value(self) -> Value {
        self.as_slice().into_value()
    }
}
impl ExpressionOrTuple for (Expr, Expr) {
    fn into_value(self) -> Value {
        Value::List(vec![Value::Expr(self.0), Value::Expr(self.1)])
    }
}

// The generated C adapter forwards values after checking their schema type.
macro_rules! checked_value {
    ($($kind:ident),+ $(,)?) => {$(
        impl $kind for Value {
            fn into_value(self) -> Value { self }
        }
    )+};
}
checked_value!(RingNames, RingValues, MatrixInput, ExpressionOrTuple);
