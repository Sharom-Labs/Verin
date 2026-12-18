//! The language-neutral forms of an optional simplification measure.

use std::{fmt, sync::Arc};

use crate::{Ctx, Error, Expr, Integer, Value};

type Measure = dyn Fn(&Ctx<'_>, Expr) -> Result<u64, Error> + Send + Sync;

/// An opaque, in-process measure. Not serializable or suitable for a cache key.
#[derive(Clone)]
pub struct CostFunction(Arc<Measure>);

impl CostFunction {
    pub fn measure(&self, ctx: &Ctx<'_>, expression: Expr) -> Result<u64, Error> {
        (self.0)(ctx, expression)
    }
}

impl PartialEq for CostFunction {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

impl fmt::Debug for CostFunction {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("<in-process cost function>")
    }
}

/// The cost to minimize: per-function weights, or a whole-expression measure.
#[derive(Clone, Debug, PartialEq)]
pub enum Cost {
    Weights(Vec<(Expr, Integer)>),
    Callable(CostFunction),
}

impl Cost {
    /// Supply a deterministic whole-expression measure with nonnegative costs.
    /// Its answers are used only for choosing between equivalent expressions.
    pub fn measure(
        f: impl Fn(&Ctx<'_>, Expr) -> Result<u64, Error> + Send + Sync + 'static,
    ) -> Self {
        Self::Callable(CostFunction(Arc::new(f)))
    }

    #[doc(hidden)]
    pub fn into_value(self) -> Value {
        match self {
            Self::Weights(pairs) => Value::List(
                pairs
                    .into_iter()
                    .map(|(f, n)| Value::List(vec![Value::Expr(f), Value::Integer(n)]))
                    .collect(),
            ),
            Self::Callable(f) => Value::CostFunction(f),
        }
    }
}
