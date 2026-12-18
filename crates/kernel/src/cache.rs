//! The result-cache hook. `verin-storage` implements it; a host attaches one
//! to a workspace ([`Workspace::attach_result_cache`](crate::Workspace::attach_result_cache)).
//! [`Ctx::call`](crate::Ctx::call) consults it only for operations
//! registered as cacheable, outside `.assume` scopes, so every other call
//! costs one flag test.

use crate::{Ctx, Error, OperationId, Value};

/// Computes the call when the cache cannot answer: runs the implementation
/// in the context it is given (which may carry a different recorder) and
/// records the call's step there.
pub type Compute<'a> = &'a mut dyn FnMut(&Ctx<'_>) -> Result<Value, Error>;

/// Answers calls to cacheable operations from stored results.
///
/// An implementation must return exactly what `compute` would return: a
/// stored result that cannot be read back reliably (a damaged entry, an
/// unreadable disk) is a miss, never an answer. Errors from `compute` pass
/// through unchanged; a cache's own failures never surface as errors.
pub trait ResultCache: Send + Sync {
    /// For hosts that need the concrete cache back (saving the entries a
    /// workspace produced).
    fn as_any(&self) -> &dyn std::any::Any;

    fn call(
        &self,
        ctx: &Ctx<'_>,
        operation: OperationId,
        arguments: &[Value],
        compute: Compute<'_>,
    ) -> Result<Value, Error>;
}

/// Plain-data state for the currently dispatched operation. State and final
/// results are separate: a checkpoint is never an answer to the call.
#[doc(hidden)]
pub trait Checkpoints: Send + Sync {
    fn load(&self, ctx: &Ctx<'_>) -> Result<Option<Value>, Error>;
    fn save(&self, ctx: &Ctx<'_>, state: &Value);
}
