use std::sync::Arc;

use crate::{Facts, OperationId, Settings, Value};

/// Identifies a pending (deferred) value in a workspace.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PendingId(pub(crate) u32);

/// What a pending value will compute when forced.
#[derive(Clone, Debug)]
pub struct PendingSpec {
    pub operation: OperationId,
    pub arguments: Vec<Value>,
    /// Captured at creation; used when forced, whatever is in effect then.
    pub settings: Arc<Settings>,
    /// Facts known without running (shape, domain), so facts never force.
    pub facts: Facts,
}
