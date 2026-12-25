use std::fmt;
use std::time::Duration;

/// Why a computation stopped before finishing.
///
/// An interrupt is never a mathematical failure: a computation that ran out
/// of time can be resumed with a larger limit, and a cancelled one records
/// nothing as failed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Interrupt {
    pub kind: InterruptKind,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InterruptKind {
    /// The time limit was reached.
    TimeLimit { limit: Duration, elapsed: Duration },
    /// The whole-process memory limit was reached (sampled at checkpoints).
    MemoryLimit { limit: u64, measured: u64 },
    /// The engine-accounted memory limit was reached.
    EngineMemoryLimit { limit: u64, measured: u64 },
    /// The engine stack approached its emergency reserve.
    StackLimit,
    /// The user or host cancelled the computation.
    Cancelled,
}

impl fmt::Display for Interrupt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.kind {
            InterruptKind::TimeLimit { limit, elapsed } => write!(
                f,
                "time limit of {limit:?} reached after {elapsed:?}; resume with a larger time_limit"
            ),
            InterruptKind::MemoryLimit { limit, measured } => write!(
                f,
                "memory limit of {limit} bytes reached (process uses {measured}); resume with a larger memory_limit"
            ),
            InterruptKind::EngineMemoryLimit { limit, measured } => write!(
                f,
                "engine memory limit of {limit} bytes reached (engine uses {measured}); resume with a larger memory_limit_engine"
            ),
            InterruptKind::StackLimit => {
                write!(f, "operation nesting exceeds the engine stack budget")
            }
            InterruptKind::Cancelled => write!(f, "cancelled"),
        }
    }
}

impl std::error::Error for Interrupt {}
