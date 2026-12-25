use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

use crate::process_memory::MemorySampler;
use crate::{Clock, EngineMemory, Interrupt, InterruptKind, Limits, StackProbe};

/// Lets a host cancel a computation from another thread.
#[derive(Clone, Debug, Default)]
pub struct CancelToken {
    cancelled: Arc<AtomicBool>,
}

impl CancelToken {
    pub fn new() -> CancelToken {
        CancelToken::default()
    }

    /// A token that reads `flag`: storing `true` there cancels every run
    /// holding this token. Lets a host share one flag, such as one a signal
    /// watcher sets, and clear it between calls.
    pub fn from_flag(flag: Arc<AtomicBool>) -> CancelToken {
        CancelToken { cancelled: flag }
    }

    pub fn cancel(&self) {
        self.cancelled.store(true, Ordering::SeqCst);
    }

    pub fn is_cancelled(&self) -> bool {
        self.cancelled.load(Ordering::SeqCst)
    }
}

/// The execution context of one call: its limits, clock, cancellation token,
/// and memory accounting.
///
/// Long loops call [`Run::check`] at regular points (each step boundary, and
/// every few thousand iterations inside a step).
#[derive(Clone, Debug)]
pub struct Run {
    limits: Limits,
    clock: Clock,
    cancel: CancelToken,
    engine_memory: EngineMemory,
    threads: usize,
    memory_sampler: MemorySampler,
    stops: Vec<CancelToken>,
}

impl Run {
    pub fn new(
        limits: Limits,
        clock: Clock,
        cancel: CancelToken,
        engine_memory: EngineMemory,
        threads: usize,
    ) -> Run {
        Run {
            limits,
            clock,
            cancel,
            engine_memory,
            threads: threads.max(1),
            memory_sampler: MemorySampler::new(),
            stops: Vec::new(),
        }
    }

    /// An unlimited run on the system clock, with the default thread count
    /// ([`DEFAULT_THREADS`]): for tests and tools that need no limits or
    /// cancellation.
    pub fn unlimited() -> Run {
        Run::new(
            Limits::default(),
            Clock::system(),
            CancelToken::new(),
            EngineMemory::new(),
            DEFAULT_THREADS,
        )
    }

    pub fn clock(&self) -> &Clock {
        &self.clock
    }

    pub fn engine_memory(&self) -> &EngineMemory {
        &self.engine_memory
    }

    pub fn threads(&self) -> usize {
        self.threads
    }

    /// Returns an interrupt if the computation must stop now.
    pub fn check(&self) -> Result<(), Interrupt> {
        self.check_on_stack(StackProbe::DYNAMIC)
    }

    /// Reuse an entry's stack snapshot, without suppressing deep checkpoints.
    #[doc(hidden)]
    #[inline]
    pub fn check_on_stack(&self, stack: StackProbe) -> Result<(), Interrupt> {
        if stack.sample() {
            return Err(Interrupt {
                kind: InterruptKind::StackLimit,
            });
        }
        if self.cancel.is_cancelled() || self.stopped() {
            return Err(Interrupt {
                kind: InterruptKind::Cancelled,
            });
        }
        if let Some(limit) = self.limits.time_limit {
            let elapsed = self.clock.elapsed();
            if elapsed >= limit {
                return Err(Interrupt {
                    kind: InterruptKind::TimeLimit { limit, elapsed },
                });
            }
        }
        if let Some(limit) = self.limits.memory_limit_engine {
            let measured = self.engine_memory.current();
            if measured > limit {
                return Err(Interrupt {
                    kind: InterruptKind::EngineMemoryLimit { limit, measured },
                });
            }
        }
        if let Some(limit) = self.limits.memory_limit {
            // Sampled at most every few milliseconds; `None` where the
            // platform cannot report it (see `process_resident_memory`).
            if let Some(measured) = self.memory_sampler.resident_memory()
                && measured > limit
            {
                return Err(Interrupt {
                    kind: InterruptKind::MemoryLimit { limit, measured },
                });
            }
        }
        Ok(())
    }

    pub fn limits(&self) -> &Limits {
        &self.limits
    }

    /// A copy with a deadline measured from now, bounded by the original
    /// workspace deadline. The original run remains available to distinguish
    /// an operation budget from an interrupt of the enclosing computation.
    pub fn within(&self, duration: std::time::Duration) -> Run {
        let mut run = self.clone();
        let deadline = self.clock.elapsed().saturating_add(duration);
        run.limits.time_limit = Some(
            self.limits
                .time_limit
                .map_or(deadline, |limit| limit.min(deadline)),
        );
        run
    }

    /// Applies operation-local time and memory caps without resetting the
    /// clock, cancellation, or memory accounting. Inherited caps still apply.
    /// A memory cap bounds both sampled resident memory and tracked engine
    /// allocations, so there is a check even without a resident sampler.
    #[doc(hidden)]
    pub fn within_budget(&self, time: Option<std::time::Duration>, memory: Option<u64>) -> Run {
        let mut run = time.map_or_else(|| self.clone(), |time| self.within(time));
        if let Some(memory) = memory {
            let cap = |previous: Option<u64>| Some(previous.map_or(memory, |n| n.min(memory)));
            run.limits.memory_limit = cap(run.limits.memory_limit);
            run.limits.memory_limit_engine = cap(run.limits.memory_limit_engine);
        }
        run
    }

    /// A run with the same limits, clock, cancellation, memory accounting,
    /// and threads that can also be stopped on its own, by the returned
    /// token, without cancelling this one (a run a host builds has no such
    /// tokens, and no allocation for them). For speculative work: a search
    /// that runs later candidates while an earlier one may still succeed
    /// stops them once it does. A stopped child reports `Cancelled`.
    pub fn child(&self) -> (Run, CancelToken) {
        let stop = CancelToken::new();
        let mut child = self.clone();
        child.stops.push(stop.clone());
        (child, stop)
    }

    fn stopped(&self) -> bool {
        self.stops.iter().any(CancelToken::is_cancelled)
    }
}

/// The default number of threads for a computation: 2, decided 2026-12-17
/// "for now", so parallel paths are exercised everywhere (tests,
/// benchmarks, users) while the machine stays under control. Parallel work
/// starts only above each site's cost threshold, and results never depend
/// on the thread count (see docs/design/parallelism.md, "Defaults").
///
/// Kept below [`Run`]: the extracted Lean models cite `Run`'s and
/// `Run::check`'s source lines, so code above them keeps its line count.
pub const DEFAULT_THREADS: usize = 2;
