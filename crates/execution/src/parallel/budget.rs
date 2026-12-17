use std::sync::OnceLock;
use std::sync::atomic::{AtomicUsize, Ordering};

/// How many helper threads parallel maps may run at once.
///
/// One budget serves the whole process ([`ThreadBudget::process`]): each
/// map asks for up to `threads - 1` helpers, works on its own thread too,
/// and gives the helpers back when it ends. A map that finds the budget
/// spent runs on its own thread alone, so nested maps and maps started from
/// several host threads never run more threads than the machine has, and
/// never wait for one another. Results never depend on how many helpers a
/// map got.
#[derive(Debug)]
pub struct ThreadBudget {
    limit: usize,
    in_use: AtomicUsize,
}

impl ThreadBudget {
    /// A budget of `helpers` threads beyond the callers' own (tests use
    /// their own, so they never compete with other tests for helpers).
    pub const fn new(helpers: usize) -> ThreadBudget {
        ThreadBudget {
            limit: helpers,
            in_use: AtomicUsize::new(0),
        }
    }

    /// The process's budget: one helper fewer than the hardware threads
    /// the operating system offers this process, since every map's caller
    /// works too.
    pub fn process() -> &'static ThreadBudget {
        static PROCESS: OnceLock<ThreadBudget> = OnceLock::new();
        PROCESS.get_or_init(|| {
            let hardware = std::thread::available_parallelism().map_or(1, |count| count.get());
            ThreadBudget::new(hardware - 1)
        })
    }

    /// The most helpers this budget ever grants at once.
    pub fn limit(&self) -> usize {
        self.limit
    }

    /// Helpers not in use right now.
    pub fn available(&self) -> usize {
        self.limit - self.in_use.load(Ordering::Relaxed).min(self.limit)
    }

    /// Takes up to `wanted` helpers; they return to the budget when the
    /// grant is dropped.
    pub(crate) fn acquire(&self, wanted: usize) -> Grant<'_> {
        let mut in_use = self.in_use.load(Ordering::Relaxed);
        loop {
            let granted = wanted.min(self.limit.saturating_sub(in_use));
            if granted == 0 {
                return Grant {
                    budget: self,
                    count: 0,
                };
            }
            match self.in_use.compare_exchange_weak(
                in_use,
                in_use + granted,
                Ordering::AcqRel,
                Ordering::Relaxed,
            ) {
                Ok(_) => {
                    return Grant {
                        budget: self,
                        count: granted,
                    };
                }
                Err(actual) => in_use = actual,
            }
        }
    }
}

/// Helpers taken from a [`ThreadBudget`], returned on drop (also by a
/// panic).
pub(crate) struct Grant<'b> {
    budget: &'b ThreadBudget,
    pub(crate) count: usize,
}

impl Drop for Grant<'_> {
    fn drop(&mut self) {
        if self.count > 0 {
            self.budget.in_use.fetch_sub(self.count, Ordering::AcqRel);
        }
    }
}
