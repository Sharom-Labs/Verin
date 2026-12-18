//! The size-independent C resource controls shared by generated options.

use std::time::Duration;

use verin::Error;

#[repr(C)]
pub struct CallBudget {
    pub flags: u32,
    pub time_nanoseconds: u64,
    pub memory_bytes: u64,
}

impl CallBudget {
    /// # Safety
    /// `budget` is NULL or valid for one read.
    pub(crate) unsafe fn read(budget: *const Self) -> Result<verin::CallBudget, Error> {
        // SAFETY: the caller guarantees the pointer is null or readable.
        let Some(budget) = (unsafe { crate::raw::object(budget) }) else {
            return Ok(verin::CallBudget::default());
        };
        const TIME: u32 = 1;
        const MEMORY: u32 = 2;
        if budget.flags & !(TIME | MEMORY) != 0 {
            return Err(crate::raw::invalid(
                "budget",
                "set only time and memory budget flags",
            ));
        }
        Ok(verin::CallBudget {
            time: (budget.flags & TIME != 0).then(|| Duration::from_nanos(budget.time_nanoseconds)),
            memory: (budget.flags & MEMORY != 0).then_some(budget.memory_bytes),
        })
    }
}
