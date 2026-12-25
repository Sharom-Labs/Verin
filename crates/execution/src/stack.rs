//! One stack per active engine entry. Work never migrates to another thread.

/// Maximum dependency edges, excluding the leaf.
#[cfg(not(target_family = "wasm"))]
pub const MAX_EXPRESSION_DEPTH: u16 = 20_480;
#[cfg(target_family = "wasm")]
pub const MAX_EXPRESSION_DEPTH: u16 = 72;

/// Owned values can also be cloned or dropped on a host stack.
pub const MAX_CONTAINER_DEPTH: usize = 256;

pub const ENGINE_STACK: usize = 512 * 1024 * 1024;

#[cfg(not(any(target_family = "wasm", all(windows, target_arch = "aarch64"))))]
mod native {
    use super::ENGINE_STACK;
    use corosensei::{
        CoroutineResult, ScopedCoroutine, Yielder,
        stack::{DefaultStack, Stack},
    };
    use std::{cell::Cell, sync::Mutex};

    // Retain at most one shallow mapping when a thread exits. No lock
    // is held during a call, or taken for subsequent calls on a thread.
    static SPARE: Mutex<Option<DefaultStack>> = Mutex::new(None);
    struct Cache(Cell<Option<DefaultStack>>);
    impl Drop for Cache {
        fn drop(&mut self) {
            if let Some(stack) = self.0.take()
                && let Ok(mut spare) = SPARE.try_lock()
                && spare.is_none()
            {
                *spare = Some(stack);
            }
        }
    }
    struct Gauge {
        top: Cell<usize>,
        deep: Cell<bool>,
    }

    thread_local! {
        static CACHE: Cache = const { Cache(Cell::new(None)) };
        static GAUGE: Gauge = const { Gauge { top: Cell::new(0), deep: Cell::new(false) } };
    }
    scoped_tls::scoped_thread_local!(static PARENT: Yielder<(), ()>);

    struct Entry<'a> {
        gauge: &'a Gauge,
        previous_top: usize,
        previous_deep: bool,
    }

    impl Drop for Entry<'_> {
        fn drop(&mut self) {
            self.gauge.top.set(self.previous_top);
            self.gauge.deep.set(self.previous_deep);
        }
    }

    impl Gauge {
        #[inline]
        fn distance(&self) -> usize {
            let marker = 0u8;
            self.top
                .get()
                .wrapping_sub(std::ptr::addr_of!(marker) as usize)
        }
    }

    #[inline]
    pub fn sample() -> bool {
        GAUGE.with(|gauge| {
            let used = gauge.distance();
            if (256 * 1024..ENGINE_STACK).contains(&used) {
                gauge.deep.set(true);
                // Emergency margin for unwinding and paths that compose several
                // individually bounded recursions. Not the logical depth limit.
                return used >= ENGINE_STACK - 32 * 1024 * 1024;
            }
            false
        })
    }

    pub fn host<R>(body: impl FnOnce() -> R + Send) -> R {
        if GAUGE.with(|gauge| gauge.distance() < ENGINE_STACK) {
            PARENT.with(|y| y.on_parent_stack(body))
        } else {
            body()
        }
    }

    #[cold]
    #[inline(never)]
    fn spare_stack() -> DefaultStack {
        // A fork may leave the mutex owned by a thread that did not
        // survive. An unavailable spare is only a cache miss.
        SPARE
            .try_lock()
            .ok()
            .and_then(|mut spare| spare.take())
            .unwrap_or_else(|| DefaultStack::new(ENGINE_STACK).expect("reserve engine stack"))
    }

    #[inline]
    pub fn enter<R>(body: impl FnOnce() -> R) -> R {
        GAUGE.with(|gauge| {
            if gauge.distance() < ENGINE_STACK {
                return body();
            }
            CACHE.with(|cache| {
                let mut stack = cache.0.take().unwrap_or_else(spare_stack);
                let result = run(gauge, &mut stack, body);
                if !result.1 {
                    cache.0.set(Some(stack));
                }
                result.0
            })
        })
    }

    fn run<R>(gauge: &Gauge, stack: &mut DefaultStack, body: impl FnOnce() -> R) -> (R, bool) {
        let _entry = Entry {
            gauge,
            previous_top: gauge.top.replace(stack.base().get()),
            previous_deep: gauge.deep.replace(false),
        };
        let call = ScopedCoroutine::with_stack(stack, |parent, ()| PARENT.set(parent, body));
        let CoroutineResult::Return(result) = call.scope(|mut call| call.resume(())) else {
            unreachable!("engine calls never yield")
        };
        (result, gauge.deep.get())
    }

    /// Measure demand-paged stack memory by unmapping only the fresh stack
    /// between resident-size readings. The result stays alive across both.
    #[doc(hidden)]
    pub fn measure<R>(body: impl FnOnce() -> R) -> (R, usize) {
        let mut stack = DefaultStack::new(ENGINE_STACK).unwrap();
        let (result, _) = GAUGE.with(|gauge| run(gauge, &mut stack, body));
        let rss = || crate::process_resident_memory().expect("RSS counter");
        let before = rss();
        drop(stack);
        (result, before.saturating_sub(rss()) as usize)
    }
}

#[cfg(any(target_family = "wasm", all(windows, target_arch = "aarch64")))]
mod native {
    pub fn enter<R>(body: impl FnOnce() -> R) -> R {
        #[cfg(target_family = "wasm")]
        return body();
        #[cfg(windows)]
        stacker::maybe_grow(super::ENGINE_STACK, super::ENGINE_STACK + 1024 * 1024, body)
    }
    pub fn host<R>(body: impl FnOnce() -> R + Send) -> R {
        body()
    }
    pub fn sample() -> bool {
        false
    }
}

#[cfg(any(target_os = "macos", target_os = "linux"))]
pub use native::measure as measure_stack;
pub use native::{enter as on_engine_stack, host as on_host_stack, sample as sample_stack};
