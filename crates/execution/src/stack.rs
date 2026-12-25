//! One stack per active engine entry. Work never migrates to another thread.

/// Maximum dependency edges, excluding the leaf.
#[cfg(not(target_family = "wasm"))]
pub const MAX_EXPRESSION_DEPTH: u16 = 20_480;
#[cfg(target_family = "wasm")]
pub const MAX_EXPRESSION_DEPTH: u16 = 72;

/// Owned values can also be cloned or dropped on a host stack.
pub const MAX_CONTAINER_DEPTH: usize = 256;

pub const ENGINE_STACK: usize = 512 * 1024 * 1024;
const DEEP_STACK: usize = 256 * 1024;

/// Snapshot for checkpoints on the shallow part of an active stack.
#[derive(Clone, Copy)]
#[doc(hidden)]
pub struct StackProbe(usize);

impl StackProbe {
    pub(crate) const DYNAMIC: Self = Self(0);

    #[inline]
    pub(crate) fn sample(self) -> bool {
        let marker = 0u8;
        // A different worker, or a suspended entry, falls back to the
        // dynamic gauge. Only addresses in this entry's shallow range skip it.
        let distance = self.0.wrapping_sub(std::ptr::addr_of!(marker) as usize);
        distance >= DEEP_STACK && sample_stack()
    }
}

#[cfg(not(any(target_family = "wasm", all(windows, target_arch = "aarch64"))))]
mod native {
    use super::{DEEP_STACK, ENGINE_STACK, StackProbe};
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
        cache: Cache,
    }

    thread_local! {
        static GAUGE: Gauge = const { Gauge { top: Cell::new(0), deep: Cell::new(false), cache: Cache(Cell::new(None)) } };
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
            if (DEEP_STACK..ENGINE_STACK).contains(&used) {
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
    pub fn enter<R>(body: impl FnOnce(StackProbe) -> R) -> R {
        GAUGE.with(|gauge| {
            if gauge.distance() < ENGINE_STACK {
                return body(StackProbe(gauge.top.get()));
            }
            let mut stack = gauge.cache.0.take().unwrap_or_else(spare_stack);
            let probe = StackProbe(stack.base().get());
            let (result, deep) = run(gauge, &mut stack, || body(probe));
            if !deep {
                gauge.cache.0.set(Some(stack));
            }
            result
        })
    }

    fn run<R>(gauge: &Gauge, stack: &mut DefaultStack, body: impl FnOnce() -> R) -> (R, bool) {
        let mut body = Some(body);
        let mut output = None;
        let deep = switch(gauge, stack, &mut || {
            output = Some(body.take().expect("a stack entry runs once")());
        });
        (output.expect("the stack entry returned"), deep)
    }

    // Keep captures and results on the caller's stack. Only the borrowed
    // entry point crosses the coroutine interface, regardless of their size.
    fn switch(gauge: &Gauge, stack: &mut DefaultStack, invoke: &mut dyn FnMut()) -> bool {
        let _entry = Entry {
            gauge,
            previous_top: gauge.top.replace(stack.base().get()),
            previous_deep: gauge.deep.replace(false),
        };
        let call = ScopedCoroutine::with_stack(stack, |parent, ()| PARENT.set(parent, invoke));
        let CoroutineResult::Return(()) = call.scope(|mut call| call.resume(())) else {
            unreachable!("engine calls never yield")
        };
        gauge.deep.get()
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
    pub fn enter<R>(body: impl FnOnce(super::StackProbe) -> R) -> R {
        let body = || body(super::StackProbe::DYNAMIC);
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

#[doc(hidden)]
pub use native::enter as on_engine_stack_with_probe;
#[cfg(any(target_os = "macos", target_os = "linux"))]
pub use native::measure as measure_stack;
pub use native::{host as on_host_stack, sample as sample_stack};

#[inline]
pub fn on_engine_stack<R>(body: impl FnOnce() -> R) -> R {
    native::enter(|_| body())
}
