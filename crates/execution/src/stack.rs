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
    thread_local! {
        static CACHE: Cache = const { Cache(Cell::new(None)) };
        static TOP: Cell<usize> = const { Cell::new(0) };
        static DEEP: Cell<bool> = const { Cell::new(false) };
    }
    scoped_tls::scoped_thread_local!(static PARENT: Yielder<(), ()>);

    struct Entry(usize, bool);
    impl Drop for Entry {
        fn drop(&mut self) {
            TOP.set(self.0);
            DEEP.set(self.1);
        }
    }

    #[inline]
    fn distance() -> usize {
        let marker = 0u8;
        TOP.get().wrapping_sub(std::ptr::addr_of!(marker) as usize)
    }

    #[inline]
    pub fn sample() -> bool {
        let used = distance();
        if (256 * 1024..ENGINE_STACK).contains(&used) {
            DEEP.set(true);
            // Emergency margin for unwinding and paths that compose several
            // individually bounded recursions. Not the logical depth limit.
            return used >= ENGINE_STACK - 32 * 1024 * 1024;
        }
        false
    }

    pub fn host<R>(body: impl FnOnce() -> R + Send) -> R {
        if distance() < ENGINE_STACK {
            PARENT.with(|y| y.on_parent_stack(body))
        } else {
            body()
        }
    }

    #[inline]
    pub fn enter<R>(body: impl FnOnce() -> R) -> R {
        if distance() < ENGINE_STACK {
            return body();
        }
        CACHE.with(|cache| {
            let mut stack = cache
                .0
                .take()
                // A fork may leave the mutex owned by a thread that
                // did not survive. An unavailable spare is only a cache miss.
                .or_else(|| SPARE.try_lock().ok()?.take())
                .unwrap_or_else(|| DefaultStack::new(ENGINE_STACK).expect("reserve engine stack"));
            let result = run(&mut stack, body);
            if !result.1 {
                cache.0.set(Some(stack));
            }
            result.0
        })
    }

    fn run<R>(stack: &mut DefaultStack, body: impl FnOnce() -> R) -> (R, bool) {
        let _entry = Entry(TOP.replace(stack.base().get()), DEEP.replace(false));
        let call = ScopedCoroutine::with_stack(stack, |parent, ()| PARENT.set(parent, body));
        let CoroutineResult::Return(result) = call.scope(|mut call| call.resume(())) else {
            unreachable!("engine calls never yield")
        };
        (result, DEEP.get())
    }

    /// Measure demand-paged stack memory by unmapping only the fresh stack
    /// between resident-size readings. The result stays alive across both.
    #[doc(hidden)]
    pub fn measure<R>(body: impl FnOnce() -> R) -> (R, usize) {
        let mut stack = DefaultStack::new(ENGINE_STACK).unwrap();
        let (result, _) = run(&mut stack, body);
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
