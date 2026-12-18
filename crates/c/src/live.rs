//! Counts the objects the C caller owns (workspaces, contexts, values,
//! text, and bytes), so a program or test can check that it freed
//! everything: `verin_live_objects()` is 0 again once it has.

use std::sync::atomic::{AtomicU64, Ordering};

static LIVE: AtomicU64 = AtomicU64::new(0);

pub fn created() {
    LIVE.fetch_add(1, Ordering::Relaxed);
}

pub fn released() {
    LIVE.fetch_sub(1, Ordering::Relaxed);
}

pub fn count() -> u64 {
    LIVE.load(Ordering::Relaxed)
}
