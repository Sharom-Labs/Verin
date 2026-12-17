use std::sync::Mutex;

/// Hands out workspace identifiers. A released identifier is reused with the
/// generation after its last one, so handles from a dropped workspace are
/// rejected as stale by the next workspace with that identifier.
struct Pool {
    free: Vec<(u16, u16)>,
    next: u32,
}

static POOL: Mutex<Pool> = Mutex::new(Pool {
    free: Vec::new(),
    next: 1,
});

/// An identifier (never 0, so the all-zero handle is never valid) and the
/// generation to start at.
pub(crate) fn acquire() -> (u16, u16) {
    let mut pool = POOL.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
    if let Some(reused) = pool.free.pop() {
        return reused;
    }
    let id = pool.next;
    assert!(
        id <= u32::from(u16::MAX),
        "more than 65,535 workspaces are alive at once"
    );
    pool.next += 1;
    (id as u16, 0)
}

pub(crate) fn release(id: u16, next_generation: u16) {
    let mut pool = POOL.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
    pool.free.push((id, next_generation));
}
