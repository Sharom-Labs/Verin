use std::sync::OnceLock;
use std::sync::atomic::{AtomicU32, Ordering};

/// The first chunk holds `2^FIRST_CHUNK_BITS` entries; each later chunk
/// doubles. 27 chunks cover every 32-bit index.
const FIRST_CHUNK_BITS: u32 = 6;
const CHUNKS: usize = 27;

/// A concurrent append-only vector with stable addresses, in safe Rust.
///
/// Entries live in chunks of doubling size that are allocated on first use
/// and never move, so `get` can hand out references for as long as the arena
/// lives while other threads keep pushing. Each index is claimed with one
/// atomic increment and written exactly once.
pub(crate) struct Arena<T> {
    chunks: [OnceLock<Box<[OnceLock<T>]>>; CHUNKS],
    next: AtomicU32,
}

/// Which chunk holds `index`, and where in it.
#[inline]
fn locate(index: u32) -> (usize, usize) {
    let shifted = u64::from(index) + (1 << FIRST_CHUNK_BITS);
    let bits = 63 - shifted.leading_zeros();
    let chunk = (bits - FIRST_CHUNK_BITS) as usize;
    let offset = (shifted - (1u64 << bits)) as usize;
    (chunk, offset)
}

fn chunk_len(chunk: usize) -> usize {
    1usize << (chunk as u32 + FIRST_CHUNK_BITS)
}

/// The arena is full (more than four billion entries).
#[derive(Debug)]
pub(crate) struct ArenaFull;

impl<T> Arena<T> {
    pub(crate) fn new() -> Arena<T> {
        Arena {
            chunks: [const { OnceLock::new() }; CHUNKS],
            next: AtomicU32::new(0),
        }
    }

    /// Appends `value` and returns its index and the bytes of any chunk this
    /// push allocated.
    pub(crate) fn push(&self, value: T) -> Result<(u32, u64), ArenaFull> {
        let index = self.next.fetch_add(1, Ordering::Relaxed);
        if index == u32::MAX {
            // Keep the counter pinned so it never wraps to reused indices.
            self.next.store(u32::MAX, Ordering::Relaxed);
            return Err(ArenaFull);
        }
        let (chunk, offset) = locate(index);
        let mut allocated = 0u64;
        let slots = self.chunks[chunk].get_or_init(|| {
            let len = chunk_len(chunk);
            allocated = (len * std::mem::size_of::<OnceLock<T>>()) as u64;
            (0..len).map(|_| OnceLock::new()).collect()
        });
        if slots[offset].set(value).is_err() {
            unreachable!("arena index {index} claimed twice");
        }
        Ok((index, allocated))
    }

    /// The entry at `index`, if it has been written.
    #[inline]
    pub(crate) fn get(&self, index: u32) -> Option<&T> {
        let (chunk, offset) = locate(index);
        self.chunks[chunk].get()?.get(offset)?.get()
    }
}
