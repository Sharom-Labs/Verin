use std::sync::OnceLock;
use std::sync::atomic::{AtomicU32, Ordering};

/// The first chunk holds `2^FIRST_CHUNK_BITS` entries; each later chunk
/// doubles. 27 chunks cover every 32-bit index.
const FIRST_CHUNK_BITS: u32 = 6;
const CHUNKS: usize = 27;

/// Sparse stores split just the first 64 slots into 1, 1, 2, 4, 8, 16, 32.
/// Once past that prefix the capacities and growth points are identical.
pub(super) const SPARSE: usize = CHUNKS + FIRST_CHUNK_BITS as usize;

/// A concurrent append-only vector with stable addresses, in safe Rust.
///
/// Entries live in chunks of doubling size that are allocated on first use
/// and never move, so `get` can hand out references for as long as the arena
/// lives while other threads keep pushing. Each index is claimed with one
/// atomic increment and written exactly once.
pub(crate) struct Arena<T, const N: usize = CHUNKS> {
    chunks: [OnceLock<Box<[OnceLock<T>]>>; N],
    next: AtomicU32,
}

/// Which chunk holds `index`, and where in it.
#[inline]
fn locate<const N: usize>(index: u32) -> (usize, usize) {
    if N == SPARSE && index < (1 << FIRST_CHUNK_BITS) {
        if index == 0 {
            return (0, 0);
        }
        let bit = index.ilog2();
        return (bit as usize + 1, (index - (1 << bit)) as usize);
    }
    let shifted = u64::from(index) + (1 << FIRST_CHUNK_BITS);
    let bits = 63 - shifted.leading_zeros();
    let chunk = (bits - FIRST_CHUNK_BITS) as usize;
    let offset = (shifted - (1u64 << bits)) as usize;
    (chunk + (N - CHUNKS), offset)
}

fn chunk_len<const N: usize>(chunk: usize) -> usize {
    if N == SPARSE && chunk <= FIRST_CHUNK_BITS as usize {
        return 1 << chunk.saturating_sub(1);
    }
    1usize << (chunk - (N - CHUNKS) + FIRST_CHUNK_BITS as usize)
}

/// The arena is full (more than four billion entries).
#[derive(Debug)]
pub(crate) struct ArenaFull;

impl<T, const N: usize> Arena<T, N> {
    pub(crate) fn new() -> Self {
        const { assert!(N == CHUNKS || N == SPARSE) }
        Arena {
            chunks: [const { OnceLock::new() }; N],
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
        let (chunk, offset) = locate::<N>(index);
        let mut allocated = 0u64;
        let slots = self.chunks[chunk].get_or_init(|| {
            let len = chunk_len::<N>(chunk);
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
        let (chunk, offset) = locate::<N>(index);
        self.chunks[chunk].get()?.get(offset)?.get()
    }
}
