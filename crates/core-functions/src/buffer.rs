//! A list that keeps its first few items on the stack: the rules build
//! many short lists, and a heap allocation costs more than the rest of a
//! typical rule.

/// Items live in `inline[..len]` while `len <= N`, and all in `heap` after.
pub struct Buffer<T: Copy, const N: usize> {
    len: usize,
    inline: [T; N],
    heap: Vec<T>,
}

impl<T: Copy, const N: usize> Buffer<T, N> {
    /// An empty buffer; `filler` only initializes the unused slots.
    pub fn new(filler: T) -> Self {
        Buffer {
            len: 0,
            inline: [filler; N],
            heap: Vec::new(),
        }
    }

    pub fn push(&mut self, item: T) {
        if self.len < N {
            self.inline[self.len] = item;
        } else {
            if self.len == N {
                self.heap.reserve(2 * N);
                self.heap.extend_from_slice(&self.inline);
            }
            self.heap.push(item);
        }
        self.len += 1;
    }

    pub fn extend_from_slice(&mut self, items: &[T]) {
        for &item in items {
            self.push(item);
        }
    }

    pub fn pop(&mut self) -> Option<T> {
        if self.len > N {
            let item = self.heap.pop();
            self.len -= 1;
            if self.len == N {
                self.inline.copy_from_slice(&self.heap);
                self.heap.clear();
            }
            item
        } else if self.len == 0 {
            None
        } else {
            self.len -= 1;
            Some(self.inline[self.len])
        }
    }

    pub fn as_slice(&self) -> &[T] {
        if self.len > N {
            &self.heap
        } else {
            &self.inline[..self.len]
        }
    }

    pub fn as_mut_slice(&mut self) -> &mut [T] {
        if self.len > N {
            &mut self.heap
        } else {
            &mut self.inline[..self.len]
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }
}
