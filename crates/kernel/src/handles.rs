//! Short lists of handles (a call's arguments, a value's guards) during
//! construction: up to eight inline, more on the heap, so building a small
//! call allocates only when its node is new.

use crate::Expr;

const INLINE: usize = 8;

#[derive(Clone)]
pub(crate) enum Handles {
    Inline { len: usize, items: [Expr; INLINE] },
    Heap(Vec<Expr>),
}

impl Handles {
    pub(crate) fn with_capacity(capacity: usize) -> Handles {
        if capacity <= INLINE {
            Handles::Inline {
                len: 0,
                items: [Expr(0); INLINE],
            }
        } else {
            Handles::Heap(Vec::with_capacity(capacity))
        }
    }

    /// Makes room for `capacity` handles in an empty list.
    pub(crate) fn reserve(&mut self, capacity: usize) {
        if capacity > INLINE {
            *self = Handles::with_capacity(capacity);
        }
    }

    #[inline]
    pub(crate) fn push(&mut self, e: Expr) {
        match self {
            Handles::Inline { len, items } => {
                if *len < INLINE {
                    items[*len] = e;
                    *len += 1;
                } else {
                    let mut heap = Vec::with_capacity(2 * INLINE);
                    heap.extend_from_slice(items);
                    heap.push(e);
                    *self = Handles::Heap(heap);
                }
            }
            Handles::Heap(heap) => heap.push(e),
        }
    }

    pub(crate) fn extend_from_slice(&mut self, items: &[Expr]) {
        match self {
            Handles::Inline { len, items: inline } if *len + items.len() <= INLINE => {
                inline[*len..*len + items.len()].copy_from_slice(items);
                *len += items.len();
            }
            Handles::Inline { len, items: inline } => {
                let mut heap = Vec::with_capacity(2 * (*len + items.len()));
                heap.extend_from_slice(&inline[..*len]);
                heap.extend_from_slice(items);
                *self = Handles::Heap(heap);
            }
            Handles::Heap(heap) => heap.extend_from_slice(items),
        }
    }

    #[inline]
    pub(crate) fn as_slice(&self) -> &[Expr] {
        match self {
            Handles::Inline { len, items } => &items[..*len],
            Handles::Heap(heap) => heap,
        }
    }

    #[inline]
    pub(crate) fn as_mut_slice(&mut self) -> &mut [Expr] {
        match self {
            Handles::Inline { len, items } => &mut items[..*len],
            Handles::Heap(heap) => heap,
        }
    }

    pub(crate) fn len(&self) -> usize {
        self.as_slice().len()
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub(crate) fn truncate(&mut self, new_len: usize) {
        match self {
            Handles::Inline { len, .. } => *len = (*len).min(new_len),
            Handles::Heap(heap) => heap.truncate(new_len),
        }
    }

    pub(crate) fn into_boxed_slice(self) -> Box<[Expr]> {
        match self {
            Handles::Inline { len, items } => items[..len].into(),
            Handles::Heap(heap) => heap.into_boxed_slice(),
        }
    }
}
