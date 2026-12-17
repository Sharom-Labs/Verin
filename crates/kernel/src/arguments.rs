//! Argument lists during construction: up to eight handles inline, more on
//! the heap, so building a small call allocates only when its node is new.

use crate::Expr;

const INLINE: usize = 8;

pub(crate) enum Arguments {
    Inline { len: usize, items: [Expr; INLINE] },
    Heap(Vec<Expr>),
}

impl Arguments {
    pub(crate) fn with_capacity(capacity: usize) -> Arguments {
        if capacity <= INLINE {
            Arguments::Inline {
                len: 0,
                items: [Expr(0); INLINE],
            }
        } else {
            Arguments::Heap(Vec::with_capacity(capacity))
        }
    }

    #[inline]
    pub(crate) fn push(&mut self, e: Expr) {
        match self {
            Arguments::Inline { len, items } => {
                if *len < INLINE {
                    items[*len] = e;
                    *len += 1;
                } else {
                    let mut heap = Vec::with_capacity(2 * INLINE);
                    heap.extend_from_slice(items);
                    heap.push(e);
                    *self = Arguments::Heap(heap);
                }
            }
            Arguments::Heap(heap) => heap.push(e),
        }
    }

    pub(crate) fn extend_from_slice(&mut self, items: &[Expr]) {
        match self {
            Arguments::Inline { len, items: inline } if *len + items.len() <= INLINE => {
                inline[*len..*len + items.len()].copy_from_slice(items);
                *len += items.len();
            }
            Arguments::Inline { len, items: inline } => {
                let mut heap = Vec::with_capacity(2 * (*len + items.len()));
                heap.extend_from_slice(&inline[..*len]);
                heap.extend_from_slice(items);
                *self = Arguments::Heap(heap);
            }
            Arguments::Heap(heap) => heap.extend_from_slice(items),
        }
    }

    #[inline]
    pub(crate) fn as_slice(&self) -> &[Expr] {
        match self {
            Arguments::Inline { len, items } => &items[..*len],
            Arguments::Heap(heap) => heap,
        }
    }

    #[inline]
    pub(crate) fn as_mut_slice(&mut self) -> &mut [Expr] {
        match self {
            Arguments::Inline { len, items } => &mut items[..*len],
            Arguments::Heap(heap) => heap,
        }
    }

    pub(crate) fn len(&self) -> usize {
        self.as_slice().len()
    }

    pub(crate) fn into_boxed_slice(self) -> Box<[Expr]> {
        match self {
            Arguments::Inline { len, items } => items[..len].into(),
            Arguments::Heap(heap) => heap.into_boxed_slice(),
        }
    }
}
