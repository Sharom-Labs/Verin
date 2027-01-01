//! The critical pairs, and the criteria of Gebauer and Möller ("On an
//! installation of Buchberger's algorithm", J. Symbolic Computation 6, 1988)
//! for those that need no reduction.

use std::cmp::Ordering;

use super::monomials::{Layout, Table};

#[derive(Clone, Copy, Debug)]
pub(super) struct Pair {
    pub(super) first: u32,
    pub(super) second: u32,
    /// The least common multiple of the leading monomials, in
    /// [`Pairs::multiples`].
    pub(super) multiple: u32,
}

pub(super) struct Pairs {
    pub(super) multiples: Table,
    waiting: Vec<Pair>,
}

/// What the pairs need of a polynomial: its leading monomial.
#[derive(Clone, Debug)]
pub(super) struct Lead {
    pub(super) words: Vec<u64>,
    pub(super) degree: u64,
}

impl Lead {
    pub(super) fn view(&self) -> (u64, &[u64]) {
        (self.degree, &self.words)
    }
}

/// Which of two pairs with these least common multiples is reduced first
/// (the normal strategy). In a graded order those of the least degree are
/// reduced together. In the lexicographic order that would take far too many
/// pairs at a time: there it is the pairs with the least multiple.
pub(super) fn compare_turn(layout: &Layout, left: (u64, &[u64]), right: (u64, &[u64])) -> Ordering {
    if layout.graded {
        left.0.cmp(&right.0)
    } else {
        layout.compare(left, right)
    }
}

struct Candidate {
    pair: Pair,
    degree: u64,
    coprime: bool,
}

impl Pairs {
    pub(super) fn new() -> Pairs {
        Pairs {
            multiples: Table::new(),
            waiting: Vec::new(),
        }
    }

    pub(super) fn len(&self) -> usize {
        self.waiting.len()
    }

    /// Add the pairs of the polynomial `new` with the `active` ones, and
    /// drop the pairs that it makes redundant.
    pub(super) fn update(&mut self, layout: &Layout, leads: &[Lead], active: &[u32], new: u32) {
        let lead = &leads[new as usize];
        let multiples = &mut self.multiples;
        let mut scratch = Vec::with_capacity(layout.words);
        let mut candidates: Vec<Candidate> = Vec::with_capacity(active.len());
        for &first in active {
            let other = &leads[first as usize];
            scratch.clear();
            layout.least_common_multiple(&other.words, &lead.words, &mut scratch);
            let multiple = multiples.insert(layout, &scratch);
            let degree = multiples.degree(multiple);
            candidates.push(Candidate {
                pair: Pair {
                    first,
                    second: new,
                    multiple,
                },
                degree,
                coprime: degree == other.degree + lead.degree,
            });
        }
        self.waiting.retain(|pair| {
            let words = multiples.words(layout, pair.multiple);
            let mut same = |number: u32| {
                scratch.clear();
                layout.least_common_multiple(
                    &leads[number as usize].words,
                    &lead.words,
                    &mut scratch,
                );
                scratch == words
            };
            !layout.divides(&lead.words, words) || same(pair.first) || same(pair.second)
        });
        // A pair is redundant if the multiple of another one divides its
        // own. Of those with the same multiple one remains, and none if the
        // leading monomials of one are coprime.
        candidates.sort_by_key(|c| (c.degree, c.pair.multiple, !c.coprime, c.pair.first));
        let mut kept: Vec<u64> = Vec::new();
        for candidate in candidates {
            let words = multiples.words(layout, candidate.pair.multiple);
            if kept
                .chunks_exact(layout.words)
                .any(|other| layout.divides(other, words))
            {
                continue;
            }
            kept.extend_from_slice(words);
            if !candidate.coprime {
                self.waiting.push(candidate.pair);
            }
        }
    }

    fn multiple(&self, layout: &Layout, pair: &Pair) -> (u64, &[u64]) {
        (
            self.multiples.degree(pair.multiple),
            self.multiples.words(layout, pair.multiple),
        )
    }

    /// The least common multiple of a pair whose turn it is.
    pub(super) fn next(&self, layout: &Layout) -> Option<Lead> {
        let multiples = self.waiting.iter().map(|pair| self.multiple(layout, pair));
        let (degree, words) = multiples.min_by(|a, b| compare_turn(layout, *a, *b))?;
        Some(Lead {
            words: words.to_vec(),
            degree,
        })
    }

    /// Remove the pairs whose turn comes with `turn`, those with the same
    /// least common multiple together.
    pub(super) fn take(&mut self, layout: &Layout, turn: &Lead) -> Vec<Pair> {
        let (mut taken, waiting): (Vec<Pair>, Vec<Pair>) = self.waiting.iter().partition(|pair| {
            compare_turn(layout, self.multiple(layout, pair), turn.view()).is_eq()
        });
        self.waiting = waiting;
        taken.sort_by_key(|pair| (pair.multiple, pair.first, pair.second));
        taken
    }
}
