//! Monomials as packed exponent vectors, and hash tables of them.
//!
//! The exponents are fields of equal width in 64-bit words, the most
//! significant for the order first, so that a comparison of monomials
//! compares integers. The top bit of a field stays clear: a product is a sum
//! of words that shows an overflow in these bits, and division and the least
//! common multiple need no loop over the variables (Monagan and Pearce,
//! "Polynomial division using dynamic arrays, heaps, and packed exponent
//! vectors", CASC 2007). The hash is linear in the words: that of a product
//! is the sum of the hashes.
//!
//! Outside, a monomial is a row `[d, e_1, ..., e_n]` with its total degree
//! first, as in [`sparse`](super::super::sparse).

use std::cmp::Ordering;

use crate::MonomialOrder;

/// An exponent does not fit its field.
#[derive(Debug, PartialEq, Eq)]
pub(super) struct Overflow;

/// The widths of an exponent's field, to be tried in this order.
pub(super) const FIELD_WIDTHS: [u32; 3] = [8, 16, 32];

#[derive(Clone, Debug)]
pub(super) struct Layout {
    pub(super) variables: usize,
    bits: u32,
    /// The number of words of a monomial.
    pub(super) words: usize,
    /// Whether the total degree decides first.
    pub(super) graded: bool,
    /// The number of each variable's field.
    fields: Vec<usize>,
    /// The bits of the fields that compare in reverse, in the first word and
    /// in the others.
    flip: (u64, u64),
    /// The top bit of each field.
    guard: u64,
    multipliers: Vec<u64>,
}

impl Layout {
    /// `bits` is one of [`FIELD_WIDTHS`].
    pub(super) fn new(variables: usize, bits: u32, order: MonomialOrder) -> Layout {
        let forward = || -> Vec<usize> { (0..variables).collect() };
        match order {
            MonomialOrder::Lexicographic => Layout::with(bits, false, forward(), (0, 0)),
            MonomialOrder::GradedLexicographic => Layout::with(bits, true, forward(), (0, 0)),
            MonomialOrder::GradedReverseLexicographic => {
                Layout::with(bits, true, (0..variables).rev().collect(), (!0, !0))
            }
        }
    }

    /// The layout for homogeneous polynomials with one more variable, the
    /// last one: of two monomials of the same degree that is the larger one
    /// whose part in the first `variables` variables is.
    pub(super) fn homogeneous(variables: usize, bits: u32, order: MonomialOrder) -> Layout {
        let new = variables;
        match order {
            MonomialOrder::Lexicographic => Layout::with(bits, true, (0..=new).collect(), (0, 0)),
            // The degree of that part decides, so the new variable in
            // reverse comes first.
            MonomialOrder::GradedLexicographic => {
                let fields = (1..=new).chain([0]).collect();
                Layout::with(bits, true, fields, (u64::MAX << (64 - bits), 0))
            }
            MonomialOrder::GradedReverseLexicographic => {
                Layout::with(bits, true, (0..=new).rev().collect(), (!0, !0))
            }
        }
    }

    fn with(bits: u32, graded: bool, fields: Vec<usize>, flip: (u64, u64)) -> Layout {
        let words = fields.len().div_ceil(64 / bits as usize).max(1);
        let mut seed = 0u64;
        let multipliers = (0..words)
            .map(|_| {
                // SplitMix64.
                seed = seed.wrapping_add(0x9e37_79b9_7f4a_7c15);
                let mut z = seed;
                z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
                z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
                (z ^ (z >> 31)) | 1
            })
            .collect();
        // A one in the lowest bit of each field.
        let ones = u64::MAX / (u64::MAX >> (64 - bits));
        Layout {
            variables: fields.len(),
            bits,
            words,
            graded,
            fields,
            flip,
            guard: ones << (bits - 1),
            multipliers,
        }
    }

    /// The word and the shift of a variable's field.
    fn place(&self, variable: usize) -> (usize, u32) {
        let field = self.fields[variable];
        let per_word = 64 / self.bits as usize;
        let shift = 64 - self.bits * (field % per_word + 1) as u32;
        (field / per_word, shift)
    }

    /// Append the words of the monomial `row`.
    pub(super) fn pack(&self, row: &[u32], words: &mut Vec<u64>) -> Result<(), Overflow> {
        let start = words.len();
        words.resize(start + self.words, 0);
        for (variable, &exponent) in row[1..].iter().enumerate() {
            if u64::from(exponent) >> (self.bits - 1) != 0 {
                return Err(Overflow);
            }
            let (word, shift) = self.place(variable);
            words[start + word] |= u64::from(exponent) << shift;
        }
        Ok(())
    }

    /// The row of a monomial. Its total degree has to fit, too.
    pub(super) fn unpack(&self, words: &[u64]) -> Result<Vec<u32>, Overflow> {
        let mut row = Vec::with_capacity(self.variables + 1);
        row.push(u32::try_from(self.degree(words)).map_err(|_| Overflow)?);
        for variable in 0..self.variables {
            let (word, shift) = self.place(variable);
            row.push(((words[word] >> shift) & (u64::MAX >> (64 - self.bits))) as u32);
        }
        Ok(row)
    }

    pub(super) fn degree(&self, words: &[u64]) -> u64 {
        let field = u64::MAX >> (64 - self.bits);
        let mut sum = 0;
        for &word in words {
            let mut rest = word;
            while rest != 0 {
                sum += rest & field;
                rest >>= self.bits;
            }
        }
        sum
    }

    fn hash(&self, words: &[u64]) -> u64 {
        words
            .iter()
            .zip(&self.multipliers)
            .fold(0, |hash: u64, (word, multiplier)| {
                hash.wrapping_add(word.wrapping_mul(*multiplier))
            })
    }

    /// Compare monomials given with their degrees.
    #[inline]
    pub(super) fn compare(&self, left: (u64, &[u64]), right: (u64, &[u64])) -> Ordering {
        if self.graded && left.0 != right.0 {
            return left.0.cmp(&right.0);
        }
        let mut flip = self.flip.0;
        for (a, b) in left.1.iter().zip(right.1) {
            if a != b {
                return (a ^ flip).cmp(&(b ^ flip));
            }
            flip = self.flip.1;
        }
        Ordering::Equal
    }

    #[inline(always)]
    pub(super) fn divides(&self, divisor: &[u64], monomial: &[u64]) -> bool {
        divisor
            .iter()
            .zip(monomial)
            .all(|(d, m)| ((m | self.guard) - d) & self.guard == self.guard)
    }

    /// Append the product of two monomials.
    pub(super) fn product(
        &self,
        left: &[u64],
        right: &[u64],
        words: &mut Vec<u64>,
    ) -> Result<(), Overflow> {
        let mut union = 0;
        for (a, b) in left.iter().zip(right) {
            // The guard bits are clear in both, so the sum fits the word.
            union |= a + b;
            words.push(a + b);
        }
        if union & self.guard != 0 {
            return Err(Overflow);
        }
        Ok(())
    }

    /// Append the least common multiple of two monomials.
    pub(super) fn least_common_multiple(&self, left: &[u64], right: &[u64], words: &mut Vec<u64>) {
        words.extend(left.iter().zip(right).map(|(&a, &b)| {
            let larger = ((a | self.guard) - b) & self.guard;
            // All bits of the fields where `a` has the larger exponent.
            let field = larger | (larger - (larger >> (self.bits - 1)));
            (a & field) | (b & !field)
        }));
    }
}

const EMPTY: u32 = u32::MAX;

/// A set of monomials, numbered in the order of insertion.
#[derive(Debug)]
pub(super) struct Table {
    words: Vec<u64>,
    degrees: Vec<u64>,
    hashes: Vec<u64>,
    /// Open addressing: the numbers of the monomials, by hash.
    slots: Vec<u32>,
    shift: u32,
}

impl Table {
    pub(super) fn new() -> Table {
        Table {
            words: Vec::new(),
            degrees: Vec::new(),
            hashes: Vec::new(),
            slots: vec![EMPTY; 64],
            shift: 64 - 6,
        }
    }

    pub(super) fn clear(&mut self) {
        self.words.clear();
        self.degrees.clear();
        self.hashes.clear();
        self.slots.fill(EMPTY);
    }

    pub(super) fn len(&self) -> usize {
        self.degrees.len()
    }

    #[inline(always)]
    pub(super) fn words(&self, layout: &Layout, number: u32) -> &[u64] {
        &self.words[number as usize * layout.words..][..layout.words]
    }

    #[inline(always)]
    pub(super) fn degree(&self, number: u32) -> u64 {
        self.degrees[number as usize]
    }

    pub(super) fn compare(&self, layout: &Layout, left: u32, right: u32) -> Ordering {
        layout.compare(
            (self.degree(left), self.words(layout, left)),
            (self.degree(right), self.words(layout, right)),
        )
    }

    fn grow(&mut self) {
        self.shift -= 1;
        self.slots.clear();
        self.slots.resize(1 << (64 - self.shift), EMPTY);
        let mask = self.slots.len() - 1;
        for (number, hash) in self.hashes.iter().enumerate() {
            let mut slot = (hash >> self.shift) as usize;
            while self.slots[slot] != EMPTY {
                slot = (slot + 1) & mask;
            }
            self.slots[slot] = number as u32;
        }
    }

    /// Insert the monomial whose words are `word(0)`, `word(1)`, ....
    #[inline(always)]
    fn insert_with(
        &mut self,
        size: usize,
        hash: u64,
        degree: impl FnOnce() -> u64,
        word: impl Fn(usize) -> u64,
    ) -> u32 {
        if 2 * self.len() >= self.slots.len() {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let mut slot = (hash >> self.shift) as usize;
        loop {
            let number = self.slots[slot];
            if number == EMPTY {
                break;
            }
            if self.hashes[number as usize] == hash {
                let known = &self.words[number as usize * size..][..size];
                if known.iter().enumerate().all(|(k, w)| *w == word(k)) {
                    return number;
                }
            }
            slot = (slot + 1) & mask;
        }
        let number = self.len() as u32;
        assert!(number < EMPTY, "a table has fewer than 2^32 - 1 monomials");
        self.slots[slot] = number;
        self.words.extend((0..size).map(word));
        self.degrees.push(degree());
        self.hashes.push(hash);
        number
    }

    pub(super) fn insert(&mut self, layout: &Layout, words: &[u64]) -> u32 {
        self.insert_with(
            layout.words,
            layout.hash(words),
            || layout.degree(words),
            |k| words[k],
        )
    }

    /// Insert the products of `factor` and of the monomials `numbers` of
    /// `other`, and append their numbers to `products`.
    pub(super) fn insert_products(
        &mut self,
        layout: &Layout,
        factor: &[u64],
        other: &Table,
        numbers: &[u32],
        products: &mut Vec<u32>,
    ) -> Result<(), Overflow> {
        let size = layout.words;
        let factor = &factor[..size];
        let (hash, degree) = (layout.hash(factor), layout.degree(factor));
        // The guard bits are clear in both, so no sum of words overflows.
        let mut union = 0;
        products.reserve(numbers.len());
        for &number in numbers {
            let words = other.words(layout, number);
            for (w, f) in words.iter().zip(factor) {
                union |= w + f;
            }
            products.push(self.insert_with(
                size,
                hash.wrapping_add(other.hashes[number as usize]),
                || degree + other.degree(number),
                |k| words[k] + factor[k],
            ));
        }
        if union & layout.guard != 0 {
            return Err(Overflow);
        }
        Ok(())
    }
}
