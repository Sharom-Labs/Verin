//! Arithmetic in `GF(p)[z]/(m)` for a polynomial `m` of small degree, with
//! delayed reduction.
//!
//! This ring is a field only if `m` is irreducible modulo `p`. F4 needs less:
//! every element that it divides by has to have an inverse. An element with
//! none ends the computation ([`Field::inverse`]), and the caller takes the
//! next prime. If all of them have one, the computation is also a right one
//! over each field that the ring maps onto: what is 0 in the ring is 0 there,
//! and the leading coefficients, which are 1, stay.

use verin_number_theory::Modulus;

use super::field::{Field, HalfWord};

/// Residue polynomials in `z` of degree below `degree`, which is at most `N`,
/// the constant first and filled up with zeros.
#[derive(Clone, Copy)]
pub(super) struct Extension<const N: usize> {
    field: HalfWord,
    modulus: Modulus,
    degree: usize,
    /// `-z^degree` modulo the monic `m`.
    tail: [u32; N],
}

/// The coefficients of a product before it is reduced by `m`, each of them
/// an accumulator of [`HalfWord`]: those below `z^N` and the others.
#[derive(Clone, Copy)]
pub(super) struct Products<const N: usize> {
    low: [u64; N],
    high: [u64; N],
}

impl<const N: usize> Default for Products<N> {
    fn default() -> Self {
        Products {
            low: [0; N],
            high: [0; N],
        }
    }
}

impl<const N: usize> Products<N> {
    #[inline(always)]
    fn slot(&mut self, power: usize) -> &mut u64 {
        match power.checked_sub(N) {
            None => &mut self.low[power],
            Some(above) => &mut self.high[above],
        }
    }
}

impl<const N: usize> Extension<N> {
    /// The ring modulo a polynomial given by its residues, the constant
    /// first. `None` if the last one is 0, or if the degree is 0 or more than
    /// `N`.
    pub(super) fn new(modulus: Modulus, defining: &[u32]) -> Option<Extension<N>> {
        let field = HalfWord::new(modulus);
        let (&lead, rest) = defining.split_last()?;
        if rest.is_empty() || rest.len() > N {
            return None;
        }
        let scale = field.inverse(lead)?;
        let mut tail = [0; N];
        for (slot, &coefficient) in tail.iter_mut().zip(rest) {
            *slot = field.multiply(coefficient, scale);
        }
        Some(Extension {
            field,
            modulus,
            degree: rest.len(),
            tail,
        })
    }

    fn negate(self, value: [u32; N]) -> [u32; N] {
        value.map(|residue| self.modulus.negate(u64::from(residue)) as u32)
    }
}

impl<const N: usize> Field for Extension<N> {
    type Coefficient = [u32; N];
    type Accumulator = Products<N>;

    // The products of a multiplication, about.
    const LANES: usize = N * N / 2 + 1;

    fn element(self, residue: u64) -> [u32; N] {
        let mut value = [0; N];
        value[0] = residue as u32;
        value
    }

    #[inline(always)]
    fn load(self, coefficient: [u32; N]) -> Products<N> {
        Products {
            low: coefficient.map(u64::from),
            high: [0; N],
        }
    }

    #[inline]
    fn subtract_product(
        self,
        mut accumulator: Products<N>,
        factor: [u32; N],
        coefficient: [u32; N],
    ) -> Products<N> {
        for (i, &left) in factor[..self.degree].iter().enumerate() {
            if left == 0 {
                continue;
            }
            for (j, &right) in coefficient[..self.degree].iter().enumerate() {
                let slot = accumulator.slot(i + j);
                *slot = self.field.subtract_product(*slot, left, right);
            }
        }
        accumulator
    }

    #[inline]
    fn reduce(self, mut accumulator: Products<N>) -> Option<[u32; N]> {
        if accumulator.low == [0; N] && accumulator.high == [0; N] {
            return None;
        }
        // `z^(degree + k)` is `-tail * z^k`.
        for power in (self.degree..2 * self.degree - 1).rev() {
            let Some(factor) = self.field.reduce(*accumulator.slot(power)) else {
                continue;
            };
            for (index, &coefficient) in self.tail[..self.degree].iter().enumerate() {
                let slot = accumulator.slot(power - self.degree + index);
                *slot = self.field.subtract_product(*slot, factor, coefficient);
            }
        }
        let mut value = [0; N];
        for (power, slot) in value[..self.degree].iter_mut().enumerate() {
            *slot = self.field.reduce(*accumulator.slot(power)).unwrap_or(0);
        }
        (value != [0; N]).then_some(value)
    }

    fn multiply(self, left: [u32; N], right: [u32; N]) -> [u32; N] {
        let product = self.subtract_product(Products::default(), self.negate(left), right);
        self.reduce(product).unwrap_or([0; N])
    }

    /// By elimination in the matrix of the multiplication by `value`.
    fn inverse(self, value: [u32; N]) -> Option<[u32; N]> {
        let (field, degree) = (self.field, self.degree);
        // Row `k` has the coordinates of `value * z^k`, and then those of
        // the factor.
        let mut rows = [([0u32; N], [0u32; N]); N];
        let mut multiple = value;
        let mut variable = [0; N];
        if degree > 1 {
            variable[1] = 1;
        }
        for (power, row) in rows[..degree].iter_mut().enumerate() {
            row.0 = multiple;
            row.1[power] = 1;
            if power + 1 < degree {
                multiple = self.multiply(multiple, variable);
            }
        }
        let subtract = |row: &mut [u32; N], factor: u32, other: &[u32; N]| {
            for (slot, &entry) in row.iter_mut().zip(other) {
                let difference = field.subtract_product(field.load(*slot), factor, entry);
                *slot = field.reduce(difference).unwrap_or(0);
            }
        };
        for column in 0..degree {
            let found = (column..degree).find(|&row| rows[row].0[column] != 0)?;
            rows.swap(column, found);
            let scale = field.inverse(rows[column].0[column])?;
            let pivot = (
                rows[column].0.map(|entry| field.multiply(entry, scale)),
                rows[column].1.map(|entry| field.multiply(entry, scale)),
            );
            rows[column] = pivot;
            for (index, row) in rows[..degree].iter_mut().enumerate() {
                let factor = row.0[column];
                if index != column && factor != 0 {
                    subtract(&mut row.0, factor, &pivot.0);
                    subtract(&mut row.1, factor, &pivot.1);
                }
            }
        }
        // The first row is the one whose product is 1.
        Some(rows[0].1)
    }
}
