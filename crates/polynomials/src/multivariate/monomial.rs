//! Monomials and monomial orders.

use std::cmp::Ordering;

use crate::PolynomialError;

/// A total order on monomials compatible with multiplication.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MonomialOrder {
    /// Compare exponents of the first variable, then the second, ...
    Lexicographic,
    /// Compare total degree; ties are broken lexicographically.
    GradedLexicographic,
    /// Compare total degree; ties go to the monomial with the smaller
    /// exponent in the last variable where they differ.
    GradedReverseLexicographic,
}

/// Monomials with at most this many variables keep their exponents inline
/// (no allocation); larger ones use a vector.
const INLINE: usize = 7;

/// A product of powers of the variables `x_0, x_1, ...`, as its exponent
/// vector. The number of exponents is the number of variables.
#[derive(Clone)]
pub struct Monomial {
    exponents: Exponents,
}

/// The exponent vector: inline exactly when it has at most [`INLINE`]
/// entries, so equal monomials have the same representation.
#[derive(Clone)]
enum Exponents {
    Inline { length: u8, values: [u32; INLINE] },
    Heap(Vec<u32>),
}

impl PartialEq for Monomial {
    fn eq(&self, other: &Monomial) -> bool {
        self.exponents() == other.exponents()
    }
}

impl Eq for Monomial {}

impl std::hash::Hash for Monomial {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.exponents().hash(state);
    }
}

impl std::fmt::Debug for Monomial {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Monomial")
            .field("exponents", &self.exponents())
            .finish()
    }
}

impl Monomial {
    pub fn new(exponents: Vec<u32>) -> Monomial {
        if exponents.len() <= INLINE {
            return Monomial::from_slice(&exponents);
        }
        Monomial {
            exponents: Exponents::Heap(exponents),
        }
    }

    /// The monomial with these exponents.
    pub fn from_slice(exponents: &[u32]) -> Monomial {
        if exponents.len() > INLINE {
            return Monomial {
                exponents: Exponents::Heap(exponents.to_vec()),
            };
        }
        let mut values = [0; INLINE];
        values[..exponents.len()].copy_from_slice(exponents);
        Monomial {
            exponents: Exponents::Inline {
                length: exponents.len() as u8,
                values,
            },
        }
    }

    /// The monomial 1 in `variable_count` variables.
    pub fn one(variable_count: usize) -> Monomial {
        Monomial::zeros(variable_count)
    }

    fn zeros(variable_count: usize) -> Monomial {
        if variable_count > INLINE {
            return Monomial {
                exponents: Exponents::Heap(vec![0; variable_count]),
            };
        }
        Monomial {
            exponents: Exponents::Inline {
                length: variable_count as u8,
                values: [0; INLINE],
            },
        }
    }

    /// `x_index` in `variable_count` variables, or `None` when `index` is
    /// out of range.
    pub fn variable(variable_count: usize, index: usize) -> Option<Monomial> {
        if index >= variable_count {
            return None;
        }
        let mut monomial = Monomial::zeros(variable_count);
        monomial.exponents_mut()[index] = 1;
        Some(monomial)
    }

    /// The same monomial with the exponent of `x_index` replaced.
    pub fn with_exponent(&self, index: usize, exponent: u32) -> Monomial {
        let mut monomial = self.clone();
        monomial.exponents_mut()[index] = exponent;
        monomial
    }

    pub fn exponents(&self) -> &[u32] {
        match &self.exponents {
            Exponents::Inline { length, values } => &values[..*length as usize],
            Exponents::Heap(values) => values,
        }
    }

    fn exponents_mut(&mut self) -> &mut [u32] {
        match &mut self.exponents {
            Exponents::Inline { length, values } => &mut values[..*length as usize],
            Exponents::Heap(values) => values,
        }
    }

    pub fn variable_count(&self) -> usize {
        self.exponents().len()
    }

    /// The sum of the exponents.
    pub fn total_degree(&self) -> u64 {
        let exponents = self.exponents();
        let mut total: u64 = 0;
        let mut index = 0;
        while index < exponents.len() {
            total += exponents[index] as u64;
            index += 1;
        }
        total
    }

    /// The product; exponents beyond `u32` are an error. Both must have the
    /// same number of variables.
    pub fn multiply(&self, other: &Monomial) -> Result<Monomial, PolynomialError> {
        let (left, right) = (self.exponents(), other.exponents());
        if left.len() != right.len() {
            return Err(PolynomialError::DifferentRings);
        }
        let mut product = Monomial::zeros(left.len());
        let exponents = product.exponents_mut();
        let mut index = 0;
        while index < left.len() {
            match left[index].checked_add(right[index]) {
                Some(sum) => exponents[index] = sum,
                None => return Err(PolynomialError::ExponentOverflow),
            }
            index += 1;
        }
        Ok(product)
    }

    /// Whether `self` divides `other` (same number of variables, each
    /// exponent at most the other's).
    pub fn divides(&self, other: &Monomial) -> bool {
        let (left, right) = (self.exponents(), other.exponents());
        if left.len() != right.len() {
            return false;
        }
        let mut index = 0;
        while index < left.len() {
            if left[index] > right[index] {
                return false;
            }
            index += 1;
        }
        true
    }

    /// `self / divisor`, or `None` when `divisor` does not divide `self`.
    pub fn divide(&self, divisor: &Monomial) -> Option<Monomial> {
        if !divisor.divides(self) {
            return None;
        }
        let (left, right) = (self.exponents(), divisor.exponents());
        let mut quotient = Monomial::zeros(left.len());
        let exponents = quotient.exponents_mut();
        let mut index = 0;
        while index < left.len() {
            exponents[index] = left[index] - right[index];
            index += 1;
        }
        Some(quotient)
    }

    /// Compares two monomials with the same number of variables.
    pub fn compare(&self, other: &Monomial, order: MonomialOrder) -> Ordering {
        match order {
            MonomialOrder::Lexicographic => {
                compare_lexicographic(self.exponents(), other.exponents())
            }
            MonomialOrder::GradedLexicographic => {
                let left = self.total_degree();
                let right = other.total_degree();
                if left < right {
                    return Ordering::Less;
                }
                if left > right {
                    return Ordering::Greater;
                }
                compare_lexicographic(self.exponents(), other.exponents())
            }
            MonomialOrder::GradedReverseLexicographic => {
                let left = self.total_degree();
                let right = other.total_degree();
                if left < right {
                    return Ordering::Less;
                }
                if left > right {
                    return Ordering::Greater;
                }
                // Reverse lexicographic: from the last variable, the smaller
                // exponent wins.
                let (left, right) = (self.exponents(), other.exponents());
                let mut result = Ordering::Equal;
                let mut index = left.len().min(right.len());
                while index > 0 && matches!(result, Ordering::Equal) {
                    index -= 1;
                    let a = left[index];
                    let b = right[index];
                    if a < b {
                        result = Ordering::Greater;
                    } else if a > b {
                        result = Ordering::Less;
                    }
                }
                result
            }
        }
    }
}

fn compare_lexicographic(left: &[u32], right: &[u32]) -> Ordering {
    let mut index = 0;
    while index < left.len() && index < right.len() {
        if left[index] < right[index] {
            return Ordering::Less;
        }
        if left[index] > right[index] {
            return Ordering::Greater;
        }
        index += 1;
    }
    left.len().cmp(&right.len())
}
