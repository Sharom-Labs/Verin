//! Monomials and monomial orders.

use std::cmp::Ordering;

use crate::PolynomialError;

/// A total order on monomials compatible with multiplication.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MonomialOrder {
    /// Compare exponents of the first variable, then the second, ...
    Lexicographic,
    /// Compare total degree; ties go to the monomial with the smaller
    /// exponent in the last variable where they differ.
    GradedReverseLexicographic,
}

/// A product of powers of the variables `x_0, x_1, ...`, as its exponent
/// vector. The number of exponents is the number of variables.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Monomial {
    exponents: Vec<u32>,
}

impl Monomial {
    pub fn new(exponents: Vec<u32>) -> Monomial {
        Monomial { exponents }
    }

    /// The monomial 1 in `variable_count` variables.
    pub fn one(variable_count: usize) -> Monomial {
        Monomial {
            exponents: vec![0; variable_count],
        }
    }

    /// `x_index` in `variable_count` variables, or `None` when `index` is
    /// out of range.
    pub fn variable(variable_count: usize, index: usize) -> Option<Monomial> {
        if index >= variable_count {
            return None;
        }
        let mut exponents = vec![0; variable_count];
        exponents[index] = 1;
        Some(Monomial { exponents })
    }

    pub fn exponents(&self) -> &[u32] {
        &self.exponents
    }

    pub fn variable_count(&self) -> usize {
        self.exponents.len()
    }

    /// The sum of the exponents.
    pub fn total_degree(&self) -> u64 {
        let mut total: u64 = 0;
        let mut index = 0;
        while index < self.exponents.len() {
            total += self.exponents[index] as u64;
            index += 1;
        }
        total
    }

    /// The product; exponents beyond `u32` are an error. Both must have the
    /// same number of variables.
    pub fn multiply(&self, other: &Monomial) -> Result<Monomial, PolynomialError> {
        if self.exponents.len() != other.exponents.len() {
            return Err(PolynomialError::DifferentRings);
        }
        let mut exponents = Vec::with_capacity(self.exponents.len());
        let mut index = 0;
        while index < self.exponents.len() {
            match self.exponents[index].checked_add(other.exponents[index]) {
                Some(sum) => exponents.push(sum),
                None => return Err(PolynomialError::ExponentOverflow),
            }
            index += 1;
        }
        Ok(Monomial { exponents })
    }

    /// Whether `self` divides `other` (same number of variables, each
    /// exponent at most the other's).
    pub fn divides(&self, other: &Monomial) -> bool {
        if self.exponents.len() != other.exponents.len() {
            return false;
        }
        let mut index = 0;
        while index < self.exponents.len() {
            if self.exponents[index] > other.exponents[index] {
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
        let mut exponents = Vec::with_capacity(self.exponents.len());
        let mut index = 0;
        while index < self.exponents.len() {
            exponents.push(self.exponents[index] - divisor.exponents[index]);
            index += 1;
        }
        Some(Monomial { exponents })
    }

    /// Compares two monomials with the same number of variables.
    pub fn compare(&self, other: &Monomial, order: MonomialOrder) -> Ordering {
        match order {
            MonomialOrder::Lexicographic => {
                compare_lexicographic(&self.exponents, &other.exponents)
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
                let mut result = Ordering::Equal;
                let mut index = self.exponents.len().min(other.exponents.len());
                while index > 0 && result == Ordering::Equal {
                    index -= 1;
                    let a = self.exponents[index];
                    let b = other.exponents[index];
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
