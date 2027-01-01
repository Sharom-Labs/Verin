//! Elements of a tower: polynomials in the sums, and in the products and
//! their inverses, over the rational functions.

use std::collections::BTreeMap;

use verin_kernel::Error;

use crate::field::{Field, Fraction, FunctionField};

/// A monomial: exponents of the products, whether the sign is a factor,
/// and exponents of the sums. No exponent list ends with a zero, so that a
/// monomial is the same in a larger tower.
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub struct Key {
    pub sums: Vec<u32>,
    pub products: Vec<i32>,
    pub sign: bool,
}

impl Key {
    fn multiply(&self, other: &Key) -> Result<Key, Error> {
        let too_large = || crate::internal("an exponent is too large");
        let mut sums = vec![0u32; self.sums.len().max(other.sums.len())];
        for list in [&self.sums, &other.sums] {
            for (slot, exponent) in sums.iter_mut().zip(list) {
                *slot = slot.checked_add(*exponent).ok_or_else(too_large)?;
            }
        }
        let mut products = vec![0i32; self.products.len().max(other.products.len())];
        for list in [&self.products, &other.products] {
            for (slot, exponent) in products.iter_mut().zip(list) {
                *slot = slot.checked_add(*exponent).ok_or_else(too_large)?;
            }
        }
        while products.last() == Some(&0) {
            products.pop();
        }
        Ok(Key {
            sums,
            products,
            sign: self.sign != other.sign,
        })
    }

    pub(super) fn without_sums(&self) -> Key {
        Key {
            sums: Vec::new(),
            products: self.products.clone(),
            sign: self.sign,
        }
    }

    /// The exponent of the sum `index`, and the key without it, for a key
    /// with no later sum.
    fn split(&self, index: usize) -> (u32, Key) {
        let mut key = self.clone();
        let exponent = key.sums.get(index).copied().unwrap_or(0);
        key.sums.truncate(index);
        while key.sums.last() == Some(&0) {
            key.sums.pop();
        }
        (exponent, key)
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Element<E> {
    /// No coefficient is zero.
    terms: BTreeMap<Key, Fraction<E>>,
}

impl<E: Clone + PartialEq + std::fmt::Debug> Element<E> {
    pub fn zero() -> Self {
        Element {
            terms: BTreeMap::new(),
        }
    }

    pub(super) fn new<K: Field<Element = E>>(
        f: &FunctionField<'_, K>,
        key: Key,
        value: Fraction<E>,
    ) -> Self {
        let mut terms = BTreeMap::new();
        if !f.is_zero(&value) {
            terms.insert(key, value);
        }
        Element { terms }
    }

    pub fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    pub fn terms(&self) -> impl Iterator<Item = (&Key, &Fraction<E>)> {
        self.terms.iter()
    }

    /// Each term as an element of its own.
    pub fn single_terms(&self) -> Vec<Self> {
        self.terms
            .iter()
            .map(|(key, value)| Element {
                terms: BTreeMap::from([(key.clone(), value.clone())]),
            })
            .collect()
    }

    /// The value, when no sum or product occurs.
    pub fn as_rational<K: Field<Element = E>>(
        &self,
        f: &FunctionField<'_, K>,
    ) -> Option<Fraction<E>> {
        match self.terms.len() {
            0 => Some(f.zero()),
            1 => self.terms.get(&Key::default()).cloned(),
            _ => None,
        }
    }

    pub(super) fn coefficient(&self, key: &Key) -> Option<&Fraction<E>> {
        self.terms.get(key)
    }

    fn insert<K: Field<Element = E>>(
        &mut self,
        f: &FunctionField<'_, K>,
        key: Key,
        value: Fraction<E>,
    ) -> Result<(), Error> {
        let value = match self.terms.get(&key) {
            Some(old) => f.add(old, &value)?,
            None => value,
        };
        if f.is_zero(&value) {
            self.terms.remove(&key);
        } else {
            self.terms.insert(key, value);
        }
        Ok(())
    }

    pub fn add<K: Field<Element = E>>(
        &self,
        f: &FunctionField<'_, K>,
        other: &Self,
    ) -> Result<Self, Error> {
        let mut sum = self.clone();
        for (key, value) in &other.terms {
            sum.insert(f, key.clone(), value.clone())?;
        }
        Ok(sum)
    }

    pub fn subtract<K: Field<Element = E>>(
        &self,
        f: &FunctionField<'_, K>,
        other: &Self,
    ) -> Result<Self, Error> {
        let minus_one = f.constants.integer(-1)?;
        self.add(f, &other.scale(f, &minus_one)?)
    }

    /// `c e` for a constant `c`.
    pub fn scale<K: Field<Element = E>>(
        &self,
        f: &FunctionField<'_, K>,
        c: &E,
    ) -> Result<Self, Error> {
        if f.constants.is_zero(c) {
            return Ok(Self::zero());
        }
        let mut terms = BTreeMap::new();
        for (key, value) in &self.terms {
            terms.insert(key.clone(), f.scale(value, c)?);
        }
        Ok(Element { terms })
    }

    pub fn multiply<K: Field<Element = E>>(
        &self,
        f: &FunctionField<'_, K>,
        other: &Self,
    ) -> Result<Self, Error> {
        let mut product = Self::zero();
        for (left, a) in &self.terms {
            f.constants.check()?;
            for (right, b) in &other.terms {
                product.insert(f, left.multiply(right)?, f.multiply(a, b)?)?;
            }
        }
        Ok(product)
    }

    /// The inverse of one product, possibly with a rational factor.
    pub fn inverse<K: Field<Element = E>>(
        &self,
        f: &FunctionField<'_, K>,
    ) -> Result<Option<Self>, Error> {
        let mut terms = self.terms.iter();
        let (Some((key, value)), None) = (terms.next(), terms.next()) else {
            return Ok(None);
        };
        if !key.sums.is_empty() {
            return Ok(None);
        }
        let key = Key {
            sums: Vec::new(),
            products: key.products.iter().map(|exponent| -exponent).collect(),
            sign: key.sign,
        };
        Ok(Some(Self::new(f, key, f.inverse(value)?)))
    }

    /// The degree in the sum `index`, the last that occurs.
    pub(super) fn degree_in(&self, index: usize) -> u32 {
        self.terms
            .keys()
            .map(|key| key.split(index).0)
            .max()
            .unwrap_or(0)
    }

    /// The coefficient of the power `exponent` of the sum `index`, the last
    /// that occurs.
    pub(super) fn coefficient_in(&self, index: usize, exponent: u32) -> Self {
        let mut terms = BTreeMap::new();
        for (key, value) in &self.terms {
            let (own, rest) = key.split(index);
            if own == exponent {
                terms.insert(rest, value.clone());
            }
        }
        Element { terms }
    }

    /// Times a power of the sum `index`, later than all that occur.
    pub(super) fn times_power(&self, index: usize, exponent: u32) -> Self {
        if exponent == 0 {
            return self.clone();
        }
        let terms = self
            .terms
            .iter()
            .map(|(key, value)| {
                let mut key = key.clone();
                key.sums.resize(index, 0);
                key.sums.push(exponent);
                (key, value.clone())
            })
            .collect();
        Element { terms }
    }
}
