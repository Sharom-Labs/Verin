//! Indefinite summation with nested sums and products.
//!
//! A [`Tower`] starts from the rational functions of `n` and adjoins
//! products `p` with `p(n+1) = α(n) p(n)`, the sign `(-1)ⁿ`, and sums `h`
//! with `h(n+1) = h(n) + β(n)`, where `β` is a polynomial in what came
//! before. A sum is adjoined only when `β` has no telescoper yet, so no
//! element but the constants is invariant under the shift. Then
//! `g(n+1) - g(n) = f(n)` is decided completely by comparing coefficients:
//! there is a telescoper, or the search was exhaustive and there is none.
//!
//! M. Karr, Summation in finite terms, J. ACM 28 (1981), 305-350;
//! C. Schneider, Symbolic summation assists combinatorics, Sém. Lothar.
//! Combin. 56 (2007), B56b; C. Schneider, A difference ring theory for
//! symbolic summation, J. Symbolic Computation 72 (2016), 82-127 (for the
//! sign, which has zero divisors).

mod element;
mod products;
mod reduction;
mod telescoping;

use verin_kernel::Error;

use crate::field::{ConstantField, Field, Fraction, FunctionField, integer_roots};
use crate::shift::orbits;

pub use element::{Element, Key};
pub use products::ProductError;
pub use reduction::Reduction;
pub use telescoping::{Pair, Solutions, Telescoper};

/// Sequences for `n ≥ from`, closed under the shift.
pub struct Tower<'b, K: ConstantField> {
    pub functions: &'b FunctionField<'b, K>,
    /// Products start here: `pᵢ(n) = Π_{j=from}^{n-1} αᵢ(j)`, and sums
    /// `hᵢ(n) = Σ_{j=from}^{n-1} βᵢ(j)`; the sign is `(-1)^(n-from)`.
    pub from: i64,
    products: Vec<Fraction<K::Element>>,
    sums: Vec<Element<K::Element>>,
    /// Every adjoined product and sum was found to be new by an exhaustive search.
    exhaustive: bool,
}

impl<'b, K: ConstantField> Tower<'b, K> {
    pub fn new(functions: &'b FunctionField<'b, K>, from: i64) -> Self {
        Tower {
            functions,
            from,
            products: Vec::new(),
            sums: Vec::new(),
            exhaustive: !functions.constants.is_generic(),
        }
    }

    /// The quotients `αᵢ` of the products.
    pub fn products(&self) -> &[Fraction<K::Element>] {
        &self.products
    }

    /// The differences `βᵢ` of the sums.
    pub fn sums(&self) -> &[Element<K::Element>] {
        &self.sums
    }

    /// Whether the shift leaves only the constants unchanged, which the
    /// statements that something has no telescoper need. Never with parameters,
    /// whose special values can bring new relations.
    pub fn is_exhaustive(&self) -> bool {
        self.exhaustive
    }

    pub fn rational(&self, value: Fraction<K::Element>) -> Element<K::Element> {
        Element::new(self.functions, Key::default(), value)
    }

    /// `h_index` as an element.
    pub fn sum(&self, index: usize) -> Element<K::Element> {
        let mut sums = vec![0; index];
        sums.push(1);
        Element::new(
            self.functions,
            Key {
                sums,
                ..Key::default()
            },
            self.functions.one(),
        )
    }

    /// `(-1)^(n-from)`.
    pub fn sign(&self) -> Element<K::Element> {
        Element::new(
            self.functions,
            Key {
                sign: true,
                ..Key::default()
            },
            self.functions.one(),
        )
    }

    /// `Σ_{j=from}^{n-1} f(j)`: a telescoper when there is one, otherwise a
    /// new sum.
    pub fn adjoin_sum(&mut self, f: &Element<K::Element>) -> Result<Element<K::Element>, Error> {
        match self.telescoper(f)? {
            Telescoper::Found(g) => {
                let start = self.initial_value(&g)?;
                let start = self.functions.constant(&start);
                g.subtract(self.functions, &self.rational(start))
            }
            Telescoper::Absent { exhaustive } => {
                self.exhaustive &= exhaustive;
                self.sums.push(f.clone());
                Ok(self.sum(self.sums.len() - 1))
            }
        }
    }

    /// The value at `from`, where every product is one and every sum zero.
    pub fn initial_value(&self, e: &Element<K::Element>) -> Result<K::Element, Error> {
        let k = self.functions.constants;
        let mut total = k.zero();
        for (key, coefficient) in e.terms() {
            if key.sums.is_empty() {
                let value = crate::sequence::value_at(self.functions, coefficient, self.from)?;
                total = k.add(&total, &value)?;
            }
        }
        Ok(total)
    }

    /// The values of `e` at `from, from + 1, …`, `count` of them.
    pub fn values(&self, e: &Element<K::Element>, count: usize) -> Result<Vec<K::Element>, Error> {
        let k = self.functions.constants;
        let mut products = vec![k.one(); self.products.len()];
        let mut sums = vec![k.zero(); self.sums.len()];
        let mut found = Vec::with_capacity(count);
        for step in 0..count {
            k.check()?;
            let at = self.from + step as i64;
            found.push(self.value(e, at, &products, &sums)?);
            let mut next = Vec::with_capacity(sums.len());
            for (sum, difference) in sums.iter().zip(&self.sums) {
                next.push(k.add(sum, &self.value(difference, at, &products, &sums)?)?);
            }
            sums = next;
            for (product, ratio) in products.iter_mut().zip(&self.products) {
                let ratio = crate::sequence::value_at(self.functions, ratio, at)?;
                *product = k.multiply(product, &ratio)?;
            }
        }
        Ok(found)
    }

    fn value(
        &self,
        e: &Element<K::Element>,
        at: i64,
        products: &[K::Element],
        sums: &[K::Element],
    ) -> Result<K::Element, Error> {
        let k = self.functions.constants;
        let mut total = k.zero();
        for (key, coefficient) in e.terms() {
            let mut value = crate::sequence::value_at(self.functions, coefficient, at)?;
            if key.sign && (at - self.from) % 2 != 0 {
                value = k.negate(&value)?;
            }
            for (base, exponent) in products.iter().zip(&key.products) {
                let base = if *exponent < 0 {
                    k.inverse(base)?
                } else {
                    base.clone()
                };
                for _ in 0..exponent.unsigned_abs() {
                    value = k.multiply(&value, &base)?;
                }
            }
            for (base, exponent) in sums.iter().zip(&key.sums) {
                for _ in 0..*exponent {
                    value = k.multiply(&value, base)?;
                }
            }
            total = k.add(&total, &value)?;
        }
        Ok(total)
    }

    /// Whether every coefficient is defined at every index from `from` on.
    pub fn is_defined(&self, e: &Element<K::Element>) -> Result<bool, Error> {
        for (_, coefficient) in e.terms() {
            let roots = integer_roots(self.functions.constants, &coefficient.denominator)?;
            if roots.last().is_some_and(|root| *root >= self.from) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The check of a telescoper: `g(n+1) - g(n) = f(n)`, expanded, and both
    /// sides defined for `n ≥ from`. In Lean, `Finset.sum_range_sub` turns it
    /// into the value of the sum.
    pub fn telescopes(
        &self,
        f: &Element<K::Element>,
        g: &Element<K::Element>,
    ) -> Result<bool, Error> {
        let difference = self.shift(g)?.subtract(self.functions, g)?;
        Ok(difference == *f && self.is_defined(f)? && self.is_defined(g)?)
    }

    /// `α^key`, the quotient of consecutive values of a monomial in the
    /// products.
    pub fn quotient(&self, key: &Key) -> Result<Fraction<K::Element>, Error> {
        let f = self.functions;
        let mut ratio = f.one();
        for (alpha, exponent) in self.products.iter().zip(&key.products) {
            if *exponent != 0 {
                ratio = f.multiply(&ratio, &f.power(alpha, i64::from(*exponent))?)?;
            }
        }
        if key.sign {
            ratio = f.negate(&ratio)?;
        }
        Ok(ratio)
    }

    /// `e(n + 1)`.
    pub fn shift(&self, e: &Element<K::Element>) -> Result<Element<K::Element>, Error> {
        let f = self.functions;
        let mut total = Element::zero();
        for (key, coefficient) in e.terms() {
            f.constants.check()?;
            let value = f.multiply(
                &crate::shift::shift_fraction(f, coefficient, 1)?,
                &self.quotient(key)?,
            )?;
            let mut part = Element::new(f, key.without_sums(), value);
            for (index, exponent) in key.sums.iter().enumerate() {
                if *exponent > 0 {
                    let next = self.sum(index).add(f, &self.sums[index])?;
                    for _ in 0..*exponent {
                        part = part.multiply(f, &next)?;
                    }
                }
            }
            total = total.add(f, &part)?;
        }
        Ok(total)
    }

    /// The sums of exponents of the factors of these quotients that are
    /// integer shifts of one another.
    fn orbit_exponents(&self, quotients: &[&Fraction<K::Element>]) -> Result<Vec<Vec<i64>>, Error> {
        Ok(orbits(self.functions.constants, quotients)?.exponents)
    }
}
