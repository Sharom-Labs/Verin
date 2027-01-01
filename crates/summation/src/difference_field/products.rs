//! Products in a tower: a hypergeometric term is written with the products
//! that are there, or becomes a new one.
//!
//! Products with quotients `α₁, …, αₛ` are independent when no
//! `α₁^e₁ ⋯ αₛ^eₛ`, up to the sign, is `r(n+1)/r(n)` for a rational
//! function `r`, except with all `eᵢ` zero (Karr 1981, theorem 2; C.
//! Schneider, Finding telescopers with minimal depth for indefinite nested
//! sum and product expressions, ISSAC 2005, 285-292). The exponents for
//! which it is form the kernel of a matrix of integers: one row for each
//! class of factors that differ by integer shifts, and one for each element
//! of a basis of coprime integers of the leading coefficients.

use verin_kernel::Error;

use super::{Element, Key, Tower};
use crate::field::{ConstantField, Field, Fraction, integer_roots};
use crate::linear_algebra;
use crate::shift::shift_quotient_root;

/// The largest exponent of a product written out.
const EXPONENT: i64 = 64;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProductError {
    /// A factor vanishes or has a pole at or after the first index.
    Singular,
    /// A power of this product is a product of powers of the others, but it
    /// is not one itself, such as `2ⁿ` after `4ⁿ`. Adjoining it first
    /// avoids this.
    Dependent,
    /// The result would be too large.
    TooLarge,
}

impl<K: ConstantField> Tower<'_, K> {
    /// `Π_{j=from}^{n-1} ρ(j)` as an element, with a new product where it
    /// is needed.
    pub fn adjoin_product(
        &mut self,
        ratio: &Fraction<K::Element>,
    ) -> Result<Result<Element<K::Element>, ProductError>, Error> {
        let f = self.functions;
        let k = f.constants;
        if f.is_zero(ratio) {
            return Ok(Err(ProductError::Singular));
        }
        for part in [&ratio.numerator, &ratio.denominator] {
            if integer_roots(k, part)?
                .last()
                .is_some_and(|root| *root >= self.from)
            {
                return Ok(Err(ProductError::Singular));
            }
        }
        let scale = ratio.numerator.leading_coefficient(k);
        let sign = k.is_negative(&scale);
        let positive = if sign {
            f.negate(ratio)?
        } else {
            ratio.clone()
        };

        let mut quotients: Vec<&Fraction<K::Element>> = self.products.iter().collect();
        quotients.push(&positive);
        let count = self.products.len();
        let mut rows = self.orbit_exponents(&quotients)?;
        let scales: Vec<_> = quotients
            .iter()
            .map(|quotient| quotient.numerator.leading_coefficient(k))
            .collect();
        let known = match k.exponents(&scales)? {
            Some(more) => {
                rows.extend(more);
                true
            }
            None => false,
        };
        let matrix = rows
            .iter()
            .map(|row| row.iter().map(|e| k.integer(*e)).collect())
            .collect::<Result<Vec<Vec<_>>, _>>()?;
        let echelon = linear_algebra::echelon(k, matrix, count + 1)?;
        if echelon.pivots.last() == Some(&count) {
            self.products.push(positive);
            let mut products = vec![0; count];
            products.push(1);
            return Ok(Ok(Element::new(
                f,
                Key {
                    products,
                    sign,
                    ..Key::default()
                },
                f.one(),
            )));
        }
        // The new quotient depends on the others: solve for its exponents.
        // The old ones are independent, so these are unique.
        let mut products = vec![0i32; count];
        for (row, &pivot) in echelon.rows.iter().zip(&echelon.pivots) {
            let Some(exponent) = k.integer_value(&row[count]) else {
                return Ok(Err(ProductError::Dependent));
            };
            if exponent.abs() > EXPONENT {
                return Ok(Err(ProductError::TooLarge));
            }
            products[pivot] = exponent as i32;
        }
        while products.last() == Some(&0) {
            products.pop();
        }
        let key = Key {
            products,
            sign: false,
            sums: Vec::new(),
        };
        let rest = f.divide(&positive, &self.quotient(&key)?)?;
        let Some(root) = shift_quotient_root(f, &rest)? else {
            if known {
                return Ok(Err(ProductError::TooLarge));
            }
            // Some constants are not compared, such as algebraic numbers, so
            // that two products may be related without notice. Identities
            // hold all the same.
            self.exhaustive = false;
            self.products.push(positive);
            let mut products = vec![0; count];
            products.push(1);
            return Ok(Ok(Element::new(
                f,
                Key {
                    products,
                    sign,
                    ..Key::default()
                },
                f.one(),
            )));
        };
        let start = crate::sequence::value_at(f, &root, self.from)?;
        let value = f.scale(&root, &k.inverse(&start)?)?;
        Ok(Ok(Element::new(f, Key { sign, ..key }, value)))
    }
}
