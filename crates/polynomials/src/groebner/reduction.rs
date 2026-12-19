//! Reduction of a polynomial by a list of polynomials: every term
//! divisible by a divisor's leading monomial is cancelled, leaving the
//! normal form (unique when the divisors are a Gröbner basis).

use crate::{MonomialOrder, PolynomialError};

use super::coefficients::Coefficients;
use super::sparse::{Sparse, combine, combine_into, divides, mask, quotient_into, scaled};

/// Integer reductions between two content removals.
const STEPS_PER_CONTENT: usize = 32;

/// Reduction steps between two cancellation checks.
const STEPS_PER_CHECK: usize = 64;

/// A polynomial of the computation with what it carries along.
#[derive(Clone, Debug)]
pub(crate) struct Element<V> {
    pub polynomial: Sparse<V>,
    /// `polynomial = Σ cofactors[k] * inputs[k]`, when tracked (fields
    /// only); empty otherwise.
    pub cofactors: Vec<Sparse<V>>,
    /// The sugar degree (Giovini, Mora, Niesi, Robbiano, Traverso 1991).
    pub sugar: u64,
}

/// A divisor's leading row, its mask, and its index into the elements.
#[derive(Clone, Debug)]
pub(crate) struct Divisor {
    pub element: usize,
    pub mask: u64,
}

/// The divisors to reduce by.
pub(crate) struct Divisors<'a, V> {
    pub elements: &'a [Element<V>],
    pub list: &'a [Divisor],
}

impl<V: Clone> Divisors<'_, V> {
    /// The first applicable divisor by default. When eliminating a wide
    /// integer, prefer the applicable divisor with the fewest terms,
    /// using the original order to break ties.
    fn find(&self, row: &[u32], prefer_sparse: bool) -> Option<usize> {
        let row_mask = mask(row);
        if prefer_sparse {
            let mut best = None;
            let mut terms = usize::MAX;
            for (index, divisor) in self.list.iter().enumerate() {
                if divisor.mask & !row_mask != 0 {
                    continue;
                }
                let polynomial = &self.elements[divisor.element].polynomial;
                if polynomial.len() < terms && divides(polynomial.leading(), row) {
                    if polynomial.len() == 1 {
                        return Some(index);
                    }
                    terms = polynomial.len();
                    best = Some(index);
                }
            }
            return best;
        }
        let mut index = 0;
        while index < self.list.len() {
            let divisor = &self.list[index];
            if divisor.mask & !row_mask == 0
                && divides(self.elements[divisor.element].polynomial.leading(), row)
            {
                return Some(index);
            }
            index += 1;
        }
        None
    }
}

/// Reduces the terms of `element` from `start` on by `divisors`, so no
/// term from `start` on is divisible by a divisor's leading monomial.
/// Over the integers the result is a multiple of the true remainder. With
/// `quotients` (fields only), the quotient by each divisor is added to its
/// entry: `before = Σ quotients[d] * divisors[d] + after`.
pub(crate) fn reduce<R: Coefficients>(
    ring: &R,
    order: MonomialOrder,
    element: Element<R::Value>,
    start: usize,
    divisors: &Divisors<'_, R::Value>,
    mut quotients: Option<&mut Vec<Sparse<R::Value>>>,
) -> Result<Element<R::Value>, PolynomialError> {
    let mut element = element;
    let mut quotient = Vec::new();
    let mut scratch = Sparse::zero(element.polynomial.width);
    let mut product = Vec::new();
    let mut steps = 0;
    let mut index = start;
    while index < element.polynomial.len() {
        let prefer_sparse =
            !R::FIELD && ring.costly_elimination(&element.polynomial.coefficients[index]);
        let Some(found) = divisors.find(element.polynomial.row(index), prefer_sparse) else {
            index += 1;
            continue;
        };
        steps += 1;
        if steps % STEPS_PER_CHECK == 0 {
            ring.run().check()?;
        }
        let divisor = &divisors.elements[divisors.list[found].element];
        let leading = &divisor.polynomial.coefficients[0];
        let (s, t) = ring.elimination(&element.polynomial.coefficients[index], leading)?;
        quotient_into(
            element.polynomial.row(index),
            divisor.polynomial.leading(),
            &mut quotient,
        );
        product.resize(element.polynomial.width, 0);
        combine_into(
            ring,
            order,
            s.as_ref(),
            &element.polynomial,
            index,
            true,
            &t,
            &quotient,
            &divisor.polynomial,
            &mut scratch,
            &mut product,
        )?;
        std::mem::swap(&mut element.polynomial, &mut scratch);
        scratch.coefficients.clear();
        let mut k = 0;
        while k < element.cofactors.len() {
            element.cofactors[k] = combine(
                ring,
                order,
                s.as_ref(),
                &element.cofactors[k],
                0,
                false,
                &t,
                &quotient,
                &divisor.cofactors[k],
            )?;
            k += 1;
        }
        if let Some(quotients) = quotients.as_deref_mut() {
            // Over a field `s` is one: the quotient term is `t * m`, and
            // quotient monomials by one divisor arrive in decreasing order.
            quotients[found].push(&quotient, t.clone());
        }
        if !R::FIELD && steps % STEPS_PER_CONTENT == 0 {
            remove_content(ring, &mut element.polynomial)?;
        }
    }
    Ok(element)
}

/// Divides an integer polynomial by its signed content.
pub(crate) fn remove_content<R: Coefficients>(
    ring: &R,
    polynomial: &mut Sparse<R::Value>,
) -> Result<(), PolynomialError> {
    if let Some(divisor) = ring.divisor(&polynomial.coefficients)? {
        let mut index = 0;
        while index < polynomial.coefficients.len() {
            polynomial.coefficients[index] =
                ring.divide_exact(&polynomial.coefficients[index], &divisor)?;
            index += 1;
        }
    }
    Ok(())
}

/// Scales `element` to its normal form: monic over a field, primitive with
/// a positive leading coefficient over the integers.
pub(crate) fn normalize<R: Coefficients>(
    ring: &R,
    element: &mut Element<R::Value>,
) -> Result<(), PolynomialError> {
    if let Some(factor) = ring.normalizer(&element.polynomial.coefficients)? {
        element.polynomial = scaled(ring, &element.polynomial, &factor)?;
        let mut k = 0;
        while k < element.cofactors.len() {
            element.cofactors[k] = scaled(ring, &element.cofactors[k], &factor)?;
            k += 1;
        }
    }
    if !R::FIELD {
        remove_content(ring, &mut element.polynomial)?;
    }
    Ok(())
}
