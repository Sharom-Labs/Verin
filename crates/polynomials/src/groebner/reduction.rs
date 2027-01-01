//! Reduction of a polynomial by a list of polynomials: every term
//! divisible by a divisor's leading monomial is cancelled, leaving the
//! normal form (unique when the divisors are a Gröbner basis).

use crate::{MonomialOrder, PolynomialError};

use super::coefficients::Coefficients;
use super::sparse::{Sparse, combine, combine_into, divides, mask, quotient_into, scaled};
use super::work::{Meter, of_cancellation, of_content};

/// Integer reductions between two content removals.
pub(super) const STEPS_PER_CONTENT: usize = 32;

/// Reduction steps between two cancellation checks.
pub(super) const STEPS_PER_CHECK: usize = 64;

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

/// The polynomial without cofactors, with its degree for the sugar.
pub(super) fn plain<V: Clone>(polynomial: Sparse<V>) -> Element<V> {
    let sugar = u64::from(polynomial.leading()[0]);
    Element {
        polynomial,
        cofactors: Vec::new(),
        sugar,
    }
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
    /// integer, estimate the work of the two products in a cancellation:
    /// the divisor's lead scales the whole row, while the current lead
    /// scales each term of the divisor.
    pub(super) fn find<R: Coefficients<Value = V>>(
        &self,
        ring: &R,
        row: &[u32],
        terms: usize,
        lead_bits: u64,
    ) -> Option<usize> {
        let row_mask = mask(row);
        if lead_bits > u64::from(u64::BITS) {
            let mut best = None;
            let mut cost = u64::MAX;
            let per_term = lead_bits.div_ceil(u64::from(u64::BITS));
            for (index, divisor) in self.list.iter().enumerate() {
                if divisor.mask & !row_mask != 0 {
                    continue;
                }
                let polynomial = &self.elements[divisor.element].polynomial;
                let divisor_lead = ring.leading_weight(&polynomial.coefficients[0]);
                let multiplier = if divisor_lead <= 1 {
                    0
                } else {
                    divisor_lead.div_ceil(u64::from(u64::BITS))
                };
                let this = (polynomial.len() as u64)
                    .saturating_mul(per_term)
                    .saturating_add((terms as u64).saturating_mul(multiplier));
                if this < cost && divides(polynomial.leading(), row) {
                    if this == per_term {
                        return Some(index);
                    }
                    cost = this;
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
    quotients: Option<&mut Vec<Sparse<R::Value>>>,
) -> Result<Element<R::Value>, PolynomialError> {
    let meter = Meter::unlimited();
    let from = Position::at(start);
    match reduce_inner::<R, false>(ring, order, element, from, divisors, quotients, &meter)? {
        Reduction::Finished(element) => Ok(element),
        Reduction::TooWide | Reduction::Paused(..) => {
            unreachable!("an unlimited reduction finishes")
        }
    }
}

/// How far a reduction has come: no term before `index` is reducible any
/// more, and `steps` cancellations led here.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Position {
    pub index: usize,
    pub steps: usize,
}

impl Position {
    pub fn at(index: usize) -> Position {
        Position { index, steps: 0 }
    }
}

/// How a reduction that may stop early ended.
pub(crate) enum Reduction<T> {
    Finished(T),
    /// A coefficient outgrew [`COEFFICIENT_GROWTH_BITS`].
    TooWide,
    /// The meter ran out. Going on from the position gives the same result
    /// as a reduction without a pause.
    Paused(T, Position),
}

/// A degree-first probe stops before multiplying very wide coefficients.
/// This is a scheduling signal, not a polynomial failure or a result.
pub(super) const COEFFICIENT_GROWTH_BITS: u64 = 1024;

/// [`reduce`] from a position on, until `meter` runs out. A call makes at
/// least one step if there is one left.
pub(crate) fn reduce_inner<R: Coefficients, const CHECK_GROWTH: bool>(
    ring: &R,
    order: MonomialOrder,
    mut element: Element<R::Value>,
    from: Position,
    divisors: &Divisors<'_, R::Value>,
    mut quotients: Option<&mut Vec<Sparse<R::Value>>>,
    meter: &Meter,
) -> Result<Reduction<Element<R::Value>>, PolynomialError> {
    if !R::FIELD
        && order == MonomialOrder::GradedReverseLexicographic
        && quotients.is_none()
        && element.cofactors.is_empty()
        && let Some(layout) = super::packed::Layout::for_row(&element.polynomial)
    {
        let Element {
            polynomial,
            cofactors,
            sugar,
        } = element;
        let restore = |polynomial| Element {
            polynomial,
            cofactors,
            sugar,
        };
        return Ok(
            match super::packed::reduce::<R, CHECK_GROWTH>(
                ring, layout, polynomial, from, divisors, meter,
            )? {
                Reduction::Finished(polynomial) => Reduction::Finished(restore(polynomial)),
                Reduction::TooWide => Reduction::TooWide,
                Reduction::Paused(polynomial, position) => {
                    Reduction::Paused(restore(polynomial), position)
                }
            },
        );
    }
    let mut quotient = Vec::new();
    let mut scratch = Sparse::zero(element.polynomial.width);
    let mut product = Vec::new();
    let Position {
        mut index,
        mut steps,
    } = from;
    while index < element.polynomial.len() {
        let lead_bits = if R::FIELD {
            0
        } else {
            ring.leading_weight(&element.polynomial.coefficients[index])
        };
        let Some(found) = divisors.find(
            ring,
            element.polynomial.row(index),
            element.polynomial.len(),
            lead_bits,
        ) else {
            index += 1;
            continue;
        };
        steps += 1;
        if steps % STEPS_PER_CHECK == 0 {
            ring.run().check()?;
        }
        let divisor = &divisors.elements[divisors.list[found].element];
        let leading = &divisor.polynomial.coefficients[0];
        let divisor_bits = ring.leading_weight(leading);
        if CHECK_GROWTH
            && (lead_bits > COEFFICIENT_GROWTH_BITS || divisor_bits > COEFFICIENT_GROWTH_BITS)
        {
            return Ok(Reduction::TooWide);
        }
        meter.charge(of_cancellation(
            element.polynomial.len() + divisor.polynomial.len(),
            lead_bits,
            divisor_bits,
        ));
        let (s, t) = ring.elimination(&element.polynomial.coefficients[index], leading)?;
        if R::FIELD {
            meter.charge(of_field_cancellation(ring, &element, divisor, &t));
        }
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
            &element.polynomial.exponents,
            &mut element.polynomial.coefficients[..],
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
            meter.charge(of_content(element.polynomial.len(), lead_bits));
            remove_content(ring, &mut element.polynomial)?;
        }
        if meter.is_exhausted() {
            return Ok(Reduction::Paused(element, Position { index, steps }));
        }
    }
    Ok(Reduction::Finished(element))
}

/// What a cancellation over a field costs besides the work of residues: the
/// length of the coefficients, and the cofactors.
fn of_field_cancellation<R: Coefficients>(
    ring: &R,
    element: &Element<R::Value>,
    divisor: &Element<R::Value>,
    factor: &R::Value,
) -> u64 {
    let terms = |cofactors: &[Sparse<R::Value>]| -> u64 {
        cofactors.iter().map(|cofactor| cofactor.len() as u64).sum()
    };
    let (kept, multiplied) = (terms(&element.cofactors), terms(&divisor.cofactors));
    let products = divisor.polynomial.len() as u64 + multiplied;
    (16 * (kept + multiplied))
        .saturating_add(products.saturating_mul(ring.work_per_product(factor)))
}

/// Divides an integer polynomial by its signed content.
pub(crate) fn remove_content<R: Coefficients>(
    ring: &R,
    polynomial: &mut Sparse<R::Value>,
) -> Result<(), PolynomialError> {
    normalize_content(ring, &mut polynomial.coefficients)
}

pub(super) fn normalize_content<R: Coefficients>(
    ring: &R,
    coefficients: &mut [R::Value],
) -> Result<(), PolynomialError> {
    if let Some(divisor) = ring.divisor(coefficients)? {
        ring.divide_contents(coefficients, &divisor)?;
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
