//! Gröbner bases over a field with signatures, which predict most of the
//! reductions to zero.
//!
//! An element of the ideal comes with an element `u = Σ u_k e_k` of the free
//! module that gives it, `Σ u_k f_k`. Only the leading monomial of `u` is kept,
//! its *signature*. Of two module monomials `m e_k` the one with the larger
//! `m lm(f_k)` is the larger one, then the one with the larger `k` (the order
//! of Schreyer). Reductions are *regular*: the multiple that is subtracted
//! has a smaller signature, so the signature never changes.
//!
//! **Why it is right.** Signatures `T` are treated in increasing order: those
//! of the generators and of the regular pairs, where the signatures of both
//! sides differ. Let everything below `T` be done: each element of the ideal
//! with a smaller signature reduces to zero by elements with signatures at
//! most its own. Then
//!
//! - two elements with the signature `T` that are regularly reduced have the
//!   same leading monomial, for a combination of them has a smaller
//!   signature. So one start for each `T` is enough, whichever it is, and a
//!   start that has no regular reduction gives nothing new: it is a multiple
//!   of an element that is there already;
//! - if `T` is a multiple of the signature of a syzygy, any element with the
//!   signature `T` has a representation with a smaller one and reduces to
//!   zero. Two elements `g` and `h` with the signatures `S` and `S'` give the
//!   syzygy `h u_g - g u_h`, whose signature is the larger one of `lm(h) S`
//!   and `lm(g) S'` if they differ. Each reduction to zero gives another one.
//!
//! When no pair is left, the elements are a Gröbner basis. This is the
//! theory of Faugère ("A new efficient algorithm for computing Gröbner bases
//! without reduction to zero (F5)", ISSAC 2002) in the form of Roune and
//! Stillman ("Practical Gröbner basis computation", ISSAC 2012, sections 2 to
//! 4) and of Gao, Volny, and Wang ("A new framework for computing Gröbner
//! bases", Math. Comp. 85, 2016, theorem 2.4). Eder and Faugère ("A survey on
//! signature-based algorithms for computing Gröbner bases", J. Symbolic
//! Computation 80, 2017, sections 7 and 8) compare the variants; this one
//! takes the start with the least leading monomial. It ends, since the order
//! of the signatures fits that of the monomials (their section 9).
//!
//! If position decides before the monomial, a regular sequence of homogeneous
//! polynomials has no reduction to zero (Faugère, corollary 3). With the order
//! here a few can remain.

use std::cmp::Ordering;
use std::collections::BTreeSet;

use crate::{MonomialOrder, PolynomialError};

use super::certify::reduced;
use super::coefficients::Coefficients;
use super::graded::plain;
use super::reduction::normalize;
use super::sparse::{
    Sparse, combine, compare, divides, least_common_multiple, mask, product_into, quotient_into,
};

/// `m e_k`, kept as `m lm(f_k)`: a divisor of a signature has the same `k`,
/// and divides this product.
#[derive(Clone, Debug)]
struct Signature {
    order: MonomialOrder,
    row: Vec<u32>,
    generator: usize,
}

impl Ord for Signature {
    fn cmp(&self, other: &Signature) -> Ordering {
        compare(self.order, &self.row, &other.row).then(self.generator.cmp(&other.generator))
    }
}

impl PartialOrd for Signature {
    fn partial_cmp(&self, other: &Signature) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl PartialEq for Signature {
    fn eq(&self, other: &Signature) -> bool {
        self.cmp(other).is_eq()
    }
}

impl Eq for Signature {}

impl Signature {
    fn times(&self, monomial: &[u32]) -> Result<Signature, PolynomialError> {
        let mut row = vec![0; self.row.len()];
        product_into(&self.row, monomial, &mut row)?;
        Ok(Signature { row, ..*self })
    }

    fn divides(&self, other: &Signature) -> bool {
        self.generator == other.generator && divides(&self.row, &other.row)
    }
}

/// A monic polynomial with its signature.
struct Labeled<V> {
    signature: Signature,
    polynomial: Sparse<V>,
    mask: u64,
}

struct Computation<'r, R: Coefficients> {
    ring: &'r R,
    order: MonomialOrder,
    elements: Vec<Labeled<R::Value>>,
    /// Signatures of syzygies, none of which divides a later one.
    syzygies: Vec<Signature>,
    /// The signatures that are still to be treated.
    waiting: BTreeSet<Signature>,
}

/// How many reductions gave zero, for tests: none means that the criteria
/// found all syzygies.
pub(super) type WithZeros<V> = (Vec<Sparse<V>>, usize);

/// The reduced basis by decreasing leading monomial, over a field.
pub(super) fn basis<R: Coefficients>(
    ring: &R,
    order: MonomialOrder,
    inputs: &[Sparse<R::Value>],
) -> Result<WithZeros<R::Value>, PolynomialError> {
    let mut generators = Vec::with_capacity(inputs.len());
    for input in inputs.iter().filter(|input| !input.is_zero()) {
        let mut element = plain(input.clone());
        normalize(ring, &mut element)?;
        generators.push(element.polynomial);
    }
    // Small leading monomials first: of two generators with the same one the
    // shorter is the better reducer.
    generators.sort_by(|a, b| compare(order, a.leading(), b.leading()).then(a.len().cmp(&b.len())));
    let mut computation = Computation {
        ring,
        order,
        elements: Vec::new(),
        syzygies: Vec::new(),
        waiting: BTreeSet::new(),
    };
    for (generator, polynomial) in generators.iter().enumerate() {
        computation.waiting.insert(Signature {
            order,
            row: polynomial.leading().to_vec(),
            generator,
        });
    }
    let mut zeros = 0;
    while let Some(signature) = computation.waiting.pop_first() {
        ring.run().check()?;
        if computation.is_syzygy(&signature) {
            continue;
        }
        // Each generator is the first element with its number.
        let own = &generators[signature.generator];
        let start = if signature.row == own.leading() {
            Some(own.clone())
        } else {
            computation.start(&signature)?
        };
        let Some(start) = start else {
            continue;
        };
        let found = computation.reduced(start, &signature)?;
        if found.is_zero() {
            zeros += 1;
            computation.add_syzygy(signature);
            continue;
        }
        if found.is_constant() {
            return Ok((vec![found], zeros));
        }
        computation.add(signature, found)?;
    }
    let elements = computation.elements.into_iter();
    let elements = elements.map(|element| plain(element.polynomial)).collect();
    Ok((reduced(ring, order, elements)?, zeros))
}

impl<R: Coefficients> Computation<'_, R> {
    fn is_syzygy(&self, signature: &Signature) -> bool {
        self.syzygies.iter().any(|known| known.divides(signature))
    }

    fn add_syzygy(&mut self, signature: Signature) {
        if !self.is_syzygy(&signature) {
            self.syzygies.retain(|known| !signature.divides(known));
            self.syzygies.push(signature);
        }
    }

    /// The multiple of an element that has this signature and the least
    /// leading monomial. `None` if it has no regular reduction.
    fn start(&self, signature: &Signature) -> Result<Option<Sparse<R::Value>>, PolynomialError> {
        let mut best: Option<(Vec<u32>, Vec<u32>, usize)> = None;
        let mut factor = Vec::new();
        let mut lead = vec![0; signature.row.len()];
        for (index, element) in self.elements.iter().enumerate() {
            if !element.signature.divides(signature) {
                continue;
            }
            quotient_into(&signature.row, &element.signature.row, &mut factor);
            product_into(&factor, element.polynomial.leading(), &mut lead)?;
            if best
                .as_ref()
                .is_none_or(|(least, ..)| compare(self.order, &lead, least).is_lt())
            {
                best = Some((lead.clone(), factor.clone(), index));
            }
        }
        let (lead, factor, index) = best.expect("a pair has an element with a divisor");
        if self.reducer(&lead, signature)?.is_none() {
            return Ok(None);
        }
        self.elements[index].polynomial.shifted(&factor).map(Some)
    }

    /// An element and the factor for a regular reduction of a term with this
    /// monomial.
    fn reducer(
        &self,
        lead: &[u32],
        signature: &Signature,
    ) -> Result<Option<(usize, Vec<u32>)>, PolynomialError> {
        let bits = mask(lead);
        let mut factor = Vec::new();
        let mut best: Option<(usize, Vec<u32>)> = None;
        for (index, element) in self.elements.iter().enumerate() {
            let own = element.polynomial.leading();
            if element.mask & !bits != 0 || !divides(own, lead) {
                continue;
            }
            let length = |index: usize| self.elements[index].polynomial.len();
            if best
                .as_ref()
                .is_some_and(|(other, _)| length(*other) <= length(index))
            {
                continue;
            }
            quotient_into(lead, own, &mut factor);
            if element.signature.times(&factor)? < *signature {
                best = Some((index, factor.clone()));
            }
        }
        Ok(best)
    }

    /// Regular reductions of the leading term until there is none, and then
    /// the multiple with the leading coefficient 1.
    fn reduced(
        &self,
        mut polynomial: Sparse<R::Value>,
        signature: &Signature,
    ) -> Result<Sparse<R::Value>, PolynomialError> {
        while !polynomial.is_zero() {
            self.ring.run().check()?;
            let Some((index, factor)) = self.reducer(polynomial.leading(), signature)? else {
                break;
            };
            let other = &self.elements[index].polynomial;
            let (scale, multiplier) = self
                .ring
                .elimination(&polynomial.coefficients[0], &other.coefficients[0])?;
            polynomial = combine(
                self.ring,
                self.order,
                scale.as_ref(),
                &polynomial,
                0,
                true,
                &multiplier,
                &factor,
                other,
            )?;
        }
        if polynomial.is_zero() {
            return Ok(polynomial);
        }
        let mut element = plain(polynomial);
        normalize(self.ring, &mut element)?;
        Ok(element.polynomial)
    }

    /// Add an element with its pairs, and the syzygies that it forms with
    /// each of the others.
    fn add(
        &mut self,
        signature: Signature,
        polynomial: Sparse<R::Value>,
    ) -> Result<(), PolynomialError> {
        let (mut left, mut right) = (Vec::new(), Vec::new());
        let lead = polynomial.leading();
        let mut syzygies = Vec::new();
        for other in &self.elements {
            let own = other.polynomial.leading();
            let (a, b) = (signature.times(own)?, other.signature.times(lead)?);
            match a.cmp(&b) {
                Ordering::Less => syzygies.push(b),
                Ordering::Equal => {}
                Ordering::Greater => syzygies.push(a),
            }
            let multiple =
                least_common_multiple(lead, own).ok_or(PolynomialError::ExponentOverflow)?;
            quotient_into(&multiple, lead, &mut left);
            quotient_into(&multiple, own, &mut right);
            let (a, b) = (signature.times(&left)?, other.signature.times(&right)?);
            // Of equal signatures neither side has a regular reduction by
            // the other.
            match a.cmp(&b) {
                Ordering::Less => self.waiting.insert(b),
                Ordering::Equal => false,
                Ordering::Greater => self.waiting.insert(a),
            };
        }
        for syzygy in syzygies {
            self.add_syzygy(syzygy);
        }
        self.elements.push(Labeled {
            signature,
            mask: mask(polynomial.leading()),
            polynomial,
        });
        Ok(())
    }
}
