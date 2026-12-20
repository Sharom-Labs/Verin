//! Critical pairs: the Gebauer–Möller update (Becker and Weispfenning,
//! Gröbner Bases, algorithm UPDATE, section 5.5) and the sugar selection
//! strategy.

use std::cmp::Ordering;

use crate::{MonomialOrder, PolynomialError};

use super::reduction::{Divisor, Element};
use super::sparse::{compare, coprime, divides, least_common_multiple, mask};

/// A pair of elements whose S-polynomial is still to be reduced.
#[derive(Clone, Debug)]
pub(crate) struct Pair {
    pub first: usize,
    pub second: usize,
    pub lcm: Vec<u32>,
    pub sugar: u64,
}

struct Candidate {
    element: usize,
    lcm: Vec<u32>,
    coprime: bool,
}

/// Adds element `h` to `basis` and `pairs`: new pairs `(g, h)` survive
/// unless another new pair's lcm divides theirs (chain criterion) or the
/// leading monomials are coprime (product criterion); old pairs whose lcm
/// `lm(h)` divides strictly on both sides are dropped; basis elements
/// whose leading monomial `lm(h)` divides leave the basis.
pub(crate) fn update<V: Clone>(
    elements: &[Element<V>],
    basis: &mut Vec<Divisor>,
    pairs: &mut Vec<Pair>,
    h: usize,
) -> Result<(), PolynomialError> {
    let lead_h = elements[h].polynomial.leading();
    let mut candidates = Vec::with_capacity(basis.len());
    for divisor in basis.iter() {
        let lead_g = elements[divisor.element].polynomial.leading();
        candidates.push(Candidate {
            element: divisor.element,
            lcm: least_common_multiple(lead_g, lead_h).ok_or(PolynomialError::ExponentOverflow)?,
            coprime: coprime(lead_g, lead_h),
        });
    }
    let mut kept: Vec<usize> = Vec::with_capacity(candidates.len());
    for index in 0..candidates.len() {
        let candidate = &candidates[index];
        let killed = !candidate.coprime
            && (candidates[index + 1..]
                .iter()
                .any(|other| divides(&other.lcm, &candidate.lcm))
                || kept
                    .iter()
                    .any(|&other| divides(&candidates[other].lcm, &candidate.lcm)));
        if !killed {
            kept.push(index);
        }
    }
    pairs.retain(|pair| {
        let lead_first = elements[pair.first].polynomial.leading();
        let lead_second = elements[pair.second].polynomial.leading();
        !(divides(lead_h, &pair.lcm)
            && least_common_multiple(lead_first, lead_h).as_deref() != Some(pair.lcm.as_slice())
            && least_common_multiple(lead_second, lead_h).as_deref() != Some(pair.lcm.as_slice()))
    });
    let sugar_h = elements[h].sugar;
    for index in kept {
        let candidate = &candidates[index];
        if candidate.coprime {
            continue;
        }
        let g = &elements[candidate.element];
        let degree = u64::from(candidate.lcm[0]);
        let sugar = (g.sugar + degree - u64::from(g.polynomial.leading()[0]))
            .max(sugar_h + degree - u64::from(lead_h[0]));
        pairs.push(Pair {
            first: candidate.element,
            second: h,
            lcm: candidate.lcm.clone(),
            sugar,
        });
    }
    basis.retain(|divisor| !divides(lead_h, elements[divisor.element].polynomial.leading()));
    basis.push(Divisor {
        element: h,
        mask: mask(lead_h),
    });
    Ok(())
}

/// Removes the next critical pair, preserving insertion order for equal
/// priorities. In graded integer computations, use sugar before the lcm
/// within a total degree: a small actual degree can hide substantial
/// degree growth from prior cancellations. Lexicographic elimination
/// keeps its normal selection strategy (lcm first). A fraction-free retry
/// after excessive coefficient growth uses standard sugar-first selection.
pub(crate) fn select(
    pairs: &mut Vec<Pair>,
    order: MonomialOrder,
    degree_first: bool,
    sugar_first: bool,
) -> Option<Pair> {
    let mut best: Option<usize> = None;
    for (index, pair) in pairs.iter().enumerate() {
        let better = match best {
            None => true,
            Some(current) => {
                let other = &pairs[current];
                let lcm_order = || compare(order, &pair.lcm, &other.lcm);
                let sugar_order = || pair.sugar.cmp(&other.sugar);
                let priority = if sugar_first {
                    sugar_order().then_with(lcm_order)
                } else if degree_first {
                    pair.lcm[0]
                        .cmp(&other.lcm[0])
                        .then_with(sugar_order)
                        .then_with(lcm_order)
                } else {
                    lcm_order().then_with(sugar_order)
                };
                priority == Ordering::Less
            }
        };
        if better {
            best = Some(index);
        }
    }
    best.map(|index| pairs.remove(index))
}
