//! Certify a homogeneous lift by exact reduction and the graded Hilbert function.

use verin_arithmetic::Integer;
use verin_execution::Run;

use super::{ORDER, divides, mask};
use crate::PolynomialError;
use crate::groebner::buchberger::interreduce;
use crate::groebner::coefficients::{Coefficients, Integers};
use crate::groebner::pairs::update;
use crate::groebner::reduction::{Divisor, Divisors, Element, reduce};
use crate::groebner::sparse::{Sparse, combine, quotient_into};

/// If all inputs reduce to zero and G is a reduced Gröbner basis, I ⊆ J=(G).
/// In each degree, the rank of input multiples over Q is at least their
/// rank modulo the witness prime, hence H(Q/I) ≤ H(Fp/Ip). The leading
/// monomials of G are also witnessed by elements of Ip, so H(Fp/Ip) ≤
/// H(Q/J). Together with inclusion these inequalities prove I=J.
pub(super) fn verify(
    inputs: &[Sparse<Integer>],
    candidate: &[Element<Integer>],
    run: &Run,
) -> Result<bool, PolynomialError> {
    let Some(first) = candidate.first() else {
        return Ok(inputs.is_empty());
    };
    let ring = Integers { run };
    let leads: Vec<_> = candidate
        .iter()
        .map(|g| {
            let row = g.polynomial.leading();
            (row, mask(row))
        })
        .collect();
    let mut basis = Vec::new();
    let mut pairs = Vec::new();
    for (i, g) in candidate.iter().enumerate() {
        run.check()?;
        for k in 0..g.polynomial.len() {
            let term = g.polynomial.row(k);
            let support = mask(term);
            if leads
                .iter()
                .enumerate()
                .any(|(j, &(lead, m))| i != j && m & !support == 0 && divides(lead, term))
            {
                return Ok(false);
            }
        }
        update(candidate, &mut basis, &mut pairs, i)?;
    }
    let divisors = Divisors {
        elements: candidate,
        list: &basis,
    };
    for input in inputs {
        run.check()?;
        if !reduce(
            &ring,
            ORDER,
            super::plain(input.clone()),
            0,
            &divisors,
            None,
        )?
        .polynomial
        .is_zero()
        {
            return Ok(false);
        }
    }
    let width = first.polynomial.width;
    let degree = candidate
        .iter()
        .map(|e| e.polynomial.leading()[0])
        .max()
        .unwrap_or(0);
    // The Gebauer–Möller pairs suffice for Buchberger's criterion. For a
    // batch, each canceled column has a strictly lower triangular tail,
    // giving an exact standard representation when the residue is zero.
    if let Some(layout) = super::Layout::for_width(width, degree) {
        let keys: Vec<Vec<u64>> = candidate
            .iter()
            .map(|e| {
                e.polynomial
                    .exponents
                    .chunks_exact(width)
                    .map(|r| layout.pack(r))
                    .collect()
            })
            .collect();
        let mut prepared = basis.clone();
        prepared.sort_by_key(|d| candidate[d.element].polynomial.len());
        let divisions = Divisors {
            elements: candidate,
            list: &prepared,
        };
        while !pairs.is_empty() {
            let batch = super::matrix::take_batch(&mut pairs);
            if let Some(plan) =
                super::matrix::prepare(&ring, layout, width, &divisions, &keys, &batch)?
            {
                if !plan.verify(&ring, candidate)? {
                    return Ok(false);
                }
            } else if !verify_pairs(batch, candidate, &divisors, &ring, run)? {
                return Ok(false);
            }
        }
        return Ok(true);
    }
    verify_pairs(pairs, candidate, &divisors, &ring, run)
}

fn verify_pairs(
    pairs: Vec<crate::groebner::pairs::Pair>,
    candidate: &[Element<Integer>],
    divisors: &Divisors<'_, Integer>,
    ring: &Integers<'_>,
    run: &Run,
) -> Result<bool, PolynomialError> {
    let mut a = Vec::new();
    let mut b = Vec::new();
    // The Gebauer–Möller criteria discard only pairs whose standard
    // representations follow from the remaining pairs or the product criterion.
    for pair in pairs {
        run.check()?;
        let f = &candidate[pair.first].polynomial;
        let g = &candidate[pair.second].polynomial;
        quotient_into(&pair.lcm, f.leading(), &mut a);
        quotient_into(&pair.lcm, g.leading(), &mut b);
        let (scale, multiplier) = ring.elimination(&f.coefficients[0], &g.coefficients[0])?;
        let s = combine(
            ring,
            ORDER,
            scale.as_ref(),
            &f.shifted(&a)?,
            0,
            true,
            &multiplier,
            &b,
            g,
        )?;
        if !s.is_zero()
            && !reduce(ring, ORDER, super::plain(s), 0, divisors, None)?
                .polynomial
                .is_zero()
        {
            return Ok(false);
        }
    }
    Ok(true)
}

pub(super) fn dehomogenize(
    mut basis: Vec<Element<Integer>>,
    run: &Run,
) -> Result<Vec<Sparse<Integer>>, PolynomialError> {
    for g in &mut basis {
        let len = g.polynomial.width;
        let mut projected = Sparse::with_capacity(len - 1, g.polynomial.len());
        let mut row = vec![0; len - 1];
        for (term, coefficient) in g
            .polynomial
            .exponents
            .chunks_exact(len)
            .zip(g.polynomial.coefficients.drain(..))
        {
            row[0] = term[0] - term[len - 1];
            row[1..].copy_from_slice(&term[1..len - 1]);
            projected.push(&row, coefficient);
        }
        g.polynomial = projected;
    }
    // Dehomogenization preserves the order of homogeneous terms, but
    // some projected leads can now be divisible or equal.
    let mut minimal: Vec<Divisor> = Vec::new();
    for (element, g) in basis.iter().enumerate() {
        let row = g.polynomial.leading();
        if minimal
            .iter()
            .any(|d| divides(basis[d.element].polynomial.leading(), row))
        {
            continue;
        }
        minimal.retain(|d| !divides(row, basis[d.element].polynomial.leading()));
        minimal.push(Divisor {
            element,
            mask: mask(row),
        });
    }
    Ok(interreduce(&Integers { run }, ORDER, &basis, &minimal)?
        .into_iter()
        .map(|g| g.polynomial)
        .collect())
}
