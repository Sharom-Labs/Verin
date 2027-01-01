//! An exact proof that homogeneous polynomials are a Gröbner basis of the
//! ideal of others, over any field of fractions, from the leading monomials
//! that one image of the ideal has.
//!
//! **Theorem.** Let `R` be a local domain with the field of fractions `K` and
//! the residue field `k`. Let `F` be homogeneous polynomials over `R` with the
//! images `F_k`, and let `G` be homogeneous polynomials over `K` such that
//!
//! 1. each element of `F` has the remainder 0 on division by `G`,
//! 2. `G` satisfies Buchberger's criterion, and
//! 3. the leading monomials of `G` are those of a Gröbner basis of `(F_k)`.
//!
//! Then `G` is a Gröbner basis of `(F)` over `K`.
//!
//! *Proof.* By 1, `(F) ⊆ (G)`. In degree `d` the space `(F)_d` is spanned by
//! the multiples of `F` by monomials, the rows of a matrix over `R`. Its rank
//! over `K` is at least that of its image over `k`: a minor whose image is
//! not 0 is not 0. So `dim (F)_d ≥ dim (F_k)_d`. By 3 that is the number of
//! monomials of degree `d` that the leading monomials of `G` divide, which by
//! 2 is `dim (G)_d`. Hence `(F)_d = (G)_d`. ∎
//!
//! This is the argument of Arnold ("Modular algorithms for computing Gröbner
//! bases", J. Symbolic Computation 35, 2003, theorem 7.1) with another ring.
//! It needs no luck: a bad prime or a bad evaluation point has other leading
//! monomials than `(F)`, and then no `G` passes all three tests. The rings are
//!
//! - for the rationals, the integers localized at a prime `p`;
//! - for a number field `Q[z]/(m)`, the ring `Z_(p)[z]/(m)` localized at a
//!   maximal ideal. It need not be the whole ring of integers, and `p` may
//!   divide the discriminant, but not the leading coefficient of `m`;
//! - for rational functions `Q(a)`, the ring `Z[a]` localized at the ideal of
//!   `p` and of `a_i - c_i` for the evaluation point `c`.
//!
//! The proof relies on F4 in the residue field for the leading monomials in
//! 3. In Lean the theorem needs that a matrix over `R` with an invertible
//! minor over `k` has one over `K` (`RingHom.map_det`), and equal dimensions
//! of nested spaces (`Submodule.eq_of_le_of_finrank_eq`). Test 2 is the
//! hypothesis of the theorem `buchberger` of Verin's own library.

use crate::{MonomialOrder, PolynomialError};

use super::buchberger::interreduce;
use super::coefficients::Coefficients;
use super::pairs::{Pair, update};
use super::reduction::plain;
use super::reduction::{Divisor, Divisors, Element, reduce};
use super::sparse::{Sparse, combine, divides, mask, quotient_into};

/// Tests 1 and 2 of the theorem, exactly. The polynomials are homogeneous,
/// and their terms decrease in `order`. The caller is responsible for 3.
pub(super) fn is_basis_of<R: Coefficients>(
    ring: &R,
    order: MonomialOrder,
    inputs: &[Sparse<R::Value>],
    candidate: &[Element<R::Value>],
) -> Result<bool, PolynomialError> {
    let mut basis = Vec::new();
    let mut pairs = Vec::new();
    for (index, element) in candidate.iter().enumerate() {
        ring.run().check()?;
        if element.polynomial.is_zero() {
            return Ok(false);
        }
        update(candidate, &mut basis, &mut pairs, index)?;
    }
    let divisors = Divisors {
        elements: candidate,
        list: &basis,
    };
    for input in inputs {
        if !vanishes(ring, order, input.clone(), &divisors)? {
            return Ok(false);
        }
    }
    // Those of the least degree first: a wrong candidate fails early.
    pairs.sort_by_key(|pair: &Pair| pair.lcm[0]);
    let (mut left, mut right) = (Vec::new(), Vec::new());
    for pair in &pairs {
        ring.run().check()?;
        let f = &candidate[pair.first].polynomial;
        let g = &candidate[pair.second].polynomial;
        quotient_into(&pair.lcm, f.leading(), &mut left);
        quotient_into(&pair.lcm, g.leading(), &mut right);
        let (scale, multiplier) = ring.elimination(&f.coefficients[0], &g.coefficients[0])?;
        let difference = combine(
            ring,
            order,
            scale.as_ref(),
            &f.shifted(&left)?,
            0,
            true,
            &multiplier,
            &right,
            g,
        )?;
        if !vanishes(ring, order, difference, &divisors)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn vanishes<R: Coefficients>(
    ring: &R,
    order: MonomialOrder,
    polynomial: Sparse<R::Value>,
    divisors: &Divisors<'_, R::Value>,
) -> Result<bool, PolynomialError> {
    if polynomial.is_zero() {
        return Ok(true);
    }
    ring.run().check()?;
    let remainder = reduce(ring, order, plain(polynomial), 0, divisors, None)?;
    Ok(remainder.polynomial.is_zero())
}

/// The polynomial with powers of a new, last variable that give all terms the
/// same degree. The order of the terms is right for the packed layout of
/// homogeneous polynomials. For [`compare`](super::sparse::compare) it is
/// right in the lexicographic and in the graded reverse lexicographic order.
/// In the graded lexicographic one the comparison of two monomials of the
/// same degree would have to begin with the new variable, which it does not.
pub(super) fn homogeneous<V: Clone>(polynomial: &Sparse<V>) -> Sparse<V> {
    let rows = 0..polynomial.len();
    let top = rows.clone().map(|index| polynomial.row(index)[0]).max();
    let top = top.unwrap_or(0);
    let width = polynomial.width + 1;
    let mut result = Sparse::with_capacity(width, polynomial.len());
    let mut row = vec![0; width];
    for index in rows {
        let own = polynomial.row(index);
        row[..width - 1].copy_from_slice(own);
        row[0] = top;
        row[width - 1] = top - own[0];
        result.push(&row, polynomial.coefficients[index].clone());
    }
    result
}

/// The reduced basis of an ideal from a homogeneous basis of the ideal of its
/// homogeneous generators: the last variable becomes 1. The leading monomials
/// only lose their power of it in the two orders that [`homogeneous`] names, so
/// the result is a basis; then it is made minimal and reduced.
pub(super) fn dehomogenized<R: Coefficients>(
    ring: &R,
    order: MonomialOrder,
    basis: &[Element<R::Value>],
) -> Result<Vec<Sparse<R::Value>>, PolynomialError> {
    let mut elements: Vec<Element<R::Value>> = Vec::with_capacity(basis.len());
    for element in basis {
        let polynomial = &element.polynomial;
        let width = polynomial.width - 1;
        let mut result = Sparse::with_capacity(width, polynomial.len());
        for index in 0..polynomial.len() {
            let mut row = polynomial.row(index).to_vec();
            row[0] -= row[width];
            row.truncate(width);
            result.push(&row, polynomial.coefficients[index].clone());
        }
        elements.push(plain(result));
    }
    reduced(ring, order, elements)
}

/// The reduced basis from any basis without zeros, by decreasing leading
/// monomial.
pub(super) fn reduced<R: Coefficients>(
    ring: &R,
    order: MonomialOrder,
    mut elements: Vec<Element<R::Value>>,
) -> Result<Vec<Sparse<R::Value>>, PolynomialError> {
    // By increasing degree, a divisor comes before its proper multiples.
    elements.sort_by_key(|element| element.polynomial.leading()[0]);
    let mut minimal: Vec<Divisor> = Vec::new();
    for (index, element) in elements.iter().enumerate() {
        ring.run().check()?;
        let lead = element.polynomial.leading();
        let redundant = minimal
            .iter()
            .any(|other| divides(elements[other.element].polynomial.leading(), lead));
        if !redundant {
            minimal.push(Divisor {
                element: index,
                mask: mask(lead),
            });
        }
    }
    let reduced = interreduce(ring, order, &elements, &minimal)?;
    Ok(reduced.into_iter().map(|g| g.polynomial).collect())
}
