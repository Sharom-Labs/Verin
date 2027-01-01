//! A solution of a recurrence with a right side that is a sum of
//! hypergeometric terms: for `g = r Π ρ`, look for `u Π ρ` with a rational
//! `u`. This contains the method of undetermined coefficients, with
//! resonance: a power of the index comes out of the degree bound.
//!
//! M. Petkovšek, H. S. Wilf, D. Zeilberger, A = B, 1996, section 8.9.

use verin_kernel::Error;

use super::Recurrence;
use super::rational_solutions::rational_solutions;
use crate::field::{ConstantField, ExtensionField, Field, FunctionField};
use crate::sequence::{Sequence, Term, lift};

#[derive(Clone, Debug)]
pub enum Particular<E> {
    Found(Sequence<E>),
    /// The term of the right side with this index has no such solution. A
    /// solution `u Π ρ` with rational `u` does not exist if `exhaustive`.
    NotFound {
        term: usize,
        exhaustive: bool,
    },
}

/// A solution made of the same products as the right side. The products of
/// the result start where those of `right` do.
pub fn particular_solution<K: ConstantField>(
    k: &K,
    recurrence: &Recurrence<K::Element>,
    right: &Sequence<K::Element>,
) -> Result<Particular<K::Element>, Error> {
    let mut terms = Vec::with_capacity(right.terms.len());
    for (index, term) in right.terms.iter().enumerate() {
        k.check()?;
        let extension = ExtensionField::new(k, &term.modulus)?;
        let functions = FunctionField::new(&extension);
        if functions.is_zero(&term.multiplier) {
            continue;
        }
        let lifted = recurrence
            .coefficients()
            .iter()
            .map(|a| lift(k, &extension, a))
            .collect::<Result<Vec<_>, _>>()?;
        let ratio = term.ratio(&functions)?;
        // Σ aᵢ ρ(n)⋯ρ(n+i-1) u(n+i) = r, written one index range higher
        // for every low coefficient that is zero; u is the same.
        let (twisted, multiplier) = Recurrence::new(lifted)?.twisted(&functions, &ratio)?;
        let scaled = functions.multiply(&functions.polynomial(&multiplier), &term.multiplier)?;
        let (reduced, low) = twisted.without_low_zeros(&extension)?;
        let scaled = crate::shift::shift_fraction(&functions, &scaled, -(low as i64))?;
        let solutions = rational_solutions(&functions, reduced.coefficients(), &[scaled])?;
        let Some((u, c)) = solutions
            .basis
            .iter()
            .find(|(_, c)| !extension.is_zero(&c[0]))
        else {
            return Ok(Particular::NotFound {
                term: index,
                exhaustive: !solutions.truncated,
            });
        };
        let scale = extension.inverse(&c[0])?;
        terms.push(Term {
            multiplier: functions.scale(u, &scale)?,
            ..term.clone()
        });
    }
    Ok(Particular::Found(Sequence {
        from: right.from,
        terms,
    }))
}
