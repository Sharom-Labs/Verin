//! Splitting off the factors of order one.
//!
//! Right factors of order one are the exponential solutions; left factors
//! of order one are the right ones of the adjoint. An operator of order two
//! or three without either is irreducible over the field of constants. A
//! factor of order two of an operator of order four or more is not looked
//! for, and the answer says so.

use verin_kernel::Error;

use super::{Operator, adjoint, divide_right, exponential_solutions, monic};
use crate::field::{ConstantField, FunctionField};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Irreducibility {
    /// Over the field of constants in use.
    Proved,
    NotDecided,
}

#[derive(Clone, Debug)]
pub struct Factor<E> {
    pub operator: Operator<E>,
    pub irreducible: Irreducibility,
}

/// Monic factors whose product, in order, is the monic multiple of a
/// nonzero `operator`: the last one acts first on a solution.
pub fn factor<K: ConstantField>(
    f: &FunctionField<'_, K>,
    operator: &Operator<K::Element>,
) -> Result<Vec<Factor<K::Element>>, Error> {
    let mut middle = monic(f, operator)?;
    let mut left = Vec::new();
    let mut right = Vec::new();
    let first_order = |operator: Operator<K::Element>| Factor {
        operator,
        irreducible: Irreducibility::Proved,
    };
    loop {
        f.check()?;
        if middle.order() == 0 {
            break;
        }
        if middle.order() == 1 {
            right.push(first_order(middle));
            break;
        }
        let found = exponential_solutions(f, &middle)?;
        if let Some(space) = found.spaces.first()
            && let Some(w) = space.logarithmic_derivatives(f)?.first()
        {
            let factor = Operator::first_order(f, w)?;
            let (quotient, remainder) = divide_right(f, &middle, &factor)?;
            if !remainder.is_zero() {
                return Err(crate::internal("an exponential solution gives no factor"));
            }
            right.push(first_order(factor));
            middle = quotient;
            continue;
        }
        let turned = adjoint(f, &middle)?;
        let other = exponential_solutions(f, &turned)?;
        if let Some(space) = other.spaces.first()
            && let Some(w) = space.logarithmic_derivatives(f)?.first()
        {
            // adjoint(middle) = q (D - w), so middle = adjoint(D - w) adjoint(q)
            // with adjoint(D - w) = -(D + w).
            let factor = Operator::first_order(f, w)?;
            let (quotient, remainder) = divide_right(f, &turned, &factor)?;
            if !remainder.is_zero() {
                return Err(crate::internal("an exponential solution gives no factor"));
            }
            left.push(first_order(monic(f, &adjoint(f, &factor)?)?));
            middle = monic(f, &adjoint(f, &quotient)?)?;
            continue;
        }
        let irreducible = if middle.order() <= 3 && found.complete && other.complete {
            Irreducibility::Proved
        } else {
            Irreducibility::NotDecided
        };
        right.push(Factor {
            operator: middle,
            irreducible,
        });
        break;
    }
    // `right` was found from the one that acts first.
    left.extend(right.into_iter().rev());
    Ok(left)
}
