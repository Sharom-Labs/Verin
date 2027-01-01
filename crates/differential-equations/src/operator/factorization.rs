//! An operator as a product of irreducible ones.
//!
//! Right factors of order one are the exponential solutions; left factors
//! of order one are the right ones of the adjoint. Without either, an
//! operator of order two or three is irreducible over the field of
//! constants. For a higher order the right factors of the orders between
//! come from [`right_factor`]. The smallest order is tried first, so that a
//! factor is irreducible when all smaller orders were excluded.

use verin_kernel::Error;

use super::{
    Operator, RightFactor, adjoint, divide_right, exponential_solutions, monic, right_factor,
};
use crate::field::{ConstantField, Field, FunctionField};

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
        let mut all_excluded = found.complete && other.complete;
        let mut next = None;
        for order in 2..middle.order().saturating_sub(1) {
            match right_factor(f, &middle, order)? {
                RightFactor::Found(factor) => {
                    next = Some(factor);
                    break;
                }
                RightFactor::None => {}
                RightFactor::Open => all_excluded = false,
            }
        }
        let irreducible = if all_excluded {
            Irreducibility::Proved
        } else {
            Irreducibility::NotDecided
        };
        if let Some(factor) = next {
            let (quotient, remainder) = divide_right(f, &middle, &factor)?;
            if !remainder.is_zero() {
                return Err(crate::internal("a right factor does not divide"));
            }
            right.push(Factor {
                operator: factor,
                irreducible,
            });
            middle = quotient;
            continue;
        }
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
