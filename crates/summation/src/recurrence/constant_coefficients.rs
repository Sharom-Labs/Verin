//! Recurrences with constant coefficients: `nʲ tⁿ` for `j` below the
//! multiplicity of the root `t` of the characteristic polynomial.
//!
//! The roots stay exact: a term stands for all roots of an irreducible
//! factor, and nothing is solved by radicals. R. L. Graham, D. E. Knuth,
//! O. Patashnik, Concrete Mathematics, 2nd edition, 1994, section 7.3.

use verin_kernel::Error;

use super::Recurrence;
use crate::field::{ConstantField, ExtensionField, Field, FunctionField};
use crate::polynomial::Polynomial;
use crate::sequence::Term;

/// A basis of the solutions.
#[derive(Clone, Debug)]
pub struct ConstantCoefficientSolutions<E> {
    /// Linearly independent over the constants; as many as the order less
    /// `delay`.
    pub basis: Vec<Term<E>>,
    /// The multiplicity of the root zero: the first `delay` values of a
    /// solution are arbitrary and the formula does not cover them.
    pub delay: usize,
    /// Each irreducible factor of the characteristic polynomial but `t`,
    /// with its multiplicity.
    pub roots: Vec<(Polynomial<E>, usize)>,
}

/// The characteristic polynomial, when every coefficient is a constant.
pub fn characteristic_polynomial<K: Field>(
    k: &K,
    recurrence: &Recurrence<K::Element>,
) -> Option<Polynomial<K::Element>> {
    recurrence
        .coefficients()
        .iter()
        .all(|a| a.degree_or_zero() == 0)
        .then(|| {
            Polynomial::new(
                k,
                recurrence
                    .coefficients()
                    .iter()
                    .map(|a| a.coefficient(k, 0))
                    .collect(),
            )
        })
}

/// All solutions, or `None` when a coefficient depends on the index.
pub fn constant_coefficient_solutions<K: ConstantField>(
    k: &K,
    recurrence: &Recurrence<K::Element>,
) -> Result<Option<ConstantCoefficientSolutions<K::Element>>, Error> {
    let (recurrence, delay) = recurrence.without_low_zeros(k)?;
    let Some(characteristic) = characteristic_polynomial(k, &recurrence) else {
        return Ok(None);
    };
    let roots = k.factor(&characteristic)?;
    let one = Polynomial::constant(k, k.one());
    let mut basis = Vec::with_capacity(recurrence.order());
    for (modulus, multiplicity) in &roots {
        k.check()?;
        let extension = ExtensionField::new(k, modulus)?;
        let functions = FunctionField::new(&extension);
        let t = extension.generator()?;
        for power in 0..*multiplicity {
            let mut coefficient = extension.one();
            for index in 0..modulus.degree_or_zero() {
                if index > 0 {
                    coefficient = extension.multiply(&coefficient, &t)?;
                }
                basis.push(Term {
                    modulus: modulus.clone(),
                    numerator: one.clone(),
                    denominator: one.clone(),
                    multiplier: functions.polynomial(&Polynomial::monomial(
                        &extension,
                        coefficient.clone(),
                        power,
                    )),
                });
            }
        }
    }
    Ok(Some(ConstantCoefficientSolutions {
        basis,
        delay,
        roots,
    }))
}
