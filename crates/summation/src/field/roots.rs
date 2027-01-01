//! Roots in the field of a polynomial over it.

use verin_kernel::Error;

use super::ConstantField;
use crate::polynomial::Polynomial;

/// The distinct roots of a nonzero `p` that lie in the field, and whether
/// `p` has other roots, in an extension.
pub fn roots<K: ConstantField>(
    k: &K,
    p: &Polynomial<K::Element>,
) -> Result<(Vec<K::Element>, bool), Error> {
    let mut found = Vec::new();
    let mut others = false;
    for (factor, _) in k.factor(p)? {
        if factor.degree() == Some(1) {
            found.push(k.negate(&factor.coefficient(k, 0))?);
        } else {
            others = true;
        }
    }
    Ok((found, others))
}

/// The distinct integer roots of a nonzero `p`, ascending.
///
/// A root that is an integer only for special values of the parameters is
/// not one: the answer is the generic one.
pub fn integer_roots<K: ConstantField>(
    k: &K,
    p: &Polynomial<K::Element>,
) -> Result<Vec<i64>, Error> {
    let mut found: Vec<i64> = roots(k, p)?
        .0
        .iter()
        .filter_map(|root| k.integer_value(root))
        .collect();
    found.sort_unstable();
    Ok(found)
}
