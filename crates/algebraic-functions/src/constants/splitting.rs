//! A number field that contains all roots of given polynomials over the base.

use super::factoring::{factor_over, with_square_free_norm};
use crate::error::Result;
use crate::field::{AlgebraicExtension, BaseField, Field};
use crate::polynomial::Polynomial;

pub struct Splitting<K: Field> {
    pub field: AlgebraicExtension<K>,
    /// `roots[i]`: the roots of the polynomial `i`.
    pub roots: Vec<Vec<Polynomial<K::Element>>>,
}

/// The splitting field of irreducible polynomials over the base, built one root at
/// a time with a primitive element; `Err` with the degree of a field it
/// would need, when that is above `limit`.
///
/// For an irreducible factor `p` over the field `ℚ(s)` and a shift with a
/// square-free norm `N` of `p(z − c s)`, `N` is irreducible over the base and is
/// the minimal polynomial of `α + c s` for a root `α` of `p`, which
/// generates `ℚ(s, α)`.
pub fn splitting_field<K: BaseField>(
    base: &K,
    polynomials: &[Polynomial<K::Element>],
    limit: usize,
) -> Result<std::result::Result<Splitting<K>, usize>> {
    let mut field = AlgebraicExtension::trivial(base.clone());
    'extend: loop {
        let mut roots = Vec::with_capacity(polynomials.len());
        for p in polynomials {
            let mut of_polynomial = Vec::with_capacity(p.degree_or_zero());
            for factor in factor_over(&field, &field.embed_polynomial(p))? {
                if factor.degree() != Some(1) {
                    let needed = field.degree() * factor.degree_or_zero();
                    if needed > limit {
                        return Ok(Err(needed));
                    }
                    let shifted = with_square_free_norm(&field, &factor)?;
                    field = AlgebraicExtension::new(base.clone(), &shifted.norm)?;
                    continue 'extend;
                }
                of_polynomial.push(field.negate(&factor.coefficient(&field, 0))?);
            }
            roots.push(of_polynomial);
        }
        return Ok(Ok(Splitting { field, roots }));
    }
}
