//! The operator of the products of two solutions.

use verin_kernel::Error;

use super::Operator;
use crate::field::{Field, Fraction, FunctionField};

/// The symmetric square of `z'' = r z`, `D³ - 4 r D - 2 r'`: its solutions
/// are spanned by the products of two solutions.
pub fn symmetric_square<K: Field>(
    f: &FunctionField<'_, K>,
    r: &Fraction<K::Element>,
) -> Result<Operator<K::Element>, Error> {
    let k = f.constants;
    Ok(Operator::new(
        f,
        vec![
            f.scale(&f.derivative(r)?, &k.integer(-2)?)?,
            f.scale(r, &k.integer(-4)?)?,
            f.zero(),
            f.one(),
        ],
    ))
}
