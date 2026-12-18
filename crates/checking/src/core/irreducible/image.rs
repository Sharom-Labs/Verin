//! Check a proposed image over the prime field without trusting the
//! converter's machine-word remainder implementation.

use verin_arithmetic::{ArithmeticError, Integer};
use verin_execution::Run;
use verin_polynomials::{IntegerPolynomial, ModularPolynomial};

pub(crate) fn matches(
    source: &IntegerPolynomial,
    image: &ModularPolynomial,
    characteristic: u64,
    run: &Run,
) -> Result<bool, ArithmeticError> {
    if characteristic < 2 || image.modulus().value() != characteristic {
        return Ok(false);
    }
    let source = source.coefficients();
    let image = image.coefficients();
    if image.len() > source.len() {
        return Ok(false);
    }
    if !image.is_empty() && image[image.len() - 1] == 0 {
        return Ok(false);
    }
    let field = Integer::from_u64(characteristic);
    let mut i = 0;
    let mut matches = true;
    while matches && i < source.len() {
        let (_, rem) = source[i].divide_floor(&field, run)?;
        let residue = if i < image.len() { image[i] } else { 0 };
        matches = residue < characteristic && rem == Integer::from_u64(residue);
        i += 1;
    }
    Ok(matches)
}
