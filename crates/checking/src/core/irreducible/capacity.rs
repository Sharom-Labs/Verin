//! Check the fixed storage envelope of the integer replay kernels.

use verin_polynomials::IntegerPolynomial;

pub(crate) fn bounded(p: &IntegerPolynomial, length: usize, bits: u64) -> bool {
    let coefficients = p.coefficients();
    if coefficients.len() > length {
        return false;
    }
    let mut i = 0;
    while i < coefficients.len() {
        if coefficients[i].bit_length() > bits {
            return false;
        }
        i += 1;
    }
    true
}
