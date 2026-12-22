//! Word-prime arithmetic and rational reconstruction shared by the
//! modular order conversions. Lifts only propose coefficients; each caller
//! decides its candidate exactly.

pub(super) mod reconstruct;
pub(super) mod word;

use verin_arithmetic::Integer;
use verin_execution::Run;
use verin_number_theory::Modulus;

use crate::PolynomialError;

/// Add one image at a new prime to Chinese remainder lifts modulo
/// `combined`, then multiply `combined` by the prime (Garner's step).
pub(super) fn accumulate(
    lifted: &mut [Integer],
    combined: &mut Integer,
    image: &[u64],
    field: Modulus,
    run: &Run,
) -> Result<(), PolynomialError> {
    let p = field.value();
    // Residues of the growing lifts dominate for long lifts: reduce limbs
    // by a precomputed reciprocal instead of 128-bit division.
    let word = word::Field::new(p);
    let inverse = field
        .inverse(word.residue(combined))
        .expect("distinct primes");
    for (r, &a) in lifted.iter_mut().zip(image) {
        let delta = field.subtract(a, word.residue(r));
        if delta != 0 {
            let digit = word.reduce(delta * inverse);
            *r = r.add(&combined.multiply(&Integer::from_u64(digit), run)?);
        }
    }
    combined.multiply_assign(&Integer::from_u64(p), run)?;
    Ok(())
}
