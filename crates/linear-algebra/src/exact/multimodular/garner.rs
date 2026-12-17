//! Reconstruction from residues modulo distinct primes (Garner's
//! mixed-radix method), with the constants that depend only on the primes
//! computed once, so many entries reconstruct cheaply.

use cedar_execution::{Interrupt, Run};
use cedar_kernel::Integer;
use cedar_number_theory::Modulus;

/// The primes, `(p_0 ⋯ p_{i-1})⁻¹ mod p_i` for each `i`, and their product.
pub(crate) struct Garner {
    moduli: Vec<Modulus>,
    inverses: Vec<u64>,
    product: Integer,
}

impl Garner {
    /// For distinct primes (in any order).
    pub(crate) fn new(primes: &[u64], run: &Run) -> Result<Garner, Interrupt> {
        let moduli: Vec<Modulus> = primes
            .iter()
            .map(|&prime| Modulus::new(prime).expect("a prime is a modulus"))
            .collect();
        let mut inverses = Vec::with_capacity(primes.len());
        let mut product = Integer::ONE;
        for (index, modulus) in moduli.iter().enumerate() {
            run.check()?;
            let mut prefix = 1 % modulus.value();
            for &earlier in &primes[..index] {
                prefix = modulus.multiply(prefix, modulus.reduce(earlier));
            }
            inverses.push(
                modulus
                    .inverse(prefix)
                    .expect("distinct primes are coprime"),
            );
            product = product.multiply(&Integer::from_u64(modulus.value()), run)?;
        }
        Ok(Garner {
            moduli,
            inverses,
            product,
        })
    }

    /// The integer in `(-M/2, M/2]` (`M` the product of the primes) whose
    /// residue modulo prime `i` is `residue(i)`.
    pub(crate) fn reconstruct(
        &self,
        residue: impl Fn(usize) -> u64,
        run: &Run,
    ) -> Result<Integer, Interrupt> {
        run.check()?;
        let count = self.moduli.len();
        // Mixed-radix digits: x = d_0 + d_1 p_0 + d_2 p_0 p_1 + ...
        let mut digits: Vec<u64> = Vec::with_capacity(count);
        for index in 0..count {
            run.check()?;
            let modulus = &self.moduli[index];
            let mut partial = 0;
            for earlier in (0..index).rev() {
                let scaled =
                    modulus.multiply(partial, modulus.reduce(self.moduli[earlier].value()));
                partial = modulus.add(scaled, modulus.reduce(digits[earlier]));
            }
            let difference = modulus.subtract(modulus.reduce(residue(index)), partial);
            digits.push(modulus.multiply(difference, self.inverses[index]));
        }
        let mut value = Integer::ZERO;
        for index in (0..count).rev() {
            value = value
                .multiply(&Integer::from_u64(self.moduli[index].value()), run)?
                .add(&Integer::from_u64(digits[index]));
        }
        // Symmetric range: subtract the product when value > product / 2.
        if value.shift_left(1) > self.product {
            value = value.subtract(&self.product);
        }
        Ok(value)
    }
}
