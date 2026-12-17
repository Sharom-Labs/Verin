//! Pratt primality certificates (Pratt 1975) for `u64` primes.

use cedar_execution::Run;

use super::factor_u64;
use crate::NumberTheoryError;
use crate::modular::Modulus;
use crate::primality::is_prime_u64;

/// A proof that `prime` is prime by Lucas's theorem: `witness` has order
/// exactly `prime - 1` modulo `prime`, so the multiplicative group has
/// `prime - 1` elements. The certificate names every prime factor of
/// `prime - 1`, each with its own certificate. Checking needs only modular
/// powers, not the Miller–Rabin base theorem (Mathlib: `lucas_primality`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct PrattCertificate {
    prime: u64,
    witness: u64,
    factors: Vec<PrattCertificate>,
}

impl PrattCertificate {
    /// A certificate for `prime`, or `None` when it is not prime.
    pub fn new(prime: u64, run: &Run) -> Result<Option<PrattCertificate>, NumberTheoryError> {
        if !is_prime_u64(prime) {
            return Ok(None);
        }
        if prime == 2 {
            return Ok(Some(PrattCertificate {
                prime,
                witness: 1,
                factors: Vec::new(),
            }));
        }
        let Some(modulus) = Modulus::new(prime) else {
            return Ok(None);
        };
        let order = prime - 1;
        let factorization = factor_u64(order, run)?;
        let mut factors = Vec::new();
        let mut index = 0;
        while index < factorization.factors().len() {
            let (factor, _) = factorization.factors()[index];
            match PrattCertificate::new(factor, run)? {
                Some(certificate) => factors.push(certificate),
                None => return Ok(None),
            }
            index += 1;
        }
        let mut witness = 2;
        loop {
            run.check()?;
            if has_full_order(&modulus, witness, &factors) {
                break;
            }
            witness += 1;
        }
        Ok(Some(PrattCertificate {
            prime,
            witness,
            factors,
        }))
    }

    /// A claimed certificate from outside, unchecked: verify it with
    /// [`PrattCertificate::check`].
    pub fn from_parts(
        prime: u64,
        witness: u64,
        factors: Vec<PrattCertificate>,
    ) -> PrattCertificate {
        PrattCertificate {
            prime,
            witness,
            factors,
        }
    }

    pub fn prime(&self) -> u64 {
        self.prime
    }

    pub fn witness(&self) -> u64 {
        self.witness
    }

    /// Certificates for the distinct prime factors of `prime - 1`, in
    /// increasing order.
    pub fn factors(&self) -> &[PrattCertificate] {
        &self.factors
    }

    /// Whether the certificate proves its prime prime: the factors are
    /// strictly increasing, each sub-certificate checks, they account for
    /// all of `prime - 1`, and the witness has order exactly `prime - 1`.
    pub fn check(&self) -> bool {
        if self.prime < 2 {
            return false;
        }
        let mut remaining = self.prime - 1;
        let mut previous = 1;
        let mut index = 0;
        while index < self.factors.len() {
            let factor = &self.factors[index];
            if factor.prime <= previous
                || !factor.check()
                || !remaining.is_multiple_of(factor.prime)
            {
                return false;
            }
            while remaining.is_multiple_of(factor.prime) {
                remaining /= factor.prime;
            }
            previous = factor.prime;
            index += 1;
        }
        if remaining != 1 {
            return false;
        }
        match Modulus::new(self.prime) {
            Some(modulus) => has_full_order(&modulus, self.witness, &self.factors),
            None => false,
        }
    }
}

/// Whether `witness^(p-1) = 1` and `witness^((p-1)/q) ≠ 1` for each listed
/// prime `q` of `p - 1`.
fn has_full_order(modulus: &Modulus, witness: u64, factors: &[PrattCertificate]) -> bool {
    let order = modulus.value() - 1;
    let witness = modulus.reduce(witness);
    if modulus.power(witness, order) != modulus.reduce(1) {
        return false;
    }
    let mut index = 0;
    while index < factors.len() {
        if modulus.power(witness, order / factors[index].prime) == 1 {
            return false;
        }
        index += 1;
    }
    true
}
