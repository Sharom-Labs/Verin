//! Positive integers as products of pairwise coprime atoms. An atom is a
//! prime when the factorization finished within the budget; otherwise a
//! leftover cofactor with no prime factor below [`TRIAL_BOUND`] that is not
//! a perfect power. Every step only regroups factors, so values are exact
//! whether or not an atom is prime; only canonicity depends on finishing.

use std::sync::OnceLock;

use cedar_arithmetic::{Integer, Rational};
use cedar_kernel::{Ctx, Error, ErrorKind};
use cedar_number_theory::{NumberTheoryError, factor_u64, gcd_u64, remainder_u64};

/// Trial division beyond 64 bits uses the primes below this bound. A
/// cofactor below the bound squared is then prime, and one that fits in 64
/// bits is factored completely.
pub const TRIAL_BOUND: u64 = 1 << 16;

/// One atom and its total exponent.
pub struct Atom {
    pub value: Integer,
    pub exponent: Rational,
    pub prime: bool,
}

/// Pairwise coprime atoms with exponents, built up item by item.
#[derive(Default)]
pub struct Atoms {
    pub list: Vec<Atom>,
}

impl Atoms {
    /// Adds `value^exponent` for a positive integer `value`.
    pub fn add(
        &mut self,
        ctx: &Ctx<'_>,
        value: &Integer,
        exponent: &Rational,
    ) -> Result<(), Error> {
        for (atom, multiplicity, prime) in factor(ctx, value)? {
            let scaled = exponent.multiply(&small(multiplicity), ctx.run())?;
            self.insert(ctx, atom, scaled, prime)?;
        }
        Ok(())
    }

    /// Merges an atom, refining by greatest common divisors until all atoms
    /// are pairwise coprime (two primes are coprime unless equal).
    fn insert(
        &mut self,
        ctx: &Ctx<'_>,
        value: Integer,
        exponent: Rational,
        prime: bool,
    ) -> Result<(), Error> {
        let mut pending = vec![(value, exponent, prime)];
        'pending: while let Some((value, exponent, prime)) = pending.pop() {
            ctx.check()?;
            if value == Integer::ONE {
                continue;
            }
            for index in 0..self.list.len() {
                let other = &mut self.list[index];
                if other.value == value {
                    other.exponent = other.exponent.add(&exponent, ctx.run())?;
                    continue 'pending;
                }
                if prime && other.prime {
                    continue;
                }
                let common = other.value.gcd(&value, ctx.run())?;
                if common == Integer::ONE {
                    continue;
                }
                let other = self.list.swap_remove(index);
                let common_prime =
                    (prime && common == value) || (other.prime && common == other.value);
                let rest = quotient(ctx, &other.value, &common)?;
                pending.push((rest, other.exponent.clone(), false));
                pending.push((common.clone(), other.exponent, common_prime));
                let rest = quotient(ctx, &value, &common)?;
                pending.push((rest, exponent.clone(), false));
                pending.push((common, exponent, common_prime));
                continue 'pending;
            }
            self.list.push(Atom {
                value,
                exponent,
                prime,
            });
        }
        Ok(())
    }
}

fn small(value: u32) -> Rational {
    Rational::from_integer(Integer::from_u64(u64::from(value)))
}

fn quotient(ctx: &Ctx<'_>, value: &Integer, divisor: &Integer) -> Result<Integer, Error> {
    let (quotient, _) = value.divide_floor(divisor, ctx.run())?;
    Ok(quotient)
}

pub fn to_u64(value: &Integer) -> Option<u64> {
    if value.is_negative() {
        return None;
    }
    let limbs = value.magnitude_limbs();
    match limbs.len() {
        0 => Some(0),
        1 => Some(limbs[0]),
        _ => None,
    }
}

/// `(atom, multiplicity, prime)` with the product of `atom^multiplicity`
/// equal to `value > 0`.
fn factor(ctx: &Ctx<'_>, value: &Integer) -> Result<Vec<(Integer, u32, bool)>, Error> {
    if let Some(small) = to_u64(value) {
        return factor_word(ctx, small, Vec::new());
    }
    let mut found = Vec::new();
    let mut remaining = value.clone();
    for &(product, first, last) in prime_groups() {
        if gcd_u64(remainder_u64(&remaining, product), product) == 1 {
            continue;
        }
        ctx.check()?;
        for &prime in &primes()[first..last] {
            let divisor = Integer::from_u64(prime);
            let mut multiplicity = 0;
            while remainder_u64(&remaining, prime) == 0 {
                remaining = quotient(ctx, &remaining, &divisor)?;
                multiplicity += 1;
            }
            if multiplicity > 0 {
                found.push((divisor, multiplicity, true));
            }
        }
        if let Some(small) = to_u64(&remaining) {
            return factor_word(ctx, small, found);
        }
    }
    match cedar_number_theory::perfect_power(&remaining, ctx.run())? {
        Some((root, exponent)) => found.push((root, exponent, false)),
        None => found.push((remaining, 1, false)),
    }
    Ok(found)
}

fn factor_word(
    ctx: &Ctx<'_>,
    value: u64,
    mut found: Vec<(Integer, u32, bool)>,
) -> Result<Vec<(Integer, u32, bool)>, Error> {
    if value == 1 {
        return Ok(found);
    }
    let factorization = factor_u64(value, ctx.run()).map_err(|error| match error {
        NumberTheoryError::Interrupted(interrupt) => Error::from(interrupt),
        _ => Error::new(ErrorKind::Internal, "factorization of zero"),
    })?;
    for &(prime, multiplicity) in factorization.factors() {
        found.push((Integer::from_u64(prime), multiplicity, true));
    }
    Ok(found)
}

/// The odd and even primes below [`TRIAL_BOUND`].
fn primes() -> &'static [u64] {
    static PRIMES: OnceLock<Vec<u64>> = OnceLock::new();
    PRIMES.get_or_init(|| {
        let bound = TRIAL_BOUND as usize;
        let mut composite = vec![false; bound];
        let mut primes = Vec::new();
        for candidate in 2..bound {
            if composite[candidate] {
                continue;
            }
            primes.push(candidate as u64);
            let mut multiple = candidate * candidate;
            while multiple < bound {
                composite[multiple] = true;
                multiple += candidate;
            }
        }
        primes
    })
}

/// Runs of consecutive primes with their product below 2^64: one remainder
/// per run screens a large integer for all of them at once.
fn prime_groups() -> &'static [(u64, usize, usize)] {
    static GROUPS: OnceLock<Vec<(u64, usize, usize)>> = OnceLock::new();
    GROUPS.get_or_init(|| {
        let primes = primes();
        let mut groups = Vec::new();
        let mut first = 0;
        while first < primes.len() {
            let mut product = primes[first];
            let mut last = first + 1;
            while last < primes.len() {
                let Some(next) = product.checked_mul(primes[last]) else {
                    break;
                };
                product = next;
                last += 1;
            }
            groups.push((product, first, last));
            first = last;
        }
        groups
    })
}
