//! Matrix powers with large coefficients, computed modulo primes and
//! recombined by the Chinese remainder theorem.
//!
//! Every entry of `N^k` (`N` an `n × n` matrix of polynomials over the
//! Gaussian integers) has coefficients whose real and imaginary parts are
//! at most `r^(k−1) · s` in absolute value, where `s` is the largest
//! entry's 1-norm (the sum of `|re| + |im|` over its coefficients) and
//! `r` is the largest row sum of the entry norms. The entry 1-norm is
//! submultiplicative; multiplying by `N` on the left grows the largest
//! entry norm by at most `r`. Modulo a prime `p ≡ 3 (mod 4)` below
//! `2^31`, `ℤ[ⅈ]/p` is a field. The products fit in 62 bits and
//! accumulate in 128-bit slots with one reduction per coefficient, and the
//! symmetric residues modulo the primes' product (more than twice the
//! bound) are exactly the coefficients.

use verin_execution::Run;
use verin_kernel::{Error, Integer};

use super::gaussian::Gaussian;
use super::polynomial::{Layout, Polynomial};
use super::wide::Wide;

/// Primes `p ≡ 3 (mod 4)` just below `2^31`, largest first.
const PRIMES: [u64; 48] = [
    2147483647, 2147483587, 2147483579, 2147483563, 2147483543, 2147483423, 2147483399, 2147483323,
    2147483179, 2147483171, 2147483123, 2147483059, 2147482951, 2147482943, 2147482867, 2147482859,
    2147482819, 2147482811, 2147482763, 2147482739, 2147482663, 2147482591, 2147482583, 2147482507,
    2147482367, 2147482343, 2147482327, 2147482291, 2147482231, 2147482223, 2147482091, 2147482063,
    2147481967, 2147481907, 2147481899, 2147481883, 2147481863, 2147481827, 2147481811, 2147481571,
    2147481563, 2147481499, 2147481491, 2147481487, 2147481367, 2147481359, 2147481311, 2147481283,
];

/// The largest key space served (dense 128-bit accumulators).
const SPACE_LIMIT: u64 = 1 << 16;

/// A polynomial modulo a prime: `(key, re, im)`, residues in `[0, p)`.
type Residues = Vec<(u64, u64, u64)>;

/// `base^exponent` (`exponent ≥ 2`), or `None` when the bound needs more
/// primes than listed or the key space is too large.
pub(crate) fn power(
    layout: &Layout,
    n: usize,
    base: &[Polynomial],
    exponent: u64,
    run: &Run,
) -> Result<Option<Vec<Polynomial>>, Error> {
    if layout.space > SPACE_LIMIT {
        return Ok(None);
    }
    let Some(bound) = twice_coefficient_bound(n, base, exponent, run)? else {
        return Ok(None);
    };
    // Coefficients that fit in 128 bits are cheaper directly.
    if bound.bit_length() <= 120 {
        return Ok(None);
    }
    let mut modulus = Integer::ONE;
    let mut count = 0;
    for &prime in &PRIMES {
        modulus = modulus.multiply(&Integer::from_u64(prime), run)?;
        count += 1;
        if modulus > bound {
            break;
        }
    }
    if modulus <= bound {
        return Ok(None);
    }
    let primes = &PRIMES[..count];
    let mut images = Vec::with_capacity(count);
    for &prime in primes {
        run.check()?;
        // Terms keep the polynomial's decreasing key order.
        let reduced: Vec<Residues> = base.iter().map(|entry| reduce(entry, prime)).collect();
        images.push(Field::new(prime, layout.space as usize).power(n, reduced, exponent, run)?);
    }
    let crt = Recombination::new(primes, modulus, run)?;
    let mut result = Vec::with_capacity(n * n);
    for index in 0..n * n {
        result.push(crt.combine(&images, index, run)?);
    }
    Ok(Some(result))
}

/// Twice the coefficient bound, or `None` if it cannot fit below the
/// product of the available primes.
fn twice_coefficient_bound(
    n: usize,
    base: &[Polynomial],
    exponent: u64,
    run: &Run,
) -> Result<Option<Integer>, Error> {
    if n == 0 {
        return Ok(None);
    }
    let mut largest = Integer::ZERO;
    let mut row_norm = Integer::ZERO;
    for row in base.chunks_exact(n) {
        let mut sum = Integer::ZERO;
        for entry in row {
            let mut norm = Integer::ZERO;
            for (_, value) in &entry.terms {
                norm = norm.add(&value.re.to_integer().abs());
                norm = norm.add(&value.im.to_integer().abs());
            }
            sum = sum.add(&norm);
            largest = largest.max(norm);
        }
        row_norm = row_norm.max(sum);
    }
    // A cheap upper bound avoids constructing the exact bound when the
    // coefficients are already small enough for direct powering.
    let power_bits = (exponent - 1).saturating_mul(row_norm.bit_length());
    if row_norm <= Integer::ONE || power_bits.saturating_add(largest.bit_length() + 1) <= 120 {
        return Ok(None);
    }
    // Use a lower bound on the size of this estimate to rule out enormous
    // exponents without ever building `r^(k−1)`. Every prime is < 2^31.
    if (exponent - 1).saturating_mul(row_norm.bit_length() - 1) >= 31 * PRIMES.len() as u64 {
        return Ok(None);
    }
    // Since r ≥ 2, the size check bounds the exponent by 31·PRIMES.len().
    let power = row_norm.power((exponent - 1) as u32, run)?;
    let bound = power.multiply(&largest, run)?;
    Ok(Some(bound.add(&bound)))
}

fn residue(value: &Wide, prime: u64) -> u64 {
    match value {
        Wide::Small(small) => small.rem_euclid(i128::from(prime)) as u64,
        Wide::Big(big) => verin_number_theory::remainder_u64(big, prime),
    }
}

fn reduce(polynomial: &Polynomial, prime: u64) -> Residues {
    polynomial
        .terms
        .iter()
        .map(|(key, value)| (*key, residue(&value.re, prime), residue(&value.im, prime)))
        .filter(|&(_, re, im)| re != 0 || im != 0)
        .collect()
}

/// Arithmetic in `ℤ[ⅈ]/p` on polynomials, with dense accumulators.
struct Field {
    prime: u64,
    real: Vec<u128>,
    imaginary: Vec<u128>,
    marked: Vec<bool>,
    touched: Vec<u64>,
}

impl Field {
    fn new(prime: u64, space: usize) -> Field {
        Field {
            prime,
            real: vec![0; space],
            imaginary: vec![0; space],
            marked: vec![false; space],
            touched: Vec::new(),
        }
    }

    fn power(
        &mut self,
        n: usize,
        base: Vec<Residues>,
        exponent: u64,
        run: &Run,
    ) -> Result<Vec<Residues>, Error> {
        let mut square = base;
        let mut result: Option<Vec<Residues>> = None;
        let mut remaining = exponent;
        loop {
            if remaining & 1 == 1 {
                result = Some(match result {
                    None => square.clone(),
                    Some(current) => self.product(n, &current, &square, run)?,
                });
            }
            remaining >>= 1;
            if remaining == 0 {
                break;
            }
            square = self.product(n, &square, &square, run)?;
        }
        Ok(result.unwrap_or(square))
    }

    fn product(
        &mut self,
        n: usize,
        left: &[Residues],
        right: &[Residues],
        run: &Run,
    ) -> Result<Vec<Residues>, Error> {
        let p = self.prime;
        let mut result = Vec::with_capacity(n * n);
        for row in 0..n {
            run.check()?;
            for column in 0..n {
                for k in 0..n {
                    for &(left_key, a, b) in &left[row * n + k] {
                        for &(right_key, c, d) in &right[k * n + column] {
                            let key = (left_key + right_key) as usize;
                            if !self.marked[key] {
                                self.marked[key] = true;
                                self.touched.push(key as u64);
                            }
                            // (a + bⅈ)(c + dⅈ) = (ac − bd) + (ad + bc)ⅈ, with
                            // Use b·(p − d) for −bd. Even at d = 0 the extra
                            // multiple of p disappears at the final reduction.
                            // Each sum of two products fits in 63 bits.
                            self.real[key] += u128::from(a * c + b * (p - d));
                            self.imaginary[key] += u128::from(a * d + b * c);
                        }
                    }
                }
                result.push(self.take());
            }
        }
        Ok(result)
    }

    fn take(&mut self) -> Residues {
        let p = u128::from(self.prime);
        let mut terms = Vec::with_capacity(self.touched.len());
        for key in self.touched.drain(..) {
            let index = key as usize;
            self.marked[index] = false;
            let re = (std::mem::take(&mut self.real[index]) % p) as u64;
            let im = (std::mem::take(&mut self.imaginary[index]) % p) as u64;
            if re != 0 || im != 0 {
                terms.push((key, re, im));
            }
        }
        terms.sort_unstable_by_key(|term| std::cmp::Reverse(term.0));
        terms
    }
}

/// Garner's mixed-radix recombination for a fixed list of primes.
struct Recombination<'p> {
    primes: &'p [u64],
    /// `(p_0 ··· p_(i−1))^(−1) mod p_i`.
    inverses: Vec<u64>,
    /// The product of all primes, and half of it.
    modulus: Integer,
    half: Integer,
}

impl<'p> Recombination<'p> {
    fn new(primes: &'p [u64], modulus: Integer, run: &Run) -> Result<Recombination<'p>, Error> {
        let mut inverses = Vec::with_capacity(primes.len());
        for (index, &prime) in primes.iter().enumerate() {
            let mut product = 1u64;
            for &earlier in &primes[..index] {
                product = product * (earlier % prime) % prime;
            }
            inverses.push(inverse(product, prime));
        }
        let (half, _) = modulus.divide_floor(&Integer::from_i64(2), run)?;
        Ok(Recombination {
            primes,
            inverses,
            modulus,
            half,
        })
    }

    /// The symmetric value with these residues (`0 ≤ value < modulus`,
    /// shifted down by `modulus` above half).
    fn value(&self, residues: &[u64], run: &Run) -> Result<Integer, Error> {
        // Mixed-radix digits: x = d_0 + p_0·(d_1 + p_1·(d_2 + ...)).
        let mut digits = [0; PRIMES.len()];
        let digits = &mut digits[..self.primes.len()];
        for (index, (&residue, &prime)) in residues.iter().zip(self.primes).enumerate() {
            // Horner evaluation needs one reduction per earlier digit.
            // All digits and primes fit in 31 bits, so the sum fits in u64.
            let mut partial = 0u64;
            for (&digit, &radix) in digits[..index].iter().zip(self.primes).rev() {
                partial = (digit + radix * partial) % prime;
            }
            let difference = residue + prime - partial;
            let difference = if difference >= prime {
                difference - prime
            } else {
                difference
            };
            digits[index] = difference * self.inverses[index] % prime;
        }
        let mut value = Integer::ZERO;
        for (index, &digit) in digits.iter().enumerate().rev() {
            value = value
                .multiply(&Integer::from_u64(self.primes[index]), run)?
                .add(&Integer::from_u64(digit));
        }
        Ok(if value > self.half {
            value.subtract(&self.modulus)
        } else {
            value
        })
    }

    /// Entry `index` from its images modulo each prime.
    fn combine(
        &self,
        images: &[Vec<Residues>],
        index: usize,
        run: &Run,
    ) -> Result<Polynomial, Error> {
        let mut keys: Vec<u64> = images
            .iter()
            .flat_map(|image| image[index].iter().map(|term| term.0))
            .collect();
        keys.sort_unstable_by(|a, b| b.cmp(a));
        keys.dedup();
        let mut terms = Vec::with_capacity(keys.len());
        let (mut real, mut imaginary) = (vec![0; images.len()], vec![0; images.len()]);
        // Every image's terms are sorted by decreasing key, like `keys`.
        let mut cursors = vec![0; images.len()];
        for key in keys {
            for (prime, image) in images.iter().enumerate() {
                let terms = &image[index];
                let at = cursors[prime];
                (real[prime], imaginary[prime]) = match terms.get(at) {
                    Some(&(found, re, im)) if found == key => {
                        cursors[prime] += 1;
                        (re, im)
                    }
                    _ => (0, 0),
                };
            }
            let value = Gaussian {
                re: Wide::from_integer(&self.value(&real, run)?),
                im: Wide::from_integer(&self.value(&imaginary, run)?),
            };
            if !value.is_zero() {
                terms.push((key, value));
            }
        }
        Ok(Polynomial { terms })
    }
}

/// `value^(−1) mod prime` (prime, `value` not divisible by it).
fn inverse(value: u64, prime: u64) -> u64 {
    let (mut a, mut b) = (i128::from(value % prime), i128::from(prime));
    let (mut x, mut y) = (1i128, 0i128);
    while b != 0 {
        let quotient = a / b;
        (a, b) = (b, a - quotient * b);
        (x, y) = (y, x - quotient * y);
    }
    x.rem_euclid(i128::from(prime)) as u64
}
