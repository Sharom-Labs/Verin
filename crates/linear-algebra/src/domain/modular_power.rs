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

use super::berkowitz::characteristic_coefficients;
use super::gaussian::Gaussian;
use super::polynomial::{Arithmetic, Polynomial};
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

// Bounds used by the packed products and by the paired Horner steps in CRT.
const _: () = {
    assert!(PRIMES[0] < 1 << 31);
    assert!(PRIMES[0] - PRIMES[PRIMES.len() - 1] < 1 << 12);
    let mut i = 1;
    while i < PRIMES.len() {
        assert!(PRIMES[i - 1] > PRIMES[i]);
        i += 1;
    }
};

/// The largest key space served (dense 128-bit accumulators).
const SPACE_LIMIT: u64 = 1 << 16;

/// A polynomial modulo a prime: `(key, re, im)`, residues in `[0, p)`.
type Residues = Vec<(u64, u64, u64)>;

/// `base^exponent` (`exponent ≥ 2`), or `None` when the bound needs more
/// primes than listed or the key space is too large.
pub(crate) fn power(
    arithmetic: &mut Arithmetic<'_>,
    n: usize,
    base: &[Polynomial],
    exponent: u64,
) -> Result<Option<Vec<Polynomial>>, Error> {
    let run = arithmetic.run;
    let space = arithmetic.layout.space;
    if space > SPACE_LIMIT {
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
    // A high power of a small matrix with short polynomial entries can
    // replace the last dense matrix squaring by scalar polynomial work
    // and a Horner evaluation that only multiplies by the original matrix.
    let characteristic = if (2..=8).contains(&n)
        && exponent >= 2 * n as u64
        && exponent <= 32
        && base.iter().all(|entry| entry.terms.len() <= 8)
        && arithmetic.layout.variables() > 1
    {
        Some(characteristic_coefficients(arithmetic, n, base)?)
    } else {
        None
    };
    let mut images = Vec::with_capacity(count);
    for &prime in primes {
        run.check()?;
        // Terms keep the polynomial's decreasing key order.
        let reduced: Vec<Residues> = base.iter().map(|entry| reduce(entry, prime)).collect();
        let mut field = Field::new(prime, space as usize);
        images.push(if let Some(characteristic) = &characteristic {
            field.power_by_characteristic(n, &reduced, exponent, characteristic, run)?
        } else {
            field.power(n, reduced, exponent, run)?
        });
    }
    let crt = Recombination::new(primes, modulus, run)?;
    let mut result = Vec::with_capacity(n * n);
    let mut keys = Keys::new(space as usize);
    for index in 0..n * n {
        result.push(crt.combine(&images, index, &mut keys, run)?);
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
    touched: Keys,
}

impl Field {
    fn new(prime: u64, space: usize) -> Field {
        Field {
            prime,
            real: vec![0; space],
            imaginary: vec![0; space],
            touched: Keys::new(space),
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
                    Some(current) => self.product(n, &current, &square, &[], run)?,
                });
            }
            remaining >>= 1;
            if remaining == 0 {
                break;
            }
            square = self.product(n, &square, &square, &[], run)?;
        }
        Ok(result.unwrap_or(square))
    }

    /// Compute `t^k mod characteristic(t)`, then evaluate it at the matrix.
    /// A monomial's degree in the entry generators never exceeds the bound
    /// for `base^k`: the coefficient of `t^j` has weight at most `k − j`
    /// times the componentwise maximum degree of a base entry.
    fn power_by_characteristic(
        &mut self,
        n: usize,
        base: &[Residues],
        exponent: u64,
        characteristic: &[Polynomial],
        run: &Run,
    ) -> Result<Vec<Residues>, Error> {
        let negative: Vec<_> = characteristic[1..]
            .iter()
            .rev()
            .map(|coefficient| {
                let mut terms = reduce(coefficient, self.prime);
                for (_, re, im) in &mut terms {
                    if *re != 0 {
                        *re = self.prime - *re;
                    }
                    if *im != 0 {
                        *im = self.prime - *im;
                    }
                }
                terms
            })
            .collect();
        let mut remainder = vec![Vec::new(); n];
        remainder[n - 1].push((0, 1, 0));
        for _ in n as u64..=exponent {
            run.check()?;
            let leading = std::mem::take(&mut remainder[n - 1]);
            for index in (0..n).rev() {
                if index > 0 {
                    self.add(&remainder[index - 1]);
                }
                self.accumulate(&leading, &negative[index]);
                remainder[index] = self.take();
            }
        }
        let top = remainder.pop().expect("positive matrix size");
        let mut result = vec![Vec::new(); n * n];
        for row in 0..n {
            result[row * n + row] = top.clone();
        }
        if let Some(mut horner) = ShortProduct::new(n, base, self.prime, self.real.len()) {
            for diagonal in remainder.iter().rev() {
                result = horner.product(&result, diagonal, run)?;
            }
        } else {
            for diagonal in remainder.iter().rev() {
                result = self.product(n, &result, base, diagonal, run)?;
            }
        }
        Ok(result)
    }

    fn product(
        &mut self,
        n: usize,
        left: &[Residues],
        right: &[Residues],
        diagonal: &[(u64, u64, u64)],
        run: &Run,
    ) -> Result<Vec<Residues>, Error> {
        let mut result = Vec::with_capacity(n * n);
        for row in 0..n {
            run.check()?;
            for column in 0..n {
                for k in 0..n {
                    self.accumulate(&left[row * n + k], &right[k * n + column]);
                }
                if row == column {
                    self.add(diagonal);
                }
                result.push(self.take());
            }
        }
        Ok(result)
    }

    fn add(&mut self, polynomial: &[(u64, u64, u64)]) {
        for &(key, re, im) in polynomial {
            let index = key as usize;
            self.touched.insert(index);
            self.real[index] += u128::from(re);
            self.imaginary[index] += u128::from(im);
        }
    }

    fn accumulate(&mut self, left: &[(u64, u64, u64)], right: &[(u64, u64, u64)]) {
        let p = self.prime;
        for &(left_key, a, b) in left {
            for &(right_key, c, d) in right {
                let key = (left_key + right_key) as usize;
                self.touched.insert(key);
                // Use b·(p − d) for −bd. Even at d = 0 the extra multiple
                // of p disappears at reduction. Both sums fit in 63 bits.
                self.real[key] += u128::from(a * c + b * (p - d));
                self.imaginary[key] += u128::from(a * d + b * c);
            }
        }
    }

    fn take(&mut self) -> Residues {
        let p = u128::from(self.prime);
        let mut terms = Vec::with_capacity(self.touched.len());
        for index in self.touched.take() {
            let re = (std::mem::take(&mut self.real[index]) % p) as u64;
            let im = (std::mem::take(&mut self.imaginary[index]) % p) as u64;
            if re != 0 || im != 0 {
                terms.push((index as u64, re, im));
            }
        }
        terms
    }
}

type CenteredTerms = Vec<(usize, i64, i64)>;

/// Horner multiplies by the same original matrix at every step. Its
/// coefficients can be small even when the accumulated powers are wide.
/// Center those coefficients and use narrow sums when the bound proves it
/// safe, regardless of the size of the powers.
struct ShortProduct {
    prime: i64,
    n: usize,
    right: Vec<CenteredTerms>,
    sums: Vec<[i64; 2]>,
    touched: Keys,
}

impl ShortProduct {
    fn new(n: usize, base: &[Residues], prime: u64, space: usize) -> Option<Self> {
        let p = prime as i64;
        let center = |x: u64| {
            if x > prime / 2 {
                x as i64 - p
            } else {
                x as i64
            }
        };
        let mut right = Vec::with_capacity(base.len());
        // A given right monomial selects at most one left term for a
        // given output key. Either component is bounded by (p − 1)
        // times the column's sum of |re|+|im|, plus one diagonal residue.
        let limit = (i64::MAX as u64) / (prime - 1) - 1;
        for column in 0..n {
            let mut weight = 0;
            for terms in base[column..].iter().step_by(n) {
                let mut centered = Vec::with_capacity(terms.len());
                for &(key, re, im) in terms {
                    let (re, im) = (center(re), center(im));
                    weight += re.unsigned_abs() + im.unsigned_abs();
                    if weight > limit {
                        return None;
                    }
                    centered.push((key as usize, re, im));
                }
                right.push(centered);
            }
        }
        Some(Self {
            prime: p,
            n,
            right,
            sums: vec![[0; 2]; space],
            touched: Keys::new(space),
        })
    }

    fn product(
        &mut self,
        left: &[Residues],
        diagonal: &[(u64, u64, u64)],
        run: &Run,
    ) -> Result<Vec<Residues>, Error> {
        let n = self.n;
        let mut result = Vec::with_capacity(n * n);
        let mut supports: Vec<Vec<(usize, u64)>> = (0..n).map(|_| Vec::new()).collect();
        for (row, left) in left.chunks_exact(n).enumerate() {
            run.check()?;
            for (terms, support) in left.iter().zip(&mut supports) {
                Keys::compact_support(terms, support);
            }
            for (column, right) in self.right.chunks_exact(n).enumerate() {
                for ((left, right), support) in left.iter().zip(right).zip(&supports) {
                    if support.is_empty() {
                        Self::accumulate::<true>(&mut self.sums, &mut self.touched, left, right);
                    } else {
                        for &(shift, _, _) in right {
                            self.touched.insert_shifted(support, shift);
                        }
                        Self::accumulate::<false>(&mut self.sums, &mut self.touched, left, right);
                    }
                }
                if row == column {
                    for &(key, re, im) in diagonal {
                        let key = key as usize;
                        self.touched.insert(key);
                        self.sums[key][0] += re as i64;
                        self.sums[key][1] += im as i64;
                    }
                }
                let mut output = Vec::with_capacity(self.touched.len());
                for key in self.touched.take() {
                    let [re, im] = std::mem::take(&mut self.sums[key]);
                    let re = re.rem_euclid(self.prime) as u64;
                    let im = im.rem_euclid(self.prime) as u64;
                    if re != 0 || im != 0 {
                        output.push((key as u64, re, im));
                    }
                }
                result.push(output);
            }
        }
        Ok(result)
    }

    fn accumulate<const TRACK_KEYS: bool>(
        sums: &mut [[i64; 2]],
        touched: &mut Keys,
        left: &[(u64, u64, u64)],
        right: &[(usize, i64, i64)],
    ) {
        for &(shift, re, im) in right {
            if im == 0 {
                Self::shifted_product::<true, TRACK_KEYS>(sums, touched, left, shift, re, im);
            } else {
                Self::shifted_product::<false, TRACK_KEYS>(sums, touched, left, shift, re, im);
            }
        }
    }

    fn shifted_product<const REAL: bool, const TRACK_KEYS: bool>(
        sums: &mut [[i64; 2]],
        touched: &mut Keys,
        left: &[(u64, u64, u64)],
        shift: usize,
        re: i64,
        im: i64,
    ) {
        for &(key, a, b) in left {
            let key = key as usize + shift;
            let (a, b) = (a as i64, b as i64);
            if TRACK_KEYS {
                touched.insert(key);
            }
            let [real, imaginary] = &mut sums[key];
            if REAL {
                *real += a * re;
                *imaginary += b * re;
            } else {
                *real += a * re - b * im;
                *imaginary += a * im + b * re;
            }
        }
    }
}

/// A reusable set of packed polynomial keys. Only occupied words need
/// clearing, and ordering those words gives the term order without a sort
/// of all the individual terms.
struct Keys {
    words: Vec<u64>,
    occupied: Vec<usize>,
}

impl Keys {
    fn new(space: usize) -> Self {
        Self {
            words: vec![0; space.div_ceil(64)],
            occupied: Vec::new(),
        }
    }

    #[inline]
    fn insert(&mut self, key: usize) {
        let word = key / 64;
        let bits = &mut self.words[word];
        if *bits == 0 {
            self.occupied.push(word);
        }
        *bits |= 1 << (key % 64);
    }

    /// Compact supports can be shifted wordwise on every use of the left
    /// polynomial, instead of marking a key for every coefficient product.
    /// Leave short or scattered supports to the sparse accumulator.
    fn compact_support(terms: &[(u64, u64, u64)], words: &mut Vec<(usize, u64)>) {
        words.clear();
        if terms.len() < 64 {
            return;
        }
        for &(key, _, _) in terms {
            let word = key as usize / 64;
            let bit = 1 << (key % 64);
            if let Some((last, bits)) = words.last_mut()
                && *last == word
            {
                *bits |= bit;
            } else {
                words.push((word, bit));
                if words.len() > terms.len() / 4 {
                    words.clear();
                    return;
                }
            }
        }
    }

    fn insert_shifted(&mut self, support: &[(usize, u64)], shift: usize) {
        let (whole, bits) = (shift / 64, shift % 64);
        for &(word, mask) in support {
            self.insert_mask(word + whole, mask << bits);
            if bits != 0 {
                self.insert_mask(word + whole + 1, mask >> (64 - bits));
            }
        }
    }

    fn insert_mask(&mut self, word: usize, mask: u64) {
        if mask == 0 {
            return;
        }
        let bits = &mut self.words[word];
        if *bits == 0 {
            self.occupied.push(word);
        }
        *bits |= mask;
    }

    fn len(&self) -> usize {
        self.occupied
            .iter()
            .map(|&word| self.words[word].count_ones() as usize)
            .sum()
    }

    fn take(&mut self) -> impl Iterator<Item = usize> {
        self.occupied.sort_unstable();
        let words = &mut self.words;
        self.occupied.drain(..).rev().flat_map(move |word| {
            let mut bits = std::mem::take(&mut words[word]);
            std::iter::from_fn(move || {
                if bits == 0 {
                    return None;
                }
                let bit = 63 - bits.leading_zeros();
                bits ^= 1 << bit;
                Some(word * 64 + bit as usize)
            })
        })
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
    fn value(&self, residues: &[u64]) -> Integer {
        if residues.iter().all(|&residue| residue == 0) {
            return Integer::ZERO;
        }
        // Mixed-radix digits: x = d_0 + p_0·(d_1 + p_1·(d_2 + ...)).
        let mut digits = [0; PRIMES.len()];
        let digits = &mut digits[..self.primes.len()];
        for (index, (&residue, &prime)) in residues.iter().zip(self.primes).enumerate() {
            // The earlier primes are larger, but differ from `prime` by
            // less than 2^12. Subtract `prime` from each radix so two
            // Horner steps fit in a word before reducing (2^31 digits).
            let mut partial = 0u64;
            let mut remaining = index;
            while remaining >= 2 {
                remaining -= 2;
                let high = digits[remaining + 1] + (self.primes[remaining + 1] - prime) * partial;
                partial = (digits[remaining] + (self.primes[remaining] - prime) * high) % prime;
            }
            if remaining == 1 {
                partial = (digits[0] + (self.primes[0] - prime) * partial) % prime;
            }
            let difference = residue + prime - partial;
            let difference = if difference >= prime {
                difference - prime
            } else {
                difference
            };
            digits[index] = difference * self.inverses[index] % prime;
        }
        // Horner conversion into binary limbs. Fuse the multiply and add
        // into one carry chain instead of allocating two Integers per digit.
        let mut limbs = Vec::<u64>::with_capacity((31 * digits.len()).div_ceil(64));
        for (&digit, &prime) in digits.iter().zip(self.primes).rev() {
            let prime = u128::from(prime);
            let mut carry = u128::from(digit);
            for limb in &mut limbs {
                let next = u128::from(*limb) * prime + carry;
                *limb = next as u64;
                carry = next >> 64;
            }
            if carry != 0 {
                limbs.push(carry as u64);
            }
        }
        let value = Integer::from_sign_and_limbs(false, limbs);
        if value > self.half {
            value.subtract(&self.modulus)
        } else {
            value
        }
    }

    /// Entry `index` from its images modulo each prime.
    fn combine(
        &self,
        images: &[Vec<Residues>],
        index: usize,
        keys: &mut Keys,
        run: &Run,
    ) -> Result<Polynomial, Error> {
        for image in images {
            for &(key, _, _) in &image[index] {
                keys.insert(key as usize);
            }
        }
        let mut terms = Vec::with_capacity(keys.len());
        let (mut real, mut imaginary) = (vec![0; images.len()], vec![0; images.len()]);
        // Every image's terms are sorted by decreasing key, like `keys`.
        let mut cursors = vec![0; images.len()];
        for key in keys.take().map(|key| key as u64) {
            // The bounded reconstruction of both components checks once
            // per coefficient, even if the accumulated digits are small.
            run.check()?;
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
                re: Wide::from_integer(&self.value(&real)),
                im: Wide::from_integer(&self.value(&imaginary)),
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
