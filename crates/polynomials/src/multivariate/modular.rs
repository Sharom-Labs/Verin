//! Sparse polynomials in several variables over Z/pZ: the working type of
//! the modular gcd and of multivariate Hensel lifting. Internal only.
//!
//! Terms are kept in decreasing lexicographic order of their exponent
//! vectors with nonzero residues, so the form is unique.

use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::collections::btree_map::Entry;

use verin_arithmetic::Integer;
use verin_execution::{EngineMemory, Run};
use verin_number_theory::{Modulus, remainder_u64};

use super::{Monomial, MonomialOrder, MultivariateIntegerPolynomial};
use crate::{ModularPolynomial, PolynomialError};

mod dense_division;

/// Term products between two cancellation checks.
const PRODUCTS_PER_CHECK: usize = 4096;

/// Most terms, before like ones meet, of a translated polynomial.
const MAXIMUM_EXPANSION: usize = 1 << 24;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ModularMultivariate {
    pub(crate) modulus: Modulus,
    pub(crate) variable_count: usize,
    pub(crate) terms: Vec<(Vec<u32>, u64)>,
}

pub(crate) fn compare_lexicographic(left: &[u32], right: &[u32]) -> Ordering {
    let mut index = 0;
    while index < left.len() && index < right.len() {
        if left[index] != right[index] {
            return if left[index] < right[index] {
                Ordering::Less
            } else {
                Ordering::Greater
            };
        }
        index += 1;
    }
    left.len().cmp(&right.len())
}

impl ModularMultivariate {
    pub(crate) fn zero(modulus: Modulus, variable_count: usize) -> ModularMultivariate {
        ModularMultivariate {
            modulus,
            variable_count,
            terms: Vec::new(),
        }
    }

    pub(crate) fn constant(
        modulus: Modulus,
        variable_count: usize,
        value: u64,
    ) -> ModularMultivariate {
        let value = modulus.reduce(value);
        let mut terms = Vec::new();
        if value != 0 {
            terms.push((vec![0; variable_count], value));
        }
        ModularMultivariate {
            modulus,
            variable_count,
            terms,
        }
    }

    /// Sorts, combines repeated exponent vectors, and drops zeros.
    pub(crate) fn from_terms(
        modulus: Modulus,
        variable_count: usize,
        terms: Vec<(Vec<u32>, u64)>,
    ) -> ModularMultivariate {
        let mut terms = terms;
        terms.sort_by(|left, right| compare_lexicographic(&right.0, &left.0));
        let mut result: Vec<(Vec<u32>, u64)> = Vec::with_capacity(terms.len());
        for (exponents, coefficient) in terms {
            let length = result.len();
            if length > 0 && result[length - 1].0 == exponents {
                result[length - 1].1 = modulus.add(result[length - 1].1, coefficient);
            } else {
                if length > 0 && result[length - 1].1 == 0 {
                    result.pop();
                }
                result.push((exponents, coefficient));
            }
        }
        if result.last().is_some_and(|term| term.1 == 0) {
            result.pop();
        }
        ModularMultivariate {
            modulus,
            variable_count,
            terms: result,
        }
    }

    /// The image of a polynomial in lexicographic order.
    pub(crate) fn from_integer(
        polynomial: &MultivariateIntegerPolynomial,
        modulus: Modulus,
    ) -> ModularMultivariate {
        let mut terms = Vec::with_capacity(polynomial.terms().len());
        for (monomial, coefficient) in polynomial.terms() {
            let residue = remainder_u64(coefficient, modulus.value());
            if residue != 0 {
                terms.push((monomial.exponents().to_vec(), residue));
            }
        }
        let result = ModularMultivariate {
            modulus,
            variable_count: polynomial.variable_count(),
            terms,
        };
        if polynomial.order() == MonomialOrder::Lexicographic {
            result
        } else {
            ModularMultivariate::from_terms(modulus, result.variable_count, result.terms)
        }
    }

    /// The polynomial with symmetric residues in `(-p/2, p/2]`.
    pub(crate) fn to_symmetric_integer(
        &self,
    ) -> Result<MultivariateIntegerPolynomial, PolynomialError> {
        let half = self.modulus.value() / 2;
        let mut terms = Vec::with_capacity(self.terms.len());
        for (exponents, value) in &self.terms {
            let coefficient = if *value > half {
                Integer::from_u64(self.modulus.value() - value).negate()
            } else {
                Integer::from_u64(*value)
            };
            terms.push((Monomial::new(exponents.clone()), coefficient));
        }
        MultivariateIntegerPolynomial::new(self.variable_count, MonomialOrder::Lexicographic, terms)
    }

    pub(crate) fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    pub(crate) fn leading_coefficient(&self) -> u64 {
        self.terms.first().map_or(0, |term| term.1)
    }

    pub(crate) fn degree_in(&self, variable: usize) -> u32 {
        let mut degree = 0;
        for (exponents, _) in &self.terms {
            degree = degree.max(exponents[variable]);
        }
        degree
    }

    fn with_terms(&self, terms: Vec<(Vec<u32>, u64)>) -> ModularMultivariate {
        ModularMultivariate {
            modulus: self.modulus,
            variable_count: self.variable_count,
            terms,
        }
    }

    pub(crate) fn add(&self, other: &ModularMultivariate) -> ModularMultivariate {
        self.with_terms(merge(&self.terms, &other.terms, false, self.modulus))
    }

    pub(crate) fn subtract(&self, other: &ModularMultivariate) -> ModularMultivariate {
        self.with_terms(merge(&self.terms, &other.terms, true, self.modulus))
    }

    pub(crate) fn scale(&self, factor: u64) -> ModularMultivariate {
        let factor = self.modulus.reduce(factor);
        if factor == 0 {
            return self.with_terms(Vec::new());
        }
        let mut terms = Vec::with_capacity(self.terms.len());
        for (exponents, value) in &self.terms {
            terms.push((exponents.clone(), self.modulus.multiply(*value, factor)));
        }
        self.with_terms(terms)
    }

    /// `self / divisor` when `divisor` (nonzero) divides `self`, by
    /// division on leading terms; `None` otherwise.
    pub(crate) fn divide_exact(
        &self,
        divisor: &ModularMultivariate,
        run: &Run,
    ) -> Result<Option<ModularMultivariate>, PolynomialError> {
        let modulus = self.modulus;
        let (divisor_lead, divisor_value) = &divisor.terms[0];
        let Some(inverse) = modulus.inverse(*divisor_value) else {
            return Err(PolynomialError::NotInvertible);
        };
        if let dense_division::Trial::Exact(answer) =
            dense_division::quotient(self, divisor, inverse, run)?
        {
            return Ok(answer);
        }
        // Degrees in each variable add up in a product over a field, so a
        // quotient term beyond their difference proves the division inexact,
        // and no exponent below can overflow.
        let mut room = Vec::with_capacity(self.variable_count);
        for variable in 0..self.variable_count {
            match self
                .degree_in(variable)
                .checked_sub(divisor.degree_in(variable))
            {
                Some(rest) => room.push(rest),
                None if self.is_zero() => room.push(0),
                None => return Ok(None),
            }
        }
        // Vec<u32> orders lexicographically, as the terms are kept.
        let mut remainder: BTreeMap<Vec<u32>, u64> = self.terms.iter().cloned().collect();
        let mut quotient = Vec::new();
        let mut since_check = 0;
        while let Some((exponents, value)) = remainder.pop_last() {
            let mut shift = Vec::with_capacity(exponents.len());
            for ((&have, &need), &room) in exponents.iter().zip(divisor_lead).zip(&room) {
                match have.checked_sub(need) {
                    Some(power) if power <= room => shift.push(power),
                    _ => return Ok(None),
                }
            }
            let factor = modulus.multiply(value, inverse);
            for (other, other_value) in &divisor.terms[1..] {
                let key: Vec<u32> = shift.iter().zip(other).map(|(a, b)| a + b).collect();
                let product = modulus.multiply(factor, *other_value);
                match remainder.entry(key) {
                    Entry::Occupied(mut slot) => {
                        let value = modulus.subtract(*slot.get(), product);
                        if value == 0 {
                            slot.remove();
                        } else {
                            *slot.get_mut() = value;
                        }
                    }
                    Entry::Vacant(slot) => {
                        slot.insert(modulus.negate(product));
                    }
                }
            }
            quotient.push((shift, factor));
            since_check += divisor.terms.len();
            if since_check >= PRODUCTS_PER_CHECK {
                run.check()?;
                since_check = 0;
            }
        }
        Ok(Some(self.with_terms(quotient)))
    }

    pub(crate) fn multiply(
        &self,
        other: &ModularMultivariate,
        run: &Run,
    ) -> Result<ModularMultivariate, PolynomialError> {
        run.check()?;
        if self.is_zero() || other.is_zero() {
            return Ok(self.with_terms(Vec::new()));
        }
        let count = self.variable_count;
        if let Some(widths) = packing(self, other)? {
            return self.multiply_packed(other, &widths, run);
        }
        let mut products = Vec::with_capacity(self.terms.len() * other.terms.len());
        let mut since_check = 0;
        for (left_exponents, left_value) in &self.terms {
            for (right_exponents, right_value) in &other.terms {
                let mut exponents = Vec::with_capacity(count);
                let mut index = 0;
                while index < count {
                    exponents.push(left_exponents[index] + right_exponents[index]);
                    index += 1;
                }
                products.push((exponents, self.modulus.multiply(*left_value, *right_value)));
            }
            since_check += other.terms.len();
            if since_check >= PRODUCTS_PER_CHECK {
                run.check()?;
                since_check = 0;
            }
        }
        Ok(ModularMultivariate::from_terms(
            self.modulus,
            count,
            products,
        ))
    }

    /// The product with exponent vectors packed into one `u64` each
    /// (first variable in the highest bits, so integer order is lex
    /// order): sorting and combining machine words instead of vectors.
    fn multiply_packed(
        &self,
        other: &ModularMultivariate,
        widths: &[u32],
        run: &Run,
    ) -> Result<ModularMultivariate, PolynomialError> {
        let left = pack_all(&self.terms, widths);
        let right = pack_all(&other.terms, widths);
        if let Some(terms) = dense_packed_product(&left, &right, widths, self.modulus, run)? {
            return Ok(self.with_terms(terms));
        }
        let modulus = self.modulus.value() as u128;
        let mut products: Vec<(u64, u64)> = Vec::with_capacity(left.len() * right.len());
        let mut since_check = 0;
        for &(left_key, left_value) in &left {
            for &(right_key, right_value) in &right {
                let value = (left_value as u128 * right_value as u128 % modulus) as u64;
                products.push((left_key + right_key, value));
            }
            since_check += right.len();
            if since_check >= PRODUCTS_PER_CHECK {
                run.check()?;
                since_check = 0;
            }
        }
        products.sort_unstable_by_key(|product| std::cmp::Reverse(product.0));
        let mut terms = Vec::with_capacity(products.len());
        let mut index = 0;
        while index < products.len() {
            let key = products[index].0;
            let mut value = 0u64;
            while index < products.len() && products[index].0 == key {
                value = self.modulus.add(value, products[index].1);
                index += 1;
            }
            if value != 0 {
                terms.push((unpack(key, widths), value));
            }
        }
        Ok(self.with_terms(terms))
    }

    /// The coefficient of `x_variable^power`, with that exponent zeroed.
    pub(crate) fn coefficient_in(&self, variable: usize, power: u32) -> ModularMultivariate {
        let mut terms = Vec::new();
        for (exponents, value) in &self.terms {
            if exponents[variable] == power {
                let mut reduced = exponents.clone();
                reduced[variable] = 0;
                terms.push((reduced, *value));
            }
        }
        // All kept terms agree in `variable`, so the order survives.
        self.with_terms(terms)
    }

    /// `self` with `x_variable = value`.
    pub(crate) fn evaluate_variable(&self, variable: usize, value: u64) -> ModularMultivariate {
        let degree = self.degree_in(variable) as usize;
        if degree == 0 {
            return self.clone();
        }
        // Few distinct powers occur in a sparse polynomial; raise each once.
        let mut powers = BTreeMap::new();
        let mut terms = Vec::with_capacity(self.terms.len());
        for (exponents, coefficient) in &self.terms {
            let exponent = exponents[variable];
            let power = *powers
                .entry(exponent)
                .or_insert_with(|| self.modulus.power(value, u64::from(exponent)));
            let coefficient = self.modulus.multiply(*coefficient, power);
            if coefficient != 0 {
                let mut exponents = exponents.clone();
                exponents[variable] = 0;
                terms.push((exponents, coefficient));
            }
        }
        ModularMultivariate::from_terms(self.modulus, self.variable_count, terms)
    }

    /// The coefficients of `1, x_variable - point, (x_variable - point)^2,
    /// ...`, as many as the degree plus one.
    pub(crate) fn expand_at(
        &self,
        variable: usize,
        point: u64,
        run: &Run,
    ) -> Result<Vec<ModularMultivariate>, PolynomialError> {
        let shifted = self.translate(variable, point, run)?;
        let mut terms = vec![Vec::new(); shifted.degree_in(variable) as usize + 1];
        for (mut exponents, value) in shifted.terms {
            let power = std::mem::take(&mut exponents[variable]);
            terms[power as usize].push((exponents, value));
        }
        // The terms of one power agree in `variable`, so the order survives.
        Ok(terms
            .into_iter()
            .map(|terms| self.with_terms(terms))
            .collect())
    }

    /// The inverse of [`expand_at`](Self::expand_at), for a nonempty
    /// expansion.
    pub(crate) fn contract_at(
        expansion: &[ModularMultivariate],
        variable: usize,
        point: u64,
        run: &Run,
    ) -> Result<ModularMultivariate, PolynomialError> {
        let first = &expansion[0];
        let mut terms = Vec::new();
        for (power, coefficient) in expansion.iter().enumerate() {
            for (exponents, value) in &coefficient.terms {
                let mut exponents = exponents.clone();
                exponents[variable] = power as u32;
                terms.push((exponents, *value));
            }
        }
        ModularMultivariate::from_terms(first.modulus, first.variable_count, terms).translate(
            variable,
            first.modulus.negate(point),
            run,
        )
    }

    /// The terms of degree at most `degree` in `variable`.
    pub(crate) fn truncate(&self, variable: usize, degree: u32) -> ModularMultivariate {
        let mut terms = Vec::new();
        for (exponents, value) in &self.terms {
            if exponents[variable] <= degree {
                terms.push((exponents.clone(), *value));
            }
        }
        self.with_terms(terms)
    }

    /// `self * x_variable^power`.
    pub(crate) fn shift_up(&self, variable: usize, power: u32) -> ModularMultivariate {
        let mut terms = Vec::with_capacity(self.terms.len());
        for (exponents, value) in &self.terms {
            let mut raised = exponents.clone();
            raised[variable] += power;
            terms.push((raised, *value));
        }
        self.with_terms(terms)
    }

    /// `self` with `x_variable` replaced by `x_variable + point`, for a
    /// prime modulus; `Undecided` when the degree reaches the modulus or the
    /// expansion would be too long.
    pub(crate) fn translate(
        &self,
        variable: usize,
        point: u64,
        run: &Run,
    ) -> Result<ModularMultivariate, PolynomialError> {
        if point == 0 {
            return Ok(self.clone());
        }
        let modulus = self.modulus;
        let degree = self.degree_in(variable) as usize;
        let expanded = self.terms.iter().fold(0usize, |size, (exponents, _)| {
            size.saturating_add(exponents[variable] as usize + 1)
        });
        if expanded > MAXIMUM_EXPANSION || degree as u64 >= modulus.value() {
            return Err(PolynomialError::Undecided);
        }
        // steps[j] = point / j, from the inverses of 1, 2, ...: modulo p,
        // 1 / j = -floor(p / j) / (p mod j).
        let prime = modulus.value();
        let mut inverses = vec![1u64; degree + 1];
        for index in 2..=degree {
            let divisor = index as u64;
            let rest = inverses[(prime % divisor) as usize];
            inverses[index] = modulus.negate(modulus.multiply(prime / divisor, rest));
        }
        let steps: Vec<u64> = inverses
            .iter()
            .map(|&inverse| modulus.multiply(inverse, point))
            .collect();
        let mut terms = Vec::with_capacity(expanded);
        for (exponents, value) in &self.terms {
            run.check()?;
            let power = exponents[variable] as usize;
            // value * C(power, low) * point^(power - low) * x^low, where
            // C(n, k - 1) = C(n, k) * k / (n - k + 1).
            let mut coefficient = *value;
            for low in (0..=power).rev() {
                let mut lowered = exponents.clone();
                lowered[variable] = low as u32;
                terms.push((lowered, coefficient));
                if low > 0 {
                    let step = modulus.multiply(low as u64, steps[power - low + 1]);
                    coefficient = modulus.multiply(coefficient, step);
                }
            }
        }
        Ok(ModularMultivariate::from_terms(
            modulus,
            self.variable_count,
            terms,
        ))
    }

    /// `self` as a dense polynomial in `variable`, which must be the only
    /// variable present.
    pub(crate) fn to_univariate(
        &self,
        variable: usize,
    ) -> Result<ModularPolynomial, PolynomialError> {
        let degree = self.degree_in(variable) as usize;
        if degree >= super::MAX_SLOTS {
            return Err(PolynomialError::Undecided);
        }
        let mut coefficients = vec![0u64; degree + 1];
        for (exponents, value) in &self.terms {
            coefficients[exponents[variable] as usize] = *value;
        }
        Ok(ModularPolynomial::new(self.modulus, coefficients))
    }

    pub(crate) fn from_univariate(
        polynomial: &ModularPolynomial,
        variable_count: usize,
        variable: usize,
    ) -> ModularMultivariate {
        let mut terms = Vec::with_capacity(polynomial.coefficients().len());
        let mut power = polynomial.coefficients().len();
        while power > 0 {
            power -= 1;
            let value = polynomial.coefficients()[power];
            if value != 0 {
                let mut exponents = vec![0; variable_count];
                exponents[variable] = power as u32;
                terms.push((exponents, value));
            }
        }
        // Only when `variable` is the only one present is this order lex.
        ModularMultivariate::from_terms(polynomial.modulus(), variable_count, terms)
    }
}

/// Bits per variable that hold every exponent of the product, if they
/// fit in 64 bits together; `ExponentOverflow` when an exponent of the
/// product would not fit its word.
fn packing(
    left: &ModularMultivariate,
    right: &ModularMultivariate,
) -> Result<Option<Vec<u32>>, PolynomialError> {
    let count = left.variable_count;
    let mut widths = Vec::with_capacity(count);
    let mut total = 0;
    let mut variable = 0;
    while variable < count {
        let bound = left.degree_in(variable) as u64 + right.degree_in(variable) as u64;
        if bound > u64::from(u32::MAX) {
            return Err(PolynomialError::ExponentOverflow);
        }
        let width = 64 - bound.leading_zeros();
        total += width;
        widths.push(width);
        variable += 1;
    }
    Ok((total <= 64).then_some(widths))
}

fn pack_all(terms: &[(Vec<u32>, u64)], widths: &[u32]) -> Vec<(u64, u64)> {
    let mut result = Vec::with_capacity(terms.len());
    for (exponents, value) in terms {
        let mut key = 0u64;
        let mut index = 0;
        while index < widths.len() {
            key = match widths[index] {
                0 => key,
                64 => exponents[index] as u64,
                width => (key << width) | exponents[index] as u64,
            };
            index += 1;
        }
        result.push((key, *value));
    }
    result
}

fn unpack(key: u64, widths: &[u32]) -> Vec<u32> {
    let mut exponents = vec![0u32; widths.len()];
    let mut rest = key;
    let mut index = widths.len();
    while index > 0 {
        index -= 1;
        let width = widths[index];
        if width > 0 {
            exponents[index] = (rest & ((1u64 << width) - 1)) as u32;
            rest = if width == 64 { 0 } else { rest >> width };
        }
    }
    exponents
}

type ModularTerms = Vec<(Vec<u32>, u64)>;

/// In a dense box, accumulate directly by packed exponent rather than
/// sorting every pair of terms. Split at an exponent boundary, so
/// prefix sums select disjoint bands and suffix sums never carry.
fn dense_packed_product(
    left: &[(u64, u64)],
    right: &[(u64, u64)],
    widths: &[u32],
    modulus: Modulus,
    run: &Run,
) -> Result<Option<ModularTerms>, PolynomialError> {
    let products = left.len().saturating_mul(right.len());
    if products < 8192 {
        return Ok(None);
    }
    let mut shift = 0;
    for &width in widths.iter().rev() {
        if shift + width > 15 || (1_usize << (shift + width)) > products {
            break;
        }
        shift += width;
    }
    if shift < 5 {
        return Ok(None);
    }
    let groups = |terms: &[(u64, u64)]| {
        let mut out = Vec::<(u64, std::ops::Range<usize>)>::new();
        for (i, &(key, _)) in terms.iter().enumerate() {
            let prefix = key >> shift;
            if let Some((p, range)) = out.last_mut()
                && *p == prefix
            {
                range.end = i + 1;
            } else {
                out.push((prefix, i..i + 1));
            }
        }
        out
    };
    let lg = groups(left);
    let rg = groups(right);
    let pairs = lg.len().saturating_mul(rg.len());
    if pairs > (products / 64).min(4096) {
        return Ok(None);
    }
    let slots = 1_usize << shift;
    let bytes = ((slots + slots.div_ceil(64)) * size_of::<u64>()) as u64;
    let limits = run.limits();
    let memory = run.engine_memory();
    if limits.memory_limit.is_some_and(|limit| bytes > limit / 4)
        || limits
            .memory_limit_engine
            .is_some_and(|limit| bytes > limit.saturating_sub(memory.current()) / 4)
    {
        return Ok(None);
    }
    let mut bands = BTreeMap::<_, Vec<_>>::new();
    for (a, l) in &lg {
        run.check()?;
        for (b, r) in &rg {
            bands.entry(a + b).or_default().push((l.clone(), r.clone()));
        }
    }
    memory.allocate(bytes);
    let _account = DenseProductMemory(memory, bytes);
    run.check()?;
    let mut sums = vec![0_u64; slots];
    let mut seen = vec![0_u64; slots.div_ceil(64)];
    let mask = (slots - 1) as u64;
    let mut terms = Vec::new();
    for (prefix, pairs) in bands.into_iter().rev() {
        run.check()?;
        for (l, r) in pairs {
            for &(key, a) in &left[l] {
                let offset = key & mask;
                for chunk in right[r.clone()].chunks(PRODUCTS_PER_CHECK) {
                    run.check()?;
                    for &(key, b) in chunk {
                        let slot = (offset + (key & mask)) as usize;
                        sums[slot] = modulus.add(sums[slot], modulus.multiply(a, b));
                        seen[slot / 64] |= 1 << (slot % 64);
                    }
                }
            }
        }
        for (block, bits) in seen.iter_mut().enumerate().rev() {
            let mut touched = std::mem::take(bits);
            while touched != 0 {
                let bit = 63 - touched.leading_zeros();
                touched ^= 1_u64 << bit;
                let slot = block * 64 + bit as usize;
                let value = std::mem::take(&mut sums[slot]);
                if value != 0 {
                    terms.push((unpack((prefix << shift) | slot as u64, widths), value));
                }
            }
        }
    }
    Ok(Some(terms))
}

struct DenseProductMemory<'a>(&'a EngineMemory, u64);

impl Drop for DenseProductMemory<'_> {
    fn drop(&mut self) {
        self.0.release(self.1);
    }
}

/// Merges two sorted term lists (`left - right` when `subtract`).
fn merge(
    left: &[(Vec<u32>, u64)],
    right: &[(Vec<u32>, u64)],
    subtract: bool,
    modulus: Modulus,
) -> Vec<(Vec<u32>, u64)> {
    let mut result = Vec::with_capacity(left.len() + right.len());
    let mut i = 0;
    let mut j = 0;
    while i < left.len() || j < right.len() {
        let comparison = if i == left.len() {
            Ordering::Less
        } else if j == right.len() {
            Ordering::Greater
        } else {
            compare_lexicographic(&left[i].0, &right[j].0)
        };
        match comparison {
            Ordering::Greater => {
                result.push(left[i].clone());
                i += 1;
            }
            Ordering::Less => {
                let value = if subtract {
                    modulus.negate(right[j].1)
                } else {
                    right[j].1
                };
                result.push((right[j].0.clone(), value));
                j += 1;
            }
            Ordering::Equal => {
                let value = if subtract {
                    modulus.subtract(left[i].1, right[j].1)
                } else {
                    modulus.add(left[i].1, right[j].1)
                };
                if value != 0 {
                    result.push((left[i].0.clone(), value));
                }
                i += 1;
                j += 1;
            }
        }
    }
    result
}
