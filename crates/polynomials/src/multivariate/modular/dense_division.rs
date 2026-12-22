//! Dense remainder box for exact multivariate division in a prime image.
//! Mixed-radix indices order terms lexicographically and add without
//! carries whenever the coordinatewise quotient degree bounds are met.

use verin_execution::Run;

use super::{DenseProductMemory, ModularMultivariate, PRODUCTS_PER_CHECK};
use crate::PolynomialError;

pub(super) enum Trial {
    Sparse,
    Exact(Option<ModularMultivariate>),
}

pub(super) fn quotient(
    dividend: &ModularMultivariate,
    divisor: &ModularMultivariate,
    inverse: u64,
    run: &Run,
) -> Result<Trial, PolynomialError> {
    let modulus = dividend.modulus;
    let prime = modulus.value();
    if prime >= 1 << 63 || dividend.terms.len() < 128 || divisor.terms.len() < 8 {
        return Ok(Trial::Sparse);
    }
    let n = dividend.variable_count;
    let mut bounds = Vec::with_capacity(n);
    let mut bases = Vec::with_capacity(n);
    let mut size = 1_usize;
    for variable in 0..n {
        let degree = dividend.degree_in(variable);
        let Some(bound) = degree.checked_sub(divisor.degree_in(variable)) else {
            return Ok(Trial::Sparse);
        };
        let Some(radix) = (degree as usize).checked_add(1) else {
            return Ok(Trial::Sparse);
        };
        let Some(next) = size.checked_mul(radix).filter(|&s| s <= 1 << 20) else {
            return Ok(Trial::Sparse);
        };
        size = next;
        bases.push(radix);
        bounds.push(bound);
    }
    if size / 12 > dividend.terms.len()
        && size.saturating_mul(4) > dividend.terms.len().saturating_mul(divisor.terms.len())
    {
        return Ok(Trial::Sparse);
    }
    let bytes = (size * size_of::<u64>()) as u64;
    let memory = run.engine_memory();
    let limits = run.limits();
    if limits.memory_limit.is_some_and(|size| bytes > size / 4)
        || limits
            .memory_limit_engine
            .is_some_and(|size| bytes > size.saturating_sub(memory.current()) / 4)
    {
        return Ok(Trial::Sparse);
    }
    memory.allocate(bytes);
    let _account = DenseProductMemory(memory, bytes);
    run.check()?;
    let encode = |e: &[u32]| {
        e.iter()
            .zip(&bases)
            .fold(0, |key, (&exponent, &base)| key * base + exponent as usize)
    };
    let divisor_lead = &divisor.terms[0].0;
    let head = encode(divisor_lead);
    let row: Vec<_> = divisor.terms[1..]
        .iter()
        .map(|(e, c)| (encode(e), *c))
        .collect();
    let mut residual = vec![0; size];
    for (e, c) in &dividend.terms {
        residual[encode(e)] = *c;
    }
    let mut terms = Vec::new();
    for index in (0..=encode(&dividend.terms[0].0)).rev() {
        if index % PRODUCTS_PER_CHECK == 0 {
            run.check()?;
        }
        let value = residual[index];
        if value == 0 {
            continue;
        }
        let mut exponents = vec![0; n];
        let mut key = index;
        for i in (0..n).rev() {
            let e = (key % bases[i]) as u32;
            key /= bases[i];
            let Some(power) = e.checked_sub(divisor_lead[i]) else {
                return Ok(Trial::Exact(None));
            };
            if power > bounds[i] {
                // A product leaving the box would make the trial invalid.
                // Let the sparse routine decide rather than carrying.
                return Ok(Trial::Sparse);
            }
            exponents[i] = power;
        }
        let factor = modulus.multiply(value, inverse);
        let scale = (((factor as u128) << 64) / prime as u128) as u64;
        let shift = index - head;
        for chunk in row.chunks(PRODUCTS_PER_CHECK) {
            run.check()?;
            for &(offset, c) in chunk {
                // Fixed multiplier: the quotient estimate is at most one
                // too small. 2p fits in a word, so wrapping gives the exact
                // residual even when the two products overflow separately.
                let q = ((c as u128 * scale as u128) >> 64) as u64;
                let r = c.wrapping_mul(factor).wrapping_sub(q.wrapping_mul(prime));
                let r = if r >= prime { r - prime } else { r };
                let slot = &mut residual[shift + offset];
                *slot = modulus.subtract(*slot, r);
            }
        }
        terms.push((exponents, factor));
    }
    Ok(Trial::Exact(Some(dividend.with_terms(terms))))
}
