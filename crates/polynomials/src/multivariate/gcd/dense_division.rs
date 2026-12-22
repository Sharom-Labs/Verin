//! Exact trial division for dense boxes of word-sized coefficients. Mixed
//! radix exponents turn subtraction of a shifted divisor into updates of a
//! single coefficient buffer. The quotient degree bounds prevent carries
//! between variables. Large or sparse boxes stay on the existing path.

use verin_arithmetic::Integer;
use verin_execution::{EngineMemory, Run};

use crate::multivariate::variables::degrees;
use crate::{Monomial, MultivariateIntegerPolynomial as Polynomial, PolynomialError};

pub(super) fn quotient(
    a: &Polynomial,
    b: &Polynomial,
    run: &Run,
) -> Result<Option<Polynomial>, PolynomialError> {
    let ceiling = degrees(a);
    let Some(bounds) = ceiling
        .iter()
        .zip(degrees(b))
        .map(|(a, b)| a.checked_sub(b))
        .collect::<Option<Vec<_>>>()
    else {
        return Ok(None);
    };
    let Some(bases) = ceiling
        .iter()
        .map(|&d| (d as usize).checked_add(1))
        .collect::<Option<Vec<_>>>()
    else {
        return Ok(None);
    };
    let Some(size) = bases.iter().try_fold(1_usize, |n, b| n.checked_mul(*b)) else {
        return Ok(None);
    };
    // A rectangular box can be quite sparse for a dense total-degree
    // polynomial. Its zero scan is still cheaper than sparse updates when
    // the divisor has enough terms. Bound the box and account for it.
    if size > 1 << 21
        || (size / 12 > a.terms().len()
            && size.saturating_mul(4) > a.terms().len().saturating_mul(b.terms().len()))
    {
        return Ok(None);
    }
    let bytes = (size * size_of::<i128>()) as u64;
    let limits = run.limits();
    let memory = run.engine_memory();
    if limits.memory_limit.is_some_and(|limit| bytes > limit / 4)
        || limits
            .memory_limit_engine
            .is_some_and(|limit| bytes > limit.saturating_sub(memory.current()) / 4)
    {
        return Ok(None);
    }
    let encode = |m: &Monomial| {
        m.exponents()
            .iter()
            .zip(&bases)
            .fold(0, |n, (e, base)| n * base + *e as usize)
    };
    let Some(divisor) = b
        .terms()
        .iter()
        .map(|(m, c)| c.to_i128().map(|c| (encode(m), c)))
        .collect::<Option<Vec<_>>>()
    else {
        return Ok(None);
    };
    let Some((&(leading_index, leading), row)) = divisor.split_first() else {
        return Ok(None);
    };
    let Some((leading_monomial, _)) = b.terms().first() else {
        return Ok(None);
    };
    memory.allocate(bytes);
    let _account = RemainderMemory(memory, bytes);
    run.check()?;
    let mut residual = vec![0_i128; size];
    for (m, c) in a.terms() {
        let Some(c) = c.to_i128() else {
            return Ok(None);
        };
        residual[encode(m)] = c;
    }
    let mut result = Vec::new();
    let mut exponents = vec![0; bases.len()];
    // Track a conservative envelope for every intermediate residual.
    // Each fixed coefficient is hit at most once per quotient term.
    let divisor_bits = divisor
        .iter()
        .map(|(_, c)| c.unsigned_abs().bit_width())
        .max()
        .unwrap_or(0);
    let original_bits = a
        .terms()
        .iter()
        .map(|(_, c)| c.bit_length())
        .max()
        .unwrap_or(0) as u32;
    let mut quotient_bits = 0;
    let mut updates = 0;
    for index in (0..size).rev() {
        if index % 1024 == 0 {
            run.check()?;
        }
        let value = residual[index];
        if value == 0 {
            continue;
        }
        if index < leading_index || value.checked_rem(leading) != Some(0) {
            return Ok(None);
        }
        let mut code = index;
        for i in (0..bases.len()).rev() {
            let e = (code % bases[i]) as u32;
            code /= bases[i];
            let Some(q) = e.checked_sub(leading_monomial.exponents()[i]) else {
                return Ok(None);
            };
            if q > bounds[i] {
                return Ok(None);
            }
            exponents[i] = q;
        }
        let Some(coefficient) = value.checked_div(leading) else {
            return Ok(None);
        };
        quotient_bits = quotient_bits.max(coefficient.unsigned_abs().bit_width());
        let summands = (result.len() + 1).min(divisor.len());
        let sum_bits = usize::BITS - summands.leading_zeros();
        if (divisor_bits + quotient_bits + sum_bits).max(original_bits) >= 127 {
            return Ok(None);
        }
        let shift = index - leading_index;
        for chunk in row.chunks(4096) {
            updates += chunk.len();
            if updates >= 4096 {
                run.check()?;
                updates = 0;
            }
            for &(offset, c) in chunk {
                residual[shift + offset] -= coefficient * c;
            }
        }
        result.push((
            Monomial::from_slice(&exponents),
            Integer::from_i128(coefficient),
        ));
    }
    Ok(Some(Polynomial::from_sorted_terms(
        a.variable_count(),
        a.order(),
        result,
    )))
}

struct RemainderMemory<'a>(&'a EngineMemory, u64);

impl Drop for RemainderMemory<'_> {
    fn drop(&mut self) {
        self.0.release(self.1);
    }
}
