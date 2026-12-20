//! Multifactor quadratic Hensel lifting. All nodes of the product tree
//! are monic; only the root needs an inverse of the input's leading term.

use crate::{IntegerPolynomial, ModularPolynomial, PolynomialError};
use verin_arithmetic::Integer;
use verin_execution::Run;
use verin_number_theory::remainder_u64;

pub(super) fn centered(
    value: &Integer,
    modulus: &Integer,
    run: &Run,
) -> Result<Integer, PolynomialError> {
    let residue = value.divide_floor(modulus, run)?.1;
    if residue.add(&residue) > *modulus {
        Ok(residue.subtract(modulus))
    } else {
        Ok(residue)
    }
}

pub(super) fn reduce(
    polynomial: &IntegerPolynomial,
    modulus: &Integer,
    run: &Run,
) -> Result<IntegerPolynomial, PolynomialError> {
    let mut coefficients = Vec::with_capacity(polynomial.coefficients().len());
    for value in polynomial.coefficients() {
        run.check()?;
        coefficients.push(centered(value, modulus, run)?);
    }
    Ok(IntegerPolynomial::new(coefficients))
}

// Long division by a monic divisor over Z/mZ. Reduce the eliminated
// coefficient at every step to avoid exponential intermediate growth.
fn remainder(
    product: IntegerPolynomial,
    divisor: &IntegerPolynomial,
    modulus: &Integer,
    run: &Run,
) -> Result<IntegerPolynomial, PolynomialError> {
    let degree = divisor.degree().expect("monic divisor");
    if let Some(m) = modulus.to_i64()
        && m <= (1 << 26)
        && degree <= 4096
    {
        return remainder_word(&product, divisor, m as u64, run);
    }
    let mut coefficients = product.coefficients().to_vec();
    while coefficients.len() > degree {
        run.check()?;
        let top = centered(&coefficients.pop().unwrap(), modulus, run)?;
        if top.is_zero() {
            continue;
        }
        let offset = coefficients.len() - degree;
        for index in 0..degree {
            run.check()?;
            let term = top.multiply(&divisor.coefficients()[index], run)?;
            coefficients[offset + index] = coefficients[offset + index].subtract(&term);
        }
    }
    reduce(&IntegerPolynomial::new(coefficients), modulus, run)
}

// Delay reduction until a coefficient is eliminated. Each slot receives
// at most `degree` products, each below m²; the dispatch bounds ensure
// that their sum, including the initial residue, fits in a word.
fn remainder_word(
    product: &IntegerPolynomial,
    divisor: &IntegerPolynomial,
    modulus: u64,
    run: &Run,
) -> Result<IntegerPolynomial, PolynomialError> {
    let degree = divisor.coefficients().len() - 1;
    let row: Vec<_> = divisor.coefficients()[..degree]
        .iter()
        .map(|c| remainder_u64(c, modulus))
        .collect();
    let mut output: Vec<_> = product
        .coefficients()
        .iter()
        .map(|c| remainder_u64(c, modulus))
        .collect();
    while output.len() > degree {
        run.check()?;
        let top = output.pop().expect("leading term") % modulus;
        if top != 0 {
            let offset = output.len() - degree;
            let factor = modulus - top;
            for (x, &y) in output[offset..].iter_mut().zip(&row) {
                *x += factor * y;
            }
        }
    }
    Ok(IntegerPolynomial::new(
        output
            .into_iter()
            .map(|c| {
                let c = c % modulus;
                if c > modulus / 2 {
                    Integer::from_u64(modulus - c).negate()
                } else {
                    Integer::from_u64(c)
                }
            })
            .collect(),
    ))
}

fn product(parts: &[ModularPolynomial], run: &Run) -> Result<ModularPolynomial, PolynomialError> {
    let mut result = parts[0].clone();
    for part in &parts[1..] {
        run.check()?;
        result = result.multiply(part, run)?;
    }
    Ok(result)
}

/// Maintain F = gh and sg + th = 1 modulo m, with deg s < deg h and
/// deg t < deg g. Both congruences gain twice the precision at each step.
fn pair(
    target: &IntegerPolynomial,
    left: &ModularPolynomial,
    right: &ModularPolynomial,
    precision: &Integer,
    run: &Run,
) -> Result<(IntegerPolynomial, IntegerPolynomial), PolynomialError> {
    let mut modulus = Integer::from_u64(left.modulus().value());
    let mut g = left.to_symmetric_integer_polynomial();
    let mut h = right.to_symmetric_integer_polynomial();
    let (_, first, second) = left.extended_gcd(right, run)?;
    let mut s = first.to_symmetric_integer_polynomial();
    let mut t = second.to_symmetric_integer_polynomial();
    while modulus < *precision {
        run.check()?;
        modulus = modulus.multiply(&modulus, run)?.min(precision.clone());
        // The error is a multiple of the old modulus, so its square
        // vanishes. Solve h*dg + g*dh = error separately modulo g and h.
        let residual = reduce(&target.subtract(&g.multiply(&h, run)?), &modulus, run)?;
        let dg = remainder(t.multiply(&residual, run)?, &g, &modulus, run)?;
        let dh = remainder(s.multiply(&residual, run)?, &h, &modulus, run)?;
        g = reduce(&g.add(&dg), &modulus, run)?;
        h = reduce(&h.add(&dh), &modulus, run)?;
        if modulus == *precision {
            break;
        }
        // Newton's inverse step: (sg+th)(2-sg-th) = 1-(1-sg-th)^2.
        let correction = IntegerPolynomial::constant(Integer::from_i64(2))
            .subtract(&s.multiply(&g, run)?)
            .subtract(&t.multiply(&h, run)?);
        s = remainder(s.multiply(&correction, run)?, &h, &modulus, run)?;
        t = remainder(t.multiply(&correction, run)?, &g, &modulus, run)?;
    }
    Ok((g, h))
}

fn tree(
    target: IntegerPolynomial,
    parts: &[ModularPolynomial],
    precision: &Integer,
    output: &mut Vec<IntegerPolynomial>,
    run: &Run,
) -> Result<(), PolynomialError> {
    run.check()?;
    if parts.len() == 1 {
        output.push(target);
        return Ok(());
    }
    let (left, right) = parts.split_at(parts.len() / 2);
    let (g, h) = pair(
        &target,
        &product(left, run)?,
        &product(right, run)?,
        precision,
        run,
    )?;
    tree(g, left, precision, output, run)?;
    tree(h, right, precision, output, run)
}

/// Mignotte gives |g_i| ≤ 2^deg(g) ||F||₂ for each integral divisor g.
/// Use ||F||₁ instead; allow another lc(F) for nonmonic reconstruction.
/// Strictly more than twice this bound makes centered recovery unique.
pub(super) fn lift(
    input: &IntegerPolynomial,
    parts: &[ModularPolynomial],
    extra_bits: u64,
    run: &Run,
) -> Result<(Integer, Vec<IntegerPolynomial>), PolynomialError> {
    let mut norm = Integer::ZERO;
    for value in input.coefficients() {
        run.check()?;
        norm = norm.add(&value.abs());
    }
    let bound = norm
        .multiply(&input.leading_coefficient(), run)?
        .shift_left(input.coefficients().len() as u64 + extra_bits);
    lift_above(input, parts, &bound, run)
}

pub(super) fn lift_above(
    input: &IntegerPolynomial,
    parts: &[ModularPolynomial],
    bound: &Integer,
    run: &Run,
) -> Result<(Integer, Vec<IntegerPolynomial>), PolynomialError> {
    let leading = input.leading_coefficient();
    let two = Integer::from_i64(2);
    let field = parts[0].modulus();
    let mut modulus = Integer::from_u64(field.value());
    let residue = remainder_u64(&leading, field.value());
    let mut inverse = Integer::from_u64(
        field
            .inverse(residue)
            .ok_or(PolynomialError::NotInvertible)?,
    );
    let prime = modulus.clone();
    while modulus <= *bound {
        run.check()?;
        let square = modulus.multiply(&modulus, run)?;
        if square > *bound {
            let mut next = modulus.multiply(&prime, run)?;
            while next <= *bound {
                run.check()?;
                next = next.multiply(&prime, run)?;
            }
            modulus = next;
        } else {
            modulus = square;
        }
        if leading != Integer::ONE {
            let correction = two.subtract(&leading.multiply(&inverse, run)?);
            inverse = centered(&inverse.multiply(&correction, run)?, &modulus, run)?;
        }
    }
    let target = reduce(&input.scale(&inverse, run)?, &modulus, run)?;
    let mut output = Vec::with_capacity(parts.len());
    tree(target, parts, &modulus, &mut output, run)?;
    Ok((modulus, output))
}
