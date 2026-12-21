//! Multifactor Hensel lifting. All nodes of the product tree
//! are monic; only the root needs an inverse of the input's leading term.

mod bezout;
mod packed;

use std::cmp::Reverse;
use std::collections::BinaryHeap;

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

/// For modest precision, correct one base-p digit at a time. The two
/// cofactors from extended Euclid over Fp never change. The corrections
/// use only small residues even as the lifted factors grow.
fn pair_linear(
    target: &IntegerPolynomial,
    left: &ModularPolynomial,
    right: &ModularPolynomial,
    precision: &Integer,
    run: &Run,
) -> Result<(IntegerPolynomial, IntegerPolynomial), PolynomialError> {
    let p = left.modulus().value();
    let prime = Integer::from_u64(p);
    let mut modulus = prime.clone();
    let g0 = left.to_symmetric_integer_polynomial();
    let h0 = right.to_symmetric_integer_polynomial();
    let (mut g, mut h) = (g0.clone(), h0.clone());
    let (s, t) = bezout::cofactors(left, right, run)?;
    let (s, t) = (
        s.to_symmetric_integer_polynomial(),
        t.to_symmetric_integer_polynomial(),
    );
    while modulus < *precision {
        run.check()?;
        let error = target.subtract(&g.multiply(&h, run)?);
        let mut coefficients = Vec::with_capacity(error.coefficients().len());
        for c in error.coefficients() {
            run.check()?;
            let digit = remainder_u64(&c.divide_floor(&modulus, run)?.0, p);
            coefficients.push(Integer::from_u64(digit));
        }
        let error = IntegerPolynomial::new(coefficients);
        let dg = remainder_word(&t.multiply(&error, run)?, &g0, p, run)?;
        let dh = remainder_word(&s.multiply(&error, run)?, &h0, p, run)?;
        g = g.add(&dg.scale(&modulus, run)?);
        h = h.add(&dh.scale(&modulus, run)?);
        modulus = modulus.multiply(&prime, run)?;
    }
    Ok((g, h))
}

// For moderate precision, all intermediate coefficients fit in fixed-size
// buffers. With precision <= 2^56 and length <= 4096, even a full convolution
// coefficient is below 2^124. Use nonnegative digits until final centering.
fn pair_word(
    target: &IntegerPolynomial,
    left: &ModularPolynomial,
    right: &ModularPolynomial,
    precision: u64,
    run: &Run,
) -> Result<(IntegerPolynomial, IntegerPolynomial), PolynomialError> {
    let p = left.modulus().value();
    let (s, t) = bezout::cofactors(left, right, run)?;
    let mut g = left.coefficients().to_vec();
    let mut h = right.coefficients().to_vec();
    let mut modulus = p;
    let mut product = vec![0u128; g.len() + h.len() - 1];
    let target: Vec<_> = target
        .coefficients()
        .iter()
        .map(|c| remainder_u64(c, precision))
        .collect();
    let mut error = vec![0; product.len() - 1];
    let (s, t) = (Digit::new(&s, right), Digit::new(&t, left));
    let mut work = Vec::new();
    while modulus < precision {
        run.check()?;
        let next = modulus * p;
        if g.len().min(h.len()) >= 64 {
            packed::multiply(&g, &h, modulus, &mut product, run)?;
        } else {
            product.fill(0);
            for (i, &a) in g.iter().enumerate() {
                run.check()?;
                for (slot, &b) in product[i..].iter_mut().zip(&h) {
                    *slot += u128::from(a) * u128::from(b);
                }
            }
        }
        // At short precision the unreduced convolution sum fits u64:
        // each product is below 2^48 and there are at most 4,096 terms.
        let short = modulus <= 1 << 24;
        for (i, slot) in error.iter_mut().enumerate() {
            let actual = if short {
                product[i] as u64 % next
            } else {
                (product[i] % u128::from(next)) as u64
            };
            let expected = target.get(i).copied().unwrap_or(0) % next;
            let digit = (expected + next - actual) / modulus;
            *slot = (if digit >= p { digit - p } else { digit }) as u32;
        }
        t.add(&error, &mut g, modulus, &mut work, run)?;
        s.add(&error, &mut h, modulus, &mut work, run)?;
        modulus = next;
    }
    let center = |row: Vec<u64>| {
        IntegerPolynomial::new(
            row.into_iter()
                .map(|value| {
                    if value > precision / 2 {
                        Integer::from_u64(precision - value).negate()
                    } else {
                        Integer::from_u64(value)
                    }
                })
                .collect(),
        )
    };
    Ok((center(g), center(h)))
}

// Fixed correction map modulo p. Delaying reduction allows packed word
// updates: even product and division together contribute at most 8192
// terms smaller than p² to a coefficient in the selected degree range.
struct Digit {
    p: u32,
    cofactor: Vec<u32>,
    divisor_tail: Vec<u32>,
}

impl Digit {
    fn new(cofactor: &ModularPolynomial, divisor: &ModularPolynomial) -> Self {
        let coeff = |p: &ModularPolynomial| p.coefficients().iter().map(|&c| c as u32).collect();
        let mut divisor_tail: Vec<_> = coeff(divisor);
        divisor_tail.pop();
        Self {
            p: divisor.modulus().value() as u32,
            cofactor: coeff(cofactor),
            divisor_tail,
        }
    }

    fn add(
        &self,
        error: &[u32],
        output: &mut [u64],
        place: u64,
        work: &mut Vec<u32>,
        run: &Run,
    ) -> Result<(), PolynomialError> {
        work.clear();
        work.resize(error.len() + self.cofactor.len() - 1, 0);
        if self.cofactor.len().min(error.len()) >= 128 {
            packed::multiply_digits(&self.cofactor, error, self.p, work, run)?;
        } else {
            for (i, &a) in self.cofactor.iter().enumerate() {
                run.check()?;
                for (slot, &b) in work[i..].iter_mut().zip(error) {
                    *slot += a * b;
                }
            }
        }
        while work.len() > self.divisor_tail.len() {
            run.check()?;
            let top = work.pop().expect("nonempty correction") % self.p;
            if top != 0 {
                let offset = work.len() - self.divisor_tail.len();
                for (slot, &c) in work[offset..].iter_mut().zip(&self.divisor_tail) {
                    *slot += (self.p - top) * c;
                }
            }
        }
        for (slot, &digit) in output.iter_mut().zip(work.iter()) {
            *slot += u64::from(digit % self.p) * place;
        }
        Ok(())
    }
}

/// Reconstruct one short-lift candidate while every coefficient still fits
/// a word. Merge the smallest polynomials first; multiplying a large
/// prefix by every remaining leaf repeats work in all earlier degrees.
pub(super) fn short_product(
    leading: &Integer,
    leaves: &[IntegerPolynomial],
    indices: &[usize],
    modulus: u64,
    run: &Run,
) -> Result<IntegerPolynomial, PolynomialError> {
    let mut rows = Vec::with_capacity(2 * indices.len());
    let mut sizes = BinaryHeap::new();
    for &i in indices {
        run.check()?;
        let row: Vec<_> = leaves[i]
            .coefficients()
            .iter()
            .map(|c| remainder_u64(c, modulus))
            .collect();
        sizes.push(Reverse((row.len(), rows.len())));
        rows.push(row);
    }
    let mut wide = Vec::new();
    while sizes.len() > 1 {
        let Reverse((_, i)) = sizes.pop().expect("two candidates");
        let Reverse((_, j)) = sizes.pop().expect("two candidates");
        run.check()?;
        let (a, b) = (std::mem::take(&mut rows[i]), std::mem::take(&mut rows[j]));
        let length = a.len() + b.len() - 1;
        let mut values = Vec::with_capacity(length);
        if a.len().min(b.len()) < 24 {
            let mut sum = vec![0; length];
            for (i, &x) in a.iter().enumerate() {
                for (y, &z) in sum[i..].iter_mut().zip(&b) {
                    *y += x * z;
                }
            }
            values.extend(sum.into_iter().map(|x| x % modulus));
        } else {
            wide.resize(length, 0);
            packed::multiply(&a, &b, modulus, &mut wide, run)?;
            // The caller bounds the modulus by 24 bits and the total
            // degree by 4,096, so each unreduced lane fits a word.
            values.extend(wide.iter().map(|&x| x as u64 % modulus));
        }
        sizes.push(Reverse((length, rows.len())));
        rows.push(values);
    }
    let scale = remainder_u64(leading, modulus);
    let row = rows.last().expect("nonempty candidate");
    let coefficients = row
        .iter()
        .map(|&c| {
            let c = c * scale % modulus;
            Integer::from_i64(if c > modulus / 2 {
                c as i64 - modulus as i64
            } else {
                c as i64
            })
        })
        .collect();
    Ok(IntegerPolynomial::new(coefficients))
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
    if target.coefficients().len() <= 4096
        && left.modulus().value() <= 61
        && precision.bit_length() <= 56
        && let Some(precision) = precision.to_i64()
    {
        return pair_word(target, left, right, precision as u64, run);
    }
    if target.coefficients().len() <= 4096
        && left.modulus().value() <= 61
        && precision.bit_length() <= 128
    {
        return pair_linear(target, left, right, precision, run);
    }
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

struct LiftNode {
    image: ModularPolynomial,
    children: Option<(usize, usize)>,
}

type Forest = (Vec<LiftNode>, usize, usize);

/// Pair the smallest degrees first. This minimizes the total degree lifted
/// across tree levels, especially when a few large leaves sit among many
/// small ones. Cache each product so neither child rebuilds it on descent.
fn degree_tree(parts: &[ModularPolynomial], run: &Run) -> Result<Forest, PolynomialError> {
    let mut nodes = Vec::with_capacity(parts.len().saturating_mul(2));
    let mut pending = BinaryHeap::new();
    for (i, image) in parts.iter().enumerate() {
        run.check()?;
        pending.push(Reverse((image.degree().expect("nonconstant factor"), i)));
        nodes.push(LiftNode {
            image: image.clone(),
            children: None,
        });
    }
    while pending.len() > 2 {
        run.check()?;
        let Reverse((a, left)) = pending.pop().expect("left factor");
        let Reverse((b, right)) = pending.pop().expect("right factor");
        let image = nodes[left].image.multiply(&nodes[right].image, run)?;
        pending.push(Reverse((a + b, nodes.len())));
        nodes.push(LiftNode {
            image,
            children: Some((left, right)),
        });
    }
    // The root's product is the supplied target modulo the prime; no need
    // to multiply it again.
    let Reverse((_, left)) = pending.pop().expect("left root branch");
    let Reverse((_, right)) = pending.pop().expect("right root branch");
    Ok((nodes, left, right))
}

fn lift_degree_tree(
    target: IntegerPolynomial,
    nodes: &[LiftNode],
    index: usize,
    precision: &Integer,
    output: &mut [IntegerPolynomial],
    run: &Run,
) -> Result<(), PolynomialError> {
    run.check()?;
    if let Some((left, right)) = nodes[index].children {
        let (g, h) = pair(
            &target,
            &nodes[left].image,
            &nodes[right].image,
            precision,
            run,
        )?;
        lift_degree_tree(g, nodes, left, precision, output, run)?;
        lift_degree_tree(h, nodes, right, precision, output, run)?;
    } else {
        // Leaves keep their original order for recombination masks.
        output[index] = target;
    }
    Ok(())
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
    if parts.len() > 2 && input.coefficients().len() > 256 {
        let (nodes, left, right) = degree_tree(parts, run)?;
        output.resize_with(parts.len(), IntegerPolynomial::zero);
        let (g, h) = pair(
            &target,
            &nodes[left].image,
            &nodes[right].image,
            &modulus,
            run,
        )?;
        lift_degree_tree(g, &nodes, left, &modulus, &mut output, run)?;
        lift_degree_tree(h, &nodes, right, &modulus, &mut output, run)?;
    } else {
        tree(target, parts, &modulus, &mut output, run)?;
    }
    Ok((modulus, output))
}
