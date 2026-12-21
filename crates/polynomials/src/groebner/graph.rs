//! Modular lexicographic elimination of a polynomial graph. For generators
//! `v[i] - f[i](t)`, exact substitution certifies ideal membership without
//! tracking long Buchberger cofactors through the modular reductions.

use verin_arithmetic::{Integer, Rational};
use verin_execution::Run;
use verin_number_theory::{Modulus, is_prime_u64, remainder_u64};

use super::coefficients::Integers;
use super::convert;
use super::reduction::{Element, normalize};
use super::sparse::{Sparse, divides};
use crate::{IntegerPolynomial, ModularPolynomial, PolynomialError};

mod lift;

const MAX_PRIMES: usize = 128;
const MAX_POWER: usize = 128;
const MAX_WEIGHT: usize = 1536;
// Below this weighted size, keep the existing direct power products.
const MIN_SPARSE_PRODUCT_WEIGHT: usize = 64;
const SPARSE_PRODUCT_TERMS: usize = 4;

pub(super) fn basis(
    inputs: &[Sparse<Integer>],
    run: &Run,
) -> Result<Option<Vec<Sparse<Integer>>>, PolynomialError> {
    let [a, b] = inputs else { return Ok(None) };
    // In lex order the first row has the largest parameter exponent.
    // Reject small systems before allocating any univariate coefficients.
    if a.is_zero() || b.is_zero() || a.leading()[1].max(b.leading()[1]) < 6 {
        return Ok(None);
    }
    let Some((x, y)) = graph(a, b).or_else(|| graph(b, a)) else {
        return Ok(None);
    };
    let ring = Integers { run };
    let mut combined = Integer::ONE;
    let mut values: Vec<Sparse<Integer>> = Vec::new();
    let (Some(dx @ 1..), Some(dy @ 1..)) = (x.degree(), y.degree()) else {
        return Ok(None);
    };
    let weights = [dx, dy];
    let product_degree = dx * dy;
    if 6 * product_degree > MAX_WEIGHT {
        return Ok(None);
    }
    let mut weight_limit = 4 * product_degree;
    let mut p = (1u64 << 31) - 1;
    for _ in 0..MAX_PRIMES {
        run.check()?;
        while !is_prime_u64(p) {
            p -= 2;
        }
        let modulus = Modulus::new(p).expect("prime modulus");
        let prime = p;
        p -= 2;
        let image = loop {
            let image = image_basis([&x, &y], weights, weight_limit, modulus, run)?;
            if image.relations.is_empty()
                || image.relations.iter().map(Sparse::len).sum::<usize>() > 8_192
            {
                return Ok(None);
            }
            if spans_staircase(&image.relations, weights, weight_limit, run)? {
                break image;
            }
            // Once reconstruction starts, keep the window and support
            // from its first good prime. Skip any incompatible image.
            if !values.is_empty() {
                break Image::default();
            }
            if weight_limit == MAX_WEIGHT {
                return Ok(None);
            }
            weight_limit = (weight_limit + weight_limit / 2).min(MAX_WEIGHT);
        };
        if image.relations.is_empty() {
            continue;
        }
        if values.is_empty() {
            if let Some(basis) = lift::basis(&image, [&x, &y], modulus, &ring)? {
                return Ok(Some(basis));
            }
            for row in &image.relations {
                let mut lifted = Sparse::with_capacity(4, row.len());
                for j in 0..row.len() {
                    lifted.push(row.row(j), Integer::from_u64(row.coefficients[j]));
                }
                values.push(lifted);
            }
            combined = Integer::from_u64(prime);
        } else if compatible(&values, &image.relations) {
            let inverse = modulus
                .inverse(remainder_u64(&combined, prime))
                .expect("distinct primes");
            for (lift, entry) in values.iter_mut().zip(&image.relations) {
                for (residue, &target) in lift.coefficients.iter_mut().zip(&entry.coefficients) {
                    let step = modulus.multiply(
                        inverse,
                        modulus.subtract(target, remainder_u64(residue, prime)),
                    );
                    *residue = residue.add(&combined.multiply(&Integer::from_u64(step), run)?);
                }
            }
            combined = combined.multiply(&Integer::from_u64(prime), run)?;
        } else {
            continue;
        }
        let Some(candidate) = reconstruct(&values, &combined, &ring)? else {
            continue;
        };
        if vanishes_on_graph(&candidate, [&x, &y], &ring)? {
            return Ok(Some(
                candidate
                    .into_iter()
                    .map(|entry| entry.polynomial)
                    .collect(),
            ));
        }
    }
    Ok(None)
}

/// The modular elimination kept an independent set of images for *all*
/// standard monomials inside the weight window. Certify that any relation
/// among the standard monomials must lie inside that window, even over Q.
///
/// Pure t and x leaders bound their exponents. Each remaining (t, x) pair
/// has either finitely many y powers, all of which must fit the window, or
/// infinitely many. In the latter case, require distinct leading parameter
/// degrees modulo deg(y(t)). Then every image above the window has a
/// distinct leading degree and cannot occur in a dependence. Independence
/// in one prime image proves independence over Q inside the window.
fn spans_staircase(
    basis: &[Sparse<u64>],
    [dx, dy]: [usize; 2],
    window: usize,
    run: &Run,
) -> Result<bool, PolynomialError> {
    let pure = |axis: usize| {
        basis.iter().find_map(|p| {
            let m = p.leading();
            (m[axis] != 0 && m[axis] == m[0]).then_some(m[axis] as usize)
        })
    };
    let (Some(t_bound), Some(x_bound)) = (pure(1), pure(2)) else {
        return Ok(false);
    };
    let mut residues = vec![false; dy];
    for i in 0..t_bound {
        run.check()?;
        for j in 0..x_bound {
            let first_excluded = basis
                .iter()
                .map(Sparse::leading)
                .filter(|m| m[1] as usize <= i && m[2] as usize <= j)
                .map(|m| m[3] as usize)
                .min();
            let base = i + dx * j;
            match first_excluded {
                Some(0) => {}
                Some(k) if base + dy * (k - 1) <= window => {}
                Some(_) => return Ok(false),
                None if !residues[base % dy] => residues[base % dy] = true,
                None => return Ok(false),
            }
        }
    }
    Ok(true)
}

struct Pivot {
    /// Monic image in the parameter, indexed by parameter exponent.
    coefficients: Vec<u64>,
    column: usize,
    inverse: u64,
    /// Earlier pivot columns subtracted before normalizing this column.
    reductions: Vec<(usize, u64)>,
}

#[derive(Default)]
struct Image {
    relations: Vec<Sparse<u64>>,
    independent: Vec<[u32; 4]>,
    pivot_degrees: Vec<usize>,
    pivots: Vec<Option<Pivot>>,
}

/// Enumerate monomials by increasing lexicographic order inside a weighted
/// degree window. Evaluation on the graph sends each to one univariate
/// column. A dependency is a candidate relation; its leading monomial
/// prunes all multiples. The staircase check certifies that the window
/// contains enough columns to prove independence outside it too.
fn image_basis(
    lifts: [&IntegerPolynomial; 2],
    [dx, dy]: [usize; 2],
    limit: usize,
    modulus: Modulus,
    run: &Run,
) -> Result<Image, PolynomialError> {
    let p = modulus.value();
    let reciprocal = ((1u128 << 64) / u128::from(p)) as u64;
    let powers = |f, max| -> Result<Vec<ModularPolynomial>, PolynomialError> {
        let f = ModularPolynomial::from_integer_polynomial(f, modulus);
        let mut powers = vec![ModularPolynomial::constant(modulus, 1)];
        for _ in 0..max {
            powers.push(powers.last().unwrap().multiply(&f, run)?);
        }
        Ok(powers)
    };
    // For a wide graph with sparse generators, walk the product grid by
    // one sparse multiplication rather than convolving two dense powers.
    let sparse = (dx * dy >= MIN_SPARSE_PRODUCT_WEIGHT).then(|| {
        lifts.map(|poly| {
            poly.coefficients()
                .iter()
                .enumerate()
                .filter(|(_, c)| !c.is_zero())
                .take(SPARSE_PRODUCT_TERMS + 1)
                .map(|(i, c)| (i, remainder_u64(c, p)))
                .collect::<Vec<_>>()
        })
    });
    let sparse = sparse.filter(|terms| terms.iter().all(|axis| axis.len() <= SPARSE_PRODUCT_TERMS));
    let dense = if sparse.is_none() {
        Some((powers(lifts[0], limit / dx)?, powers(lifts[1], limit / dy)?))
    } else {
        None
    };
    let mut basis: Vec<Sparse<u64>> = Vec::new();
    let mut independent = Vec::<[u32; 4]>::new();
    let mut pivot_degrees = Vec::new();
    let mut pivots: Vec<Option<Pivot>> = (0..=limit).map(|_| None).collect();
    let mut products: Vec<Vec<Option<ModularPolynomial>>> = (0..=limit / dx)
        .map(|j| vec![None; 1 + (limit - dx * j) / dy])
        .collect();
    for i in 0..=limit {
        run.check()?;
        for j in 0..=(limit - i) / dx {
            run.check()?;
            for k in 0..=(limit - i - j * dx) / dy {
                let row = [(i + j + k) as u32, i as u32, j as u32, k as u32];
                if basis.iter().any(|g| divides(g.leading(), &row)) {
                    continue;
                }
                if products[j][k].is_none() {
                    let product = if let Some((xs, ys)) = &dense {
                        xs[j].multiply(&ys[k], run)?
                    } else {
                        let terms = sparse.as_ref().expect("sparse product grid");
                        // A predecessor was visited earlier in lex order.
                        // If it had been pruned by a leader, this multiple
                        // would also have been pruned.
                        if k != 0 {
                            multiply_sparse(
                                products[j][k - 1].as_ref().expect("visited predecessor"),
                                &terms[1],
                                modulus,
                                reciprocal,
                            )
                        } else if j != 0 {
                            multiply_sparse(
                                products[j - 1][0].as_ref().expect("visited predecessor"),
                                &terms[0],
                                modulus,
                                reciprocal,
                            )
                        } else {
                            ModularPolynomial::constant(modulus, 1)
                        }
                    };
                    products[j][k] = Some(product);
                }
                let product = products[j][k].as_ref().expect("initialized graph product");
                let mut coefficients = vec![0; i];
                coefficients.extend_from_slice(product.coefficients());
                let mut reductions = Vec::new();
                loop {
                    while coefficients.last() == Some(&0) {
                        coefficients.pop();
                    }
                    let Some(&lead) = coefficients.last() else {
                        basis.push(relation(
                            &row,
                            &independent,
                            &reductions,
                            &pivot_degrees,
                            &pivots,
                            modulus,
                        ));
                        break;
                    };
                    let degree = coefficients.len() - 1;
                    let slot = &mut pivots[degree];
                    if let Some(pivot) = slot {
                        cancel(&mut coefficients, &pivot.coefficients, lead, p, reciprocal);
                        reductions.push((pivot.column, lead));
                    } else {
                        let inverse = modulus.inverse(lead).expect("nonzero over prime");
                        for c in &mut coefficients {
                            *c = (*c * inverse) % p;
                        }
                        *slot = Some(Pivot {
                            coefficients,
                            column: independent.len(),
                            inverse,
                            reductions,
                        });
                        independent.push(row);
                        pivot_degrees.push(degree);
                        break;
                    }
                }
            }
        }
    }
    basis.reverse();
    Ok(Image {
        relations: basis,
        independent,
        pivot_degrees,
        pivots,
    })
}

fn multiply_sparse(
    column: &ModularPolynomial,
    terms: &[(usize, u64)],
    modulus: Modulus,
    reciprocal: u64,
) -> ModularPolynomial {
    let mut coefficients = vec![0; column.coefficients().len() + terms.last().unwrap().0];
    for &(shift, factor) in terms {
        for (out, &value) in coefficients[shift..].iter_mut().zip(column.coefficients()) {
            *out += value * factor;
        }
    }
    // With at most four terms and a prime below 2^31, the unreduced
    // coefficient fits in a word. Reduce only after accumulating it.
    for value in &mut coefficients {
        *value = reduce_word(*value, modulus.value(), reciprocal);
    }
    coefficients.truncate(
        coefficients
            .iter()
            .rposition(|&v| v != 0)
            .map_or(0, |i| i + 1),
    );
    ModularPolynomial::from_normalized(modulus, coefficients)
}

/// Back-substitute only when a column vanishes. During elimination each
/// pivot keeps its reductions by earlier pivots instead of updating a dense
/// expression in the original monomials for every independent column.
fn relation(
    leading: &[u32; 4],
    independent: &[[u32; 4]],
    reductions: &[(usize, u64)],
    pivot_degrees: &[usize],
    pivots: &[Option<Pivot>],
    modulus: Modulus,
) -> Sparse<u64> {
    let mut weights = vec![0; independent.len()];
    for &(column, factor) in reductions {
        weights[column] = factor;
    }
    back_substitute(&mut weights, pivot_degrees, pivots, modulus);
    let mut result = Sparse::with_capacity(4, 1 + independent.len());
    result.push(leading, 1);
    for (monomial, weight) in independent.iter().zip(weights).rev() {
        if weight != 0 {
            result.push(monomial, modulus.negate(weight));
        }
    }
    result
}

/// Convert coefficients of pivot columns to coefficients of original columns.
fn back_substitute(
    weights: &mut [u64],
    pivot_degrees: &[usize],
    pivots: &[Option<Pivot>],
    modulus: Modulus,
) {
    let p = modulus.value();
    let reciprocal = ((1u128 << 64) / u128::from(p)) as u64;
    for (column, &degree) in pivot_degrees[..weights.len()].iter().enumerate().rev() {
        let weight = weights[column];
        if weight == 0 {
            continue;
        }
        let pivot = pivots[degree].as_ref().expect("recorded pivot");
        let factor = reduce_word(weight * pivot.inverse, p, reciprocal);
        weights[column] = factor;
        for &(earlier, scale) in &pivot.reductions {
            weights[earlier] =
                modulus.subtract(weights[earlier], reduce_word(factor * scale, p, reciprocal));
        }
    }
}

/// For an unsigned word, the reciprocal rounded down gives a quotient
/// that is exact or one too small. Correct it without dividing.
fn reduce_word(product: u64, p: u64, reciprocal: u64) -> u64 {
    let q = ((u128::from(product) * u128::from(reciprocal)) >> 64) as u64;
    let remainder = product - q * p;
    if remainder >= p {
        remainder - p
    } else {
        remainder
    }
}

/// Subtract a multiple of a row modulo a 31-bit prime.
fn cancel(row: &mut [u64], pivot: &[u64], factor: u64, p: u64, reciprocal: u64) {
    for (value, &source) in row.iter_mut().zip(pivot) {
        if source != 0 {
            let delta = reduce_word(source * factor, p, reciprocal);
            *value = if delta <= *value {
                *value - delta
            } else {
                *value + p - delta
            };
        }
    }
}

/// `t` is first in lex order and each other variable occurs once, linearly,
/// with coefficient ±1. Recognize the whole ideal, not a subset of it.
fn graph(
    x: &Sparse<Integer>,
    y: &Sparse<Integer>,
) -> Option<(IntegerPolynomial, IntegerPolynomial)> {
    let lift = |poly: &Sparse<Integer>, v| {
        let degree = poly.leading()[1] as usize;
        if degree > 64 {
            return None;
        }
        let mut scale = None;
        let mut result = vec![Integer::ZERO; degree + 1];
        for j in 0..poly.len() {
            let row = poly.row(j);
            let coefficient = &poly.coefficients[j];
            if row[v] == 1 && row[0] == 1 && coefficient.abs() == Integer::ONE {
                scale = Some(coefficient.signum() > 0);
            } else if row[2] == 0 && row[3] == 0 {
                result[row[1] as usize] = coefficient.clone();
            } else {
                return None;
            }
        }
        if scale? {
            for value in &mut result {
                *value = value.negate();
            }
        }
        Some(IntegerPolynomial::new(result))
    };
    Some((lift(x, 2)?, lift(y, 3)?))
}

fn compatible(values: &[Sparse<Integer>], image: &[Sparse<u64>]) -> bool {
    values.len() == image.len()
        && values
            .iter()
            .zip(image)
            .all(|(a, b)| a.len() == b.len() && (0..a.len()).all(|j| a.row(j) == b.row(j)))
}

fn reconstruct(
    values: &[Sparse<Integer>],
    modulus: &Integer,
    ring: &Integers<'_>,
) -> Result<Option<Vec<Element<Integer>>>, PolynomialError> {
    let bound = Integer::ONE.shift_left((modulus.bit_length() - 1) / 2);
    let mut result = Vec::with_capacity(values.len());
    for row in values {
        ring.run.check()?;
        let mut rational = Sparse::with_capacity(4, row.len());
        for j in 0..row.len() {
            let Some(coefficient) =
                reconstruct_coefficient(&row.coefficients[j], modulus, &bound, ring)?
            else {
                return Ok(None);
            };
            rational.push(row.row(j), coefficient);
        }
        let mut entry = plain(convert::cleared(&rational, ring.run)?);
        normalize(ring, &mut entry)?;
        result.push(entry);
    }
    Ok(Some(result))
}

/// Recover one rational coefficient with bounded numerator and denominator.
fn reconstruct_coefficient(
    residue: &Integer,
    modulus: &Integer,
    bound: &Integer,
    ring: &Integers<'_>,
) -> Result<Option<Rational>, PolynomialError> {
    // Extended Euclid: r is congruent to s * residue modulo modulus.
    let (mut r0, mut r) = (modulus.clone(), residue.clone());
    let (mut s0, mut s) = (Integer::ZERO, Integer::ONE);
    while &r >= bound {
        let (q, rem) = r0.divide_floor(&r, ring.run)?;
        (r0, r) = (r, rem);
        let next = s0.subtract(&q.multiply(&s, ring.run)?);
        (s0, s) = (s, next);
    }
    if s.is_zero() || &s.abs() >= bound || r.is_zero() {
        return Ok(None);
    }
    Ok(Some(Rational::new(r, s, ring.run)?))
}

fn plain(polynomial: Sparse<Integer>) -> Element<Integer> {
    Element {
        polynomial,
        cofactors: Vec::new(),
        sugar: 0,
    }
}

fn vanishes_on_graph(
    basis: &[Element<Integer>],
    lifts: [&IntegerPolynomial; 2],
    ring: &Integers<'_>,
) -> Result<bool, PolynomialError> {
    let mut powers = [
        vec![IntegerPolynomial::from_i64s(&[1])],
        vec![IntegerPolynomial::from_i64s(&[1])],
    ];
    // Candidate subset of the graph ideal: substitute both graph equations.
    for entry in basis {
        let poly = &entry.polynomial;
        let mut sum = IntegerPolynomial::zero();
        for j in 0..poly.len() {
            ring.run.check()?;
            let row = poly.row(j);
            if row[0] > MAX_POWER as u32 {
                return Ok(false);
            }
            for (k, powers) in powers.iter_mut().enumerate() {
                while powers.len() <= row[k + 2] as usize {
                    powers.push(powers.last().unwrap().multiply(lifts[k], ring.run)?);
                }
            }
            let term =
                powers[0][row[2] as usize].multiply(&powers[1][row[3] as usize], ring.run)?;
            let term = term.multiply(
                &IntegerPolynomial::constant(poly.coefficients[j].clone()),
                ring.run,
            )?;
            sum = sum.add(&term.shift(row[1] as usize));
        }
        if !sum.is_zero() {
            return Ok(false);
        }
    }
    // Every graph polynomial reduces to a combination of standard
    // monomials still vanishing on the graph. Staircase independence forces
    // that remainder to be zero, proving ideal equality and the basis
    // property without recomputing a characteristic-zero Gröbner basis.
    Ok(true)
}
