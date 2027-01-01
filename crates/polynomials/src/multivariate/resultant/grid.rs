//! Resultants with several parameters by evaluation and interpolation
//! (Collins, "The calculation of multivariate polynomial resultants",
//! 1971), which avoids the growth of a remainder sequence's coefficients.
//!
//! Modulo a prime, the last parameter takes enough values for the degree
//! of the resultant in it, and each image, with one parameter less, is
//! computed the same way. The Sylvester determinant commutes with these
//! substitutions as long as both leading coefficients survive. The degree
//! bounds come from the Sylvester matrix and the coefficient bound from
//! Hadamard's inequality, so the result is proved, not probable.

use verin_arithmetic::Integer;
use verin_execution::{Run, map_in_order};
use verin_number_theory::{Modulus, remainder_u64};

use super::modular::{bound_bits, field_resultant, mul};
use crate::primes::previous_prime;
use crate::{Monomial, MultivariateIntegerPolynomial as Polynomial, PolynomialError};

/// Smaller degrees in the main variable stay with the subresultant
/// sequence, whose coefficients have little room to grow.
const MINIMUM_DEGREE: usize = 2;

/// Most coefficients of the resultant within the degree bounds.
const MAXIMUM_GRID: usize = 1 << 18;

/// Most word operations, estimated, over all primes.
const MAXIMUM_WORK: u64 = 1 << 34;

const MAXIMUM_BITS: u64 = 96_000;

/// Terms by mixed-radix key of the exponents, the last parameter's digit
/// lowest, in decreasing order.
type Terms = Vec<(u64, u64)>;

/// One parameter that occurs in the inputs.
struct Parameter {
    variable: usize,
    /// One more than its largest exponent in the inputs.
    radix: u64,
    /// The bound on its degree in the resultant.
    degree: usize,
}

/// The resultant of polynomials with at least two parameters, or `None`
/// when the subresultant sequence is the better choice.
pub(super) fn resultant(
    a: &[Polynomial],
    b: &[Polynomial],
    run: &Run,
) -> Result<Option<Polynomial>, PolynomialError> {
    let (m, n) = (a.len() - 1, b.len() - 1);
    if m.min(n) < MINIMUM_DEGREE || m.max(n) > MAXIMUM_GRID {
        return Ok(None);
    }
    let terms: usize = a.iter().chain(b).map(|c| c.terms().len()).sum();
    if !is_dense_enough(m, n, terms, 1) {
        return Ok(None);
    }
    let template = &a[0];
    let Some(parameters) = parameters(a, b) else {
        return Ok(None);
    };
    let grid = parameters
        .iter()
        .try_fold(1usize, |size, parameter| {
            size.checked_mul(parameter.degree.checked_add(1)?)
        })
        .filter(|&size| size <= MAXIMUM_GRID);
    let Some(grid) = grid.filter(|_| parameters.len() >= 2) else {
        return Ok(None);
    };
    if !is_dense_enough(m, n, terms, grid) {
        return Ok(None);
    }
    let bits = bound_bits(a, b, run)?;
    if bits > MAXIMUM_BITS {
        return Ok(None);
    }
    // At each grid point a quadratic remainder sequence and the evaluation
    // of the last parameter, then the interpolation in each parameter.
    let degrees: usize = parameters.iter().map(|parameter| parameter.degree).sum();
    let point = (2 * m as u64 * n as u64) + (terms + degrees) as u64;
    let primes = bits / 30 + 1;
    if point.saturating_mul(grid as u64).saturating_mul(primes) > MAXIMUM_WORK {
        return Ok(None);
    }

    let mut lifted = vec![Integer::ZERO; grid];
    let mut product = Integer::ONE;
    let mut candidate = (1 << 31) - 1;
    // The bound decides how many primes are used, never the threads.
    while product.bit_length() <= bits + 1 {
        run.check()?;
        let missing = (bits + 2 - product.bit_length()).div_ceil(30) as usize;
        let batch: Vec<u64> = (0..run.threads().clamp(1, missing))
            .map(|_| previous_prime(&mut candidate))
            .collect();
        let images = map_in_order(run, &batch, |_, &prime| {
            image(a, b, &parameters, prime, run)
        })?;
        for (&prime, image) in batch.iter().zip(images) {
            let Some(image) = image else {
                continue;
            };
            let field = Modulus::new(prime).expect("a prime is nonzero");
            let inverse = field
                .inverse(remainder_u64(&product, prime))
                .expect("distinct primes");
            for (current, residue) in lifted.iter_mut().zip(image) {
                let difference = field.subtract(residue, remainder_u64(current, prime));
                let digit = mul(prime, difference, inverse);
                if digit != 0 {
                    *current = current.add(&product.multiply(&Integer::from_u64(digit), run)?);
                }
            }
            product = product.multiply(&Integer::from_u64(prime), run)?;
        }
    }
    let (half, _) = product.divide_floor(&Integer::from_i64(2), run)?;
    let mut exponents = vec![0u32; template.variable_count()];
    let mut terms = Vec::new();
    for (index, value) in lifted.into_iter().enumerate() {
        if value.is_zero() {
            continue;
        }
        let mut rest = index;
        for parameter in parameters.iter().rev() {
            exponents[parameter.variable] = (rest % (parameter.degree + 1)) as u32;
            rest /= parameter.degree + 1;
        }
        let value = if value > half {
            value.subtract(&product)
        } else {
            value
        };
        terms.push((Monomial::from_slice(&exponents), value));
    }
    Polynomial::new(template.variable_count(), template.order(), terms).map(Some)
}

/// With few terms a coefficient, the sequence stays sparse while the grid
/// doesn't. The limits come from instruction counts for two and three
/// parameters of degree up to 5.
fn is_dense_enough(m: usize, n: usize, terms: usize, grid: usize) -> bool {
    let coefficients = m + n + 2;
    if m.min(n) == 2 {
        return m.max(n) >= 6 && terms >= 5 * coefficients;
    }
    // A determinant of order m + n with two terms an entry can fill about
    // 2^(m + n) places.
    terms >= 3 * coefficients || (terms >= 2 * coefficients && grid <= 1 << (m + n + 6).min(18))
}

/// The parameters with their bounds, or `None` when a bound overflows or
/// the keys don't fit a word.
fn parameters(a: &[Polynomial], b: &[Polynomial]) -> Option<Vec<Parameter>> {
    let (m, n) = (a.len() - 1, b.len() - 1);
    let count = a[0].variable_count();
    let highest = |f: &[Polynomial]| {
        let mut degrees = vec![0u32; count];
        for (monomial, _) in f.iter().flat_map(Polynomial::terms) {
            for (degree, &exponent) in degrees.iter_mut().zip(monomial.exponents()) {
                *degree = (*degree).max(exponent);
            }
        }
        degrees
    };
    let mut result = Vec::new();
    let mut keys = 1u64;
    for (variable, (&left, &right)) in highest(a).iter().zip(&highest(b)).enumerate() {
        let radix = u64::from(left.max(right)) + 1;
        if radix == 1 {
            continue;
        }
        keys = keys.checked_mul(radix)?;
        // The Sylvester matrix has n rows of a's coefficients and m of b's.
        let degree = n
            .checked_mul(left as usize)?
            .checked_add(m.checked_mul(right as usize)?)?;
        result.push(Parameter {
            variable,
            radix,
            degree,
        });
    }
    Some(result)
}

/// The resultant modulo `prime` as dense coefficients, the last
/// parameter's exponent running fastest; `None` when the prime divides a
/// leading coefficient.
fn image(
    a: &[Polynomial],
    b: &[Polynomial],
    parameters: &[Parameter],
    prime: u64,
    run: &Run,
) -> Result<Option<Vec<u64>>, PolynomialError> {
    let reduce = |f: &[Polynomial]| -> Vec<Terms> {
        f.iter()
            .map(|coefficient| {
                let mut terms: Terms = coefficient
                    .terms()
                    .iter()
                    .filter_map(|(monomial, value)| {
                        let residue = remainder_u64(value, prime);
                        let key = parameters.iter().fold(0, |key, parameter| {
                            let exponent = monomial.exponents()[parameter.variable];
                            key * parameter.radix + u64::from(exponent)
                        });
                        (residue != 0).then_some((key, residue))
                    })
                    .collect();
                terms.sort_unstable_by_key(|term| std::cmp::Reverse(term.0));
                terms
            })
            .collect()
    };
    let (a, b) = (reduce(a), reduce(b));
    if a.last().is_none_or(Vec::is_empty) || b.last().is_none_or(Vec::is_empty) {
        return Ok(None);
    }
    let mut evaluation = Evaluation {
        field: Modulus::new(prime).expect("a prime is nonzero"),
        parameters,
        bases: parameters.iter().map(|_| None).collect(),
    };
    evaluation
        .resultant(&a, &b, parameters.len(), run)
        .map(Some)
}

/// The nodes with the coefficients of their Lagrange polynomials.
type Basis = (Vec<u64>, Vec<Vec<u64>>);

struct Evaluation<'a> {
    field: Modulus,
    parameters: &'a [Parameter],
    /// For each parameter the last nodes used with their Lagrange basis;
    /// nearly every image uses the same ones.
    bases: Vec<Option<Basis>>,
}

impl Evaluation<'_> {
    /// The resultant in the first `level` parameters; both leading
    /// coefficients are nonzero.
    fn resultant(
        &mut self,
        a: &[Terms],
        b: &[Terms],
        level: usize,
        run: &Run,
    ) -> Result<Vec<u64>, PolynomialError> {
        run.check()?;
        if level == 0 {
            let constants = |f: &[Terms]| -> Vec<u64> {
                f.iter()
                    .map(|terms| terms.first().map_or(0, |term| term.1))
                    .collect()
            };
            let value = field_resultant(&mut constants(a), &mut constants(b), self.field, run)?;
            return Ok(vec![value]);
        }
        let Parameter { radix, degree, .. } = self.parameters[level - 1];
        let mut nodes = Vec::with_capacity(degree + 1);
        let mut values = Vec::with_capacity(degree + 1);
        // As a polynomial in this parameter, each leading coefficient
        // vanishes at no more nodes than its degree there, and the two
        // degrees add up to at most `degree`. So one pass over twice as
        // many nodes finds enough.
        let mut node = 0;
        while nodes.len() <= degree {
            debug_assert!(node <= 2 * degree as u64);
            let left = self.substitute(a, radix, node);
            let right = self.substitute(b, radix, node);
            if left.last().is_some_and(|lead| !lead.is_empty())
                && right.last().is_some_and(|lead| !lead.is_empty())
            {
                values.push(self.resultant(&left, &right, level - 1, run)?);
                nodes.push(node);
            }
            node += 1;
        }
        self.prepare_basis(level - 1, &nodes);
        let basis = &self.bases[level - 1].as_ref().expect("just prepared").1;
        Ok(interpolate(&values, basis, self.field))
    }

    /// Sets the parameter of the lowest digit to `node`.
    fn substitute(&self, f: &[Terms], radix: u64, node: u64) -> Vec<Terms> {
        let prime = self.field.value();
        let mut powers = Vec::with_capacity(radix as usize);
        let mut power = 1;
        for _ in 0..radix {
            powers.push(power);
            power = mul(prime, power, node);
        }
        f.iter()
            .map(|terms| {
                let mut result: Terms = Vec::new();
                for &(key, value) in terms {
                    let value = mul(prime, value, powers[(key % radix) as usize]);
                    let key = key / radix;
                    match result.last_mut() {
                        Some(last) if last.0 == key => last.1 = self.field.add(last.1, value),
                        _ => {
                            drop_zero(&mut result);
                            result.push((key, value));
                        }
                    }
                }
                drop_zero(&mut result);
                result
            })
            .collect()
    }

    fn prepare_basis(&mut self, index: usize, nodes: &[u64]) {
        let stored = &mut self.bases[index];
        if stored.as_ref().is_none_or(|(known, _)| known != nodes) {
            *stored = Some((nodes.to_vec(), lagrange_basis(nodes, self.field)));
        }
    }
}

/// Drops a last term that cancelled.
fn drop_zero(terms: &mut Terms) {
    if terms.last().is_some_and(|term| term.1 == 0) {
        terms.pop();
    }
}

/// `basis[i]`: the coefficients, lowest first, of the polynomial that is
/// one at `nodes[i]` and zero at the other nodes.
fn lagrange_basis(nodes: &[u64], field: Modulus) -> Vec<Vec<u64>> {
    let prime = field.value();
    let mut master = vec![1];
    for &node in nodes {
        master.push(0);
        for index in (0..master.len()).rev() {
            let lower = if index > 0 { master[index - 1] } else { 0 };
            master[index] = field.subtract(lower, mul(prime, node, master[index]));
        }
    }
    nodes
        .iter()
        .map(|&node| {
            let mut quotient = vec![0; nodes.len()];
            let mut coefficient = 0;
            let mut value = 0;
            for index in (0..nodes.len()).rev() {
                coefficient = field.add(master[index + 1], mul(prime, node, coefficient));
                quotient[index] = coefficient;
                value = field.add(mul(prime, value, node), coefficient);
            }
            let inverse = field.inverse(value).expect("distinct nodes");
            for coefficient in &mut quotient {
                *coefficient = mul(prime, *coefficient, inverse);
            }
            quotient
        })
        .collect()
}

/// From `values[i][rest]` at node `i` to the coefficients, `power` running
/// faster than `rest`.
fn interpolate(values: &[Vec<u64>], basis: &[Vec<u64>], field: Modulus) -> Vec<u64> {
    let prime = field.value();
    // The prime is below 2^31: a sum below its square plus one more
    // product stays below 2^63.
    let square = prime * prime;
    let count = basis.len();
    let mut result = Vec::with_capacity(count * values[0].len());
    let mut sums = vec![0u64; count];
    for rest in 0..values[0].len() {
        sums.fill(0);
        for (values, basis) in values.iter().zip(basis) {
            let value = values[rest];
            if value == 0 {
                continue;
            }
            for (sum, &coefficient) in sums.iter_mut().zip(basis) {
                let next = *sum + value * coefficient;
                *sum = next.min(next.wrapping_sub(square));
            }
        }
        result.extend(sums.iter().map(|&sum| sum % prime));
    }
    result
}
