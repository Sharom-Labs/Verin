//! Modular matrix batches for rational graded reverse lexicographic bases.
//! Homogenization supplies the graded dimensions used to certify the lift;
//! the homogenizing variable is last so that setting it to one preserves
//! leading terms in the requested order.

mod certificate;
mod matrix;

use verin_arithmetic::{Integer, Rational};
use verin_execution::Run;
use verin_number_theory::{Modulus, is_prime_u64, remainder_u64};

use super::buchberger::interreduce;
use super::coefficients::{Integers, Residues};
use super::convert;
use super::packed::Layout;
use super::pairs::update;
use super::reduction::{Divisor, Divisors, Element, normalize, reduce};
use super::sparse::{Sparse, divides, mask};
use crate::{MonomialOrder, PolynomialError};

const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;
// Learned plans are an optional cache, never a condition for continuing
// the matrix computation. This counts retained column references.
const TRACE_ENTRIES: usize = 32_000_000;

pub(super) fn basis(
    inputs: &[Sparse<Integer>],
    variables: usize,
    run: &Run,
) -> Result<Option<Vec<Sparse<Integer>>>, PolynomialError> {
    if !(6..=11).contains(&variables) {
        return Ok(None);
    }
    let nonzero = inputs.iter().filter(|p| !p.is_zero());
    let terms = nonzero.clone().map(Sparse::len).sum::<usize>();
    let max_degree = nonzero.clone().map(|p| p.leading()[0]).max().unwrap_or(0);
    // Small and purely linear systems usually do not amortize a modular image.
    if nonzero.clone().count() < variables || terms < 30 || max_degree < 2 {
        return Ok(None);
    }
    let homogeneous = nonzero
        .clone()
        .all(|p| (1..p.len()).all(|i| p.row(i)[0] == p.leading()[0]));
    let width = variables + 1 + usize::from(!homogeneous);
    let Some(layout) = Layout::for_width(width, max_degree) else {
        return Ok(None);
    };
    let inputs: Vec<_> = nonzero
        .map(|p| {
            if homogeneous {
                return p.clone();
            }
            let degree = p.leading()[0];
            let mut result = Sparse::with_capacity(width, p.len());
            let mut term = vec![0; width];
            term[0] = degree;
            for i in 0..p.len() {
                term[1..width - 1].copy_from_slice(&p.row(i)[1..]);
                term[width - 1] = degree - p.row(i)[0];
                result.push(&term, p.coefficients[i].clone());
            }
            result
        })
        .collect();

    let mut combined = Integer::ONE;
    let mut values = Vec::new();
    let mut trace = None;
    let mut matching_images = 0;
    let mut rejected_images = 0;
    let mut window = 64usize;
    let mut scanned = 0;
    let mut learn = true;
    let mut next_prime = (1u64 << 31) - 1;
    // A growing reconstruction is progress, not a reason to start over
    // with rational Buchberger. Stop only at the caller's limit or if no
    // further prime fits this machine-word modular kernel.
    while next_prime >= 3 {
        run.check()?;
        while next_prime >= 3 && !is_prime_u64(next_prime) {
            next_prime -= 2;
        }
        if next_prime < 3 {
            break;
        }
        // A poisoned CRT prefix must not trap the lift indefinitely when
        // later good images have the same support. Retry with fresh primes,
        // a larger window, and without optimistic trace replay.
        if scanned == window {
            scanned = 0;
            window = window.saturating_mul(2);
            combined = Integer::ONE;
            values.clear();
            trace = None;
            learn = false;
            matching_images = 0;
            rejected_images = 0;
        }
        scanned += 1;
        let prime = next_prime;
        next_prime -= 2;
        let modulus = Modulus::new(prime).expect("prime modulus");
        // In particular, don't use a reduction that erased an entire input
        // or changed its highest degree.
        if inputs
            .iter()
            .any(|p| remainder_u64(&p.coefficients[0], prime) == 0)
        {
            continue;
        }
        let mods: Vec<_> = inputs
            .iter()
            .map(|p| convert::residues(p, modulus))
            .collect();
        let ring = Residues { modulus, run };
        let Some(image) = image(&ring, layout, width, &mods, &mut trace, learn)? else {
            return Ok(None);
        };
        if !values.is_empty() && !matching_support(&values, &image) {
            rejected_images += 1;
            if matching_images > 1 && rejected_images < 4 {
                continue;
            }
            // A rare bad first image must not trap the reconstruction in
            // a support pattern that no other prime can confirm.
            values.clear();
            combined = Integer::ONE;
            matching_images = 0;
            trace = None;
        }
        matching_images += 1;
        rejected_images = 0;
        accumulate(&mut values, &mut combined, &image, &ring)?;
        if let Some(candidate) = reconstruct(&values, &combined, run)? {
            if !certificate::verify(&inputs, &candidate, run)? {
                // Give a later prime a chance to discover rows that were
                // zero at the prime that built the learned trace.
                trace = None;
                continue;
            }
            if homogeneous {
                return Ok(Some(candidate.into_iter().map(|p| p.polynomial).collect()));
            }
            return Ok(Some(certificate::dehomogenize(candidate, run)?));
        }
    }
    Ok(None)
}

fn image(
    ring: &Residues<'_>,
    layout: Layout,
    width: usize,
    inputs: &[Sparse<u64>],
    trace: &mut Option<Trace>,
    learn: bool,
) -> Result<Option<Vec<Element<u64>>>, PolynomialError> {
    let mut elements = Vec::new();
    let mut keys = Vec::new();
    let mut basis = Vec::new();
    let mut pairs = Vec::new();
    let mut sorted: Vec<_> = inputs.iter().collect();
    sorted.sort_by(|a, b| super::sparse::compare(ORDER, a.leading(), b.leading()));
    let add = |element: Element<u64>,
               elements: &mut Vec<_>,
               basis: &mut Vec<_>,
               pairs: &mut Vec<_>,
               keys: &mut Vec<_>| {
        keys.push(
            (0..element.polynomial.len())
                .map(|i| layout.pack(element.polynomial.row(i)))
                .collect(),
        );
        let index = elements.len();
        elements.push(element);
        update(elements, basis, pairs, index)
    };
    for polynomial in sorted {
        let divisors = Divisors {
            elements: &elements,
            list: &basis,
        };
        let mut remainder = reduce(ring, ORDER, plain(polynomial.clone()), 0, &divisors, None)?;
        if remainder.polynomial.is_zero() {
            continue;
        }
        normalize(ring, &mut remainder)?;
        add(remainder, &mut elements, &mut basis, &mut pairs, &mut keys)?;
    }
    if let Some(trace) = trace.as_ref()
        && let Some(image) = trace.replay(ring, layout, width, &elements)?
    {
        return Ok(Some(image));
    }
    let initial = elements.len();
    let mut plans = Vec::new();
    let mut plan_entries = 0;
    let record = learn && trace.is_none();
    while !pairs.is_empty() {
        let mut shortest = basis.clone();
        shortest.sort_by_key(|d| elements[d.element].polynomial.len());
        let divisors = Divisors {
            elements: &elements,
            list: &shortest,
        };
        let (batch, plan) =
            matrix::prepare_batch(ring, layout, width, &divisors, &keys, &mut pairs)?;
        let Some(mut plan) = plan else {
            return Ok(None);
        };
        let begin = elements.len();
        let mut emitted = Vec::new();
        let results = plan.reduce(ring, layout, width, &elements, &mut emitted)?;
        if record && !emitted.is_empty() {
            // No zero target contributes a pivot. When most targets were
            // zero, regenerate just the necessary symbolic closure instead
            // of storing the large original batch in the trace.
            let accepted: Vec<_> = emitted.iter().map(|&i| batch[i].clone()).collect();
            if emitted.len() * 4 < batch.len() {
                if let Some(compact) =
                    matrix::prepare(ring, layout, width, &divisors, &keys, &accepted)?
                {
                    plan = compact;
                } else {
                    plan.keep_targets(&emitted);
                }
            } else {
                plan.keep_targets(&emitted);
            }
            let replay = if plan.entries <= TRACE_ENTRIES - plan_entries {
                plan_entries += plan.entries;
                ReplayPlan::Cached(plan)
            } else {
                // Do not discard the entire learned trace when the cache
                // fills. Rebuild only this emitting step on later primes.
                ReplayPlan::Rebuild {
                    pairs: accepted,
                    divisors: shortest,
                }
            };
            plans.push((replay, begin..begin + results.len()));
        }
        for row in results {
            add(row, &mut elements, &mut basis, &mut pairs, &mut keys)?;
        }
    }
    let result = interreduce(ring, ORDER, &elements, &basis)?;
    if record {
        *trace = Some(Trace {
            initial,
            plans,
            basis,
            keys,
        });
    }
    Ok(Some(result))
}

/// A learned symbolic layout is valid only while every source keeps its
/// support. Unexpected cancellation restarts symbolic preprocessing.
struct Trace {
    initial: usize,
    plans: Vec<(ReplayPlan, std::ops::Range<usize>)>,
    basis: Vec<Divisor>,
    keys: Vec<Vec<u64>>,
}

enum ReplayPlan {
    Cached(matrix::Plan),
    Rebuild {
        pairs: Vec<super::pairs::Pair>,
        divisors: Vec<Divisor>,
    },
}

impl Trace {
    fn replay(
        &self,
        ring: &Residues<'_>,
        layout: Layout,
        width: usize,
        initial: &[Element<u64>],
    ) -> Result<Option<Vec<Element<u64>>>, PolynomialError> {
        if initial.len() != self.initial
            || initial
                .iter()
                .zip(&self.keys)
                .any(|(g, keys)| !support_matches(g, layout, keys))
        {
            return Ok(None);
        }
        let mut elements = initial.to_vec();
        let mut emitted = Vec::new();
        for (step, indices) in &self.plans {
            emitted.clear();
            let rebuilt;
            let plan = match step {
                ReplayPlan::Cached(plan) => plan,
                ReplayPlan::Rebuild { pairs, divisors } => {
                    let divisions = Divisors {
                        elements: &elements,
                        list: divisors,
                    };
                    let Some(plan) =
                        matrix::prepare(ring, layout, width, &divisions, &self.keys, pairs)?
                    else {
                        return Ok(None);
                    };
                    rebuilt = plan;
                    &rebuilt
                }
            };
            let polys = plan.reduce(ring, layout, width, &elements, &mut emitted)?;
            if polys.len() != indices.len()
                || polys
                    .iter()
                    .zip(&self.keys[indices.clone()])
                    .any(|(g, keys)| !support_matches(g, layout, keys))
            {
                return Ok(None);
            }
            elements.extend(polys);
        }
        interreduce(ring, ORDER, &elements, &self.basis).map(Some)
    }
}

fn support_matches(element: &Element<u64>, layout: Layout, keys: &[u64]) -> bool {
    let poly = &element.polynomial;
    poly.exponents
        .chunks_exact(poly.width)
        .map(|row| layout.pack(row))
        .eq(keys.iter().copied())
}

fn matching_support(values: &[Sparse<Integer>], image: &[Element<u64>]) -> bool {
    values.len() == image.len()
        && values
            .iter()
            .zip(image)
            .all(|(a, b)| a.exponents == b.polynomial.exponents)
}

fn accumulate(
    values: &mut Vec<Sparse<Integer>>,
    combined: &mut Integer,
    image: &[Element<u64>],
    ring: &Residues<'_>,
) -> Result<(), PolynomialError> {
    let p = ring.modulus.value();
    if values.is_empty() {
        for element in image {
            let poly = &element.polynomial;
            values.push(Sparse {
                width: poly.width,
                exponents: poly.exponents.clone(),
                coefficients: poly
                    .coefficients
                    .iter()
                    .map(|&v| Integer::from_u64(v))
                    .collect(),
            });
        }
    } else {
        let inverse = ring
            .modulus
            .inverse(remainder_u64(combined, p))
            .expect("distinct primes");
        let field = Field::new(ring.modulus);
        for (lift, image) in values.iter_mut().zip(image) {
            ring.run.check()?;
            for (r, &a) in lift
                .coefficients
                .iter_mut()
                .zip(&image.polynomial.coefficients)
                .skip(1)
            {
                let delta = ring.modulus.subtract(a, remainder_u64(r, p));
                if delta != 0 {
                    let digit = field.reduce(delta * inverse);
                    *r = r.add(&combined.multiply(&Integer::from_u64(digit), ring.run)?);
                }
            }
        }
    }
    combined.multiply_assign(&Integer::from_u64(p), ring.run)?;
    Ok(())
}

fn reconstruct(
    values: &[Sparse<Integer>],
    modulus: &Integer,
    run: &Run,
) -> Result<Option<Vec<Element<Integer>>>, PolynomialError> {
    let bound = Integer::ONE.shift_left((modulus.bit_length() - 1) / 2);
    let ring = Integers { run };
    let mut result = Vec::with_capacity(values.len());
    for row in values {
        run.check()?;
        // A few coefficients often reveal the whole row's common
        // denominator. Check the size of the centered numerators before
        // trying that lift; the independent certificate still decides.
        if row.len() >= 8 {
            let mut denominator = Integer::ONE;
            for i in [1, row.len() / 2, row.len() - 1] {
                let Some(q) = rational_coefficient(&row.coefficients[i], modulus, &bound, run)?
                else {
                    return Ok(None);
                };
                let d = q.denominator();
                let gcd = denominator.gcd(d, run)?;
                denominator = denominator.divide_floor(&gcd, run)?.0.multiply(d, run)?;
            }
            let mut coeffs = vec![denominator.clone()];
            for residue in &row.coefficients[1..] {
                let mut value = residue
                    .multiply(&denominator, run)?
                    .divide_floor(modulus, run)?
                    .1;
                if value.shift_left(1) > *modulus {
                    value = value.subtract(modulus);
                }
                if value.is_zero() || value.abs() >= bound {
                    break;
                }
                coeffs.push(value);
            }
            if coeffs.len() == row.len() {
                let mut poly = plain(Sparse {
                    width: row.width,
                    exponents: row.exponents.clone(),
                    coefficients: coeffs,
                });
                normalize(&ring, &mut poly)?;
                result.push(poly);
                continue;
            }
        }
        let mut rational = Sparse::with_capacity(row.width, row.len());
        rational.push(row.leading(), Rational::ONE);
        for i in 1..row.len() {
            let Some(coeff) = rational_coefficient(&row.coefficients[i], modulus, &bound, run)?
            else {
                return Ok(None);
            };
            rational.push(row.row(i), coeff);
        }
        let mut poly = plain(convert::cleared(&rational, run)?);
        normalize(&ring, &mut poly)?;
        result.push(poly);
    }
    Ok(Some(result))
}

fn rational_coefficient(
    residue: &Integer,
    modulus: &Integer,
    bound: &Integer,
    run: &Run,
) -> Result<Option<Rational>, PolynomialError> {
    let (mut r0, mut r) = (modulus.clone(), residue.clone());
    let (mut s0, mut s) = (Integer::ZERO, Integer::ONE);
    while &r >= bound {
        let (q, rem) = r0.divide_floor(&r, run)?;
        (r0, r) = (r, rem);
        let next = s0.subtract(&q.multiply(&s, run)?);
        (s0, s) = (s, next);
    }
    if r.is_zero() || s.is_zero() || &s.abs() >= bound {
        return Ok(None);
    }
    Ok(Some(Rational::new(r, s, run)?))
}

struct Field {
    p: u64,
    reciprocal: u64,
}

impl Field {
    fn new(modulus: Modulus) -> Self {
        let p = modulus.value();
        Self {
            p,
            reciprocal: ((1u128 << 64) / u128::from(p)) as u64,
        }
    }

    #[inline]
    fn reduce(&self, value: u64) -> u64 {
        let q = ((u128::from(value) * u128::from(self.reciprocal)) >> 64) as u64;
        let r = value - q * self.p;
        if r < self.p { r } else { r - self.p }
    }
}

pub(super) fn plain<V: Clone>(polynomial: Sparse<V>) -> Element<V> {
    let sugar = u64::from(polynomial.leading()[0]);
    Element {
        polynomial,
        cofactors: Vec::new(),
        sugar,
    }
}
