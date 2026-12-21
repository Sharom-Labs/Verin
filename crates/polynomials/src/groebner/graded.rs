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
const MAX_PRIMES: usize = 48;
const MAX_ELEMENTS: usize = 2500;
const MAX_TERMS: usize = 300_000;
const MAX_TRACE_ENTRIES: usize = 12_000_000;

pub(super) fn basis(
    inputs: &[Sparse<Integer>],
    variables: usize,
    run: &Run,
) -> Result<Option<Vec<Sparse<Integer>>>, PolynomialError> {
    if !(6..=10).contains(&variables) {
        return Ok(None);
    }
    let nonzero = inputs.iter().filter(|p| !p.is_zero());
    let terms = nonzero.clone().map(Sparse::len).sum::<usize>();
    let max_degree = nonzero.clone().map(|p| p.leading()[0]).max().unwrap_or(0);
    // Small and purely linear systems usually do not amortize a modular image.
    if nonzero.clone().count() < variables || !(30..=MAX_TERMS).contains(&terms) || max_degree < 2 {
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
    let mut next_prime = (1u64 << 31) - 1;
    for _ in 0..MAX_PRIMES {
        run.check()?;
        while !is_prime_u64(next_prime) {
            next_prime -= 2;
        }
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
        let Some(image) = image(&ring, layout, width, &mods, &mut trace)? else {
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
) -> Result<Option<Vec<Element<u64>>>, PolynomialError> {
    let mut elements = Vec::new();
    let mut keys = Vec::new();
    let mut basis = Vec::new();
    let mut pairs = Vec::new();
    let mut sorted: Vec<_> = inputs.iter().collect();
    sorted.sort_by(|a, b| super::sparse::compare(ORDER, a.leading(), b.leading()));
    let mut entries = 0;
    let add = |element: Element<u64>,
               elements: &mut Vec<_>,
               basis: &mut Vec<_>,
               pairs: &mut Vec<_>,
               keys: &mut Vec<_>,
               entries: &mut usize| {
        *entries += element.polynomial.len();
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
        add(
            remainder,
            &mut elements,
            &mut basis,
            &mut pairs,
            &mut keys,
            &mut entries,
        )?;
    }
    if let Some(trace) = trace.as_ref()
        && let Some(image) = trace.replay(ring, layout, width, &elements)?
    {
        return Ok(Some(image));
    }
    let initial = elements.len();
    let mut plans = Vec::new();
    let mut plan_entries = 0;
    while !pairs.is_empty() {
        if elements.len() >= MAX_ELEMENTS || entries >= MAX_TERMS {
            return Ok(None);
        }
        let batch = matrix::take_batch(&mut pairs);
        let divisors = Divisors {
            elements: &elements,
            list: &basis,
        };
        let Some(mut plan) = matrix::prepare(ring, layout, width, &divisors, &keys, &batch)? else {
            return Ok(None);
        };
        let begin = elements.len();
        let mut emitted = Vec::new();
        for row in plan.reduce(ring, layout, width, &elements, &mut emitted)? {
            add(
                row,
                &mut elements,
                &mut basis,
                &mut pairs,
                &mut keys,
                &mut entries,
            )?;
        }
        plan_entries += plan.entries;
        if trace.is_none() && plan_entries <= MAX_TRACE_ENTRIES {
            // Failed target rows don't contribute pivots. Replaying only
            // accepted rows still constructs members of the modular ideal,
            // which is all the Hilbert certificate requires of this image.
            plan.keep_targets(&emitted);
            if begin < elements.len() {
                plans.push((plan, begin..elements.len()));
            }
        }
    }
    let result = interreduce(ring, ORDER, &elements, &basis)?;
    if trace.is_none() && plan_entries <= MAX_TRACE_ENTRIES {
        *trace = Some(Trace {
            initial,
            plans,
            basis,
            exponents: elements
                .into_iter()
                .map(|e| e.polynomial.exponents)
                .collect(),
        });
    }
    Ok(Some(result))
}

/// A learned symbolic layout is valid only while every source keeps its
/// support. Unexpected cancellation restarts symbolic preprocessing.
struct Trace {
    initial: usize,
    plans: Vec<(matrix::Plan, std::ops::Range<usize>)>,
    basis: Vec<Divisor>,
    exponents: Vec<Vec<u32>>,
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
                .zip(&self.exponents)
                .any(|(g, rows)| g.polynomial.exponents != *rows)
        {
            return Ok(None);
        }
        let mut elements = initial.to_vec();
        let mut emitted = Vec::new();
        for (plan, indices) in &self.plans {
            emitted.clear();
            let polys = plan.reduce(ring, layout, width, &elements, &mut emitted)?;
            if polys.len() != indices.len()
                || polys
                    .iter()
                    .zip(&self.exponents[indices.clone()])
                    .any(|(g, rows)| g.polynomial.exponents != *rows)
            {
                return Ok(None);
            }
            elements.extend(polys);
        }
        interreduce(ring, ORDER, &elements, &self.basis).map(Some)
    }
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
