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
use super::reduction::{Divisors, Element, normalize, reduce};
use super::sparse::{Sparse, divides, mask};
use crate::{MonomialOrder, PolynomialError};

const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;
const MAX_PRIMES: usize = 48;
const MAX_ELEMENTS: usize = 2500;
const MAX_TERMS: usize = 300_000;

pub(super) fn basis(
    inputs: &[Sparse<Integer>],
    variables: usize,
    run: &Run,
) -> Result<Option<Vec<Sparse<Integer>>>, PolynomialError> {
    let nonzero = inputs.iter().filter(|p| !p.is_zero());
    // Short systems usually do not amortize even one modular image.
    if !(6..=10).contains(&variables)
        || nonzero.clone().count() < variables
        || nonzero.clone().map(Sparse::len).sum::<usize>() < 30
    {
        return Ok(None);
    }
    let homogeneous = nonzero
        .clone()
        .all(|p| (1..p.len()).all(|i| p.row(i)[0] == p.leading()[0]));
    let width = variables + 1 + usize::from(!homogeneous);
    let max_degree = nonzero.clone().map(|p| p.leading()[0]).max().unwrap_or(0);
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
        let Some(image) = image(&ring, layout, width, &mods)? else {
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
        }
        matching_images += 1;
        rejected_images = 0;
        accumulate(&mut values, &mut combined, &image, &ring)?;
        if let Some(candidate) = reconstruct(&values, &combined, run)?
            && certificate::verify(&inputs, &candidate, run)?
        {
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
    while !pairs.is_empty() {
        if elements.len() >= MAX_ELEMENTS || entries >= MAX_TERMS {
            return Ok(None);
        }
        let batch = matrix::take_batch(&mut pairs);
        let divisors = Divisors {
            elements: &elements,
            list: &basis,
        };
        let Some(rows) = matrix::reduce_batch(ring, layout, width, &divisors, &keys, &batch)?
        else {
            return Ok(None);
        };
        for row in rows {
            add(
                row,
                &mut elements,
                &mut basis,
                &mut pairs,
                &mut keys,
                &mut entries,
            )?;
        }
    }
    interreduce(ring, ORDER, &elements, &basis).map(Some)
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
        let mut rational = Sparse::with_capacity(row.width, row.len());
        rational.push(row.leading(), Rational::ONE);
        for i in 1..row.len() {
            let (mut r0, mut r) = (modulus.clone(), row.coefficients[i].clone());
            let (mut s0, mut s) = (Integer::ZERO, Integer::ONE);
            while r >= bound {
                let (q, rem) = r0.divide_floor(&r, run)?;
                (r0, r) = (r, rem);
                let next = s0.subtract(&q.multiply(&s, run)?);
                (s0, s) = (s, next);
            }
            if r.is_zero() || s.is_zero() || s.abs() >= bound {
                return Ok(None);
            }
            rational.push(row.row(i), Rational::new(r, s, run)?);
        }
        let mut poly = plain(convert::cleared(&rational, run)?);
        normalize(&ring, &mut poly)?;
        result.push(poly);
    }
    Ok(Some(result))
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

fn plain<V: Clone>(polynomial: Sparse<V>) -> Element<V> {
    let sugar = u64::from(polynomial.leading()[0]);
    Element {
        polynomial,
        cofactors: Vec::new(),
        sugar,
    }
}
