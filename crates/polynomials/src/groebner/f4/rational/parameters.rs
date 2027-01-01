//! Bases over a field of rational functions from images at points modulo
//! primes.
//!
//! **The curve.** The parameters `a_1, ..., a_k` are restricted to the curve
//! `a_i = c_i + z^(E^(i-1))`, so each coefficient of the basis becomes a
//! rational function of `z` alone. That is found from its values modulo a
//! prime ([`fractions`](super::fractions)). A monomial in the `a_i - c_i`
//! whose exponents are below `E` is read off the digits of its power of `z`
//! in base `E` (Kronecker's substitution). The shift by `c` has two purposes:
//! the denominators have a constant term, which makes them unique, and a
//! numerator and a denominator without a common factor keep none on a curve
//! that goes through no special point.
//!
//! **Choices that can fail.** `c` may be a bad point, `E` may be too small,
//! and a prime may be a bad one. A wrong `E` is noticed at another point that
//! is not on the curve, modulo the first prime. Whatever is left is found out
//! by the exact proof over the field of rational functions
//! ([`certify`]), and leads to other choices or to giving up, but never to a
//! wrong basis.

use verin_arithmetic::Integer;
use verin_number_theory::Modulus;

use super::super::super::certify::{self, homogeneous};
use super::super::super::coefficients::Coefficients;
use super::super::super::graded::plain;
use super::super::super::parameters::{INNER, ParameterPolynomials};
use super::super::super::reduction::{Element, remove_content};
use super::super::super::sparse::Sparse;
use super::super::engine::{Engine, Step, learn};
use super::super::field::{Field, HalfWord, Lanes};
use super::super::monomials::{FIELD_WIDTHS, Layout};
use super::super::pace::{Pace, Stop};
use super::ATTEMPTS;
use super::fractions::{Fraction, Interpolation, SPARE_VALUES};
use super::lift::{Further, lifted};
use super::primes::{LANES, Primes, residue, work_of_residues};
use super::trace::replay;
use crate::{Monomial, MonomialOrder, MultivariateIntegerPolynomial};

type Coefficient = MultivariateIntegerPolynomial;

/// The most points on the curve for one prime.
const MOST_POINTS: usize = 2048;

/// The most values to keep for one prime, 256 MiB.
const MOST_VALUES: usize = 1 << 26;

/// The reduced basis; the order is the lexicographic or the graded reverse
/// lexicographic one. `None` when F4 gives up.
pub(in crate::groebner::f4) fn basis(
    ring: &ParameterPolynomials<'_>,
    inputs: &[Sparse<Coefficient>],
    width: usize,
    order: MonomialOrder,
    pace: &Pace<'_>,
) -> Result<Option<Vec<Sparse<Coefficient>>>, Stop> {
    let inputs: Vec<&Sparse<Coefficient>> = inputs.iter().filter(|f| !f.is_zero()).collect();
    if inputs.iter().any(|f| f.is_constant()) {
        let mut one = Sparse::zero(width);
        one.push(&vec![0; width], ring.one());
        return Ok(Some(vec![one]));
    }
    let problem = Problem {
        ring,
        order,
        generators: inputs.iter().map(|f| homogeneous(f)).collect(),
    };
    for bits in FIELD_WIDTHS {
        let layout = Layout::homogeneous(width - 1, bits, order);
        match problem.attempts(&layout, pace) {
            Err(Stop::Overflow) => {}
            result => return result,
        }
    }
    Ok(None)
}

struct Problem<'a> {
    ring: &'a ParameterPolynomials<'a>,
    order: MonomialOrder,
    /// Homogeneous.
    generators: Vec<Sparse<Coefficient>>,
}

/// The computation at the first point.
struct First {
    engine: Engine<HalfWord>,
    steps: Vec<Step>,
}

/// `a_i = shift_i + z^(base^i)`, counted from 0.
struct Curve {
    shift: Vec<u32>,
    /// `E`; no exponent of a parameter less its shift reaches it.
    base: u64,
}

/// The powers of `z` in a fraction that occur. The constant of the
/// denominator is 1 and not among them.
struct Support {
    numerator: Vec<usize>,
    denominator: Vec<usize>,
}

impl Support {
    fn of(fraction: &Fraction) -> Support {
        let powers = |values: &[u32]| -> Vec<usize> {
            let terms = values.iter().enumerate();
            terms
                .filter(|(_, c)| **c != 0)
                .map(|(power, _)| power)
                .collect()
        };
        let mut denominator = powers(&fraction.denominator);
        denominator.remove(0);
        Support {
            numerator: powers(&fraction.numerator),
            denominator,
        }
    }

    fn len(&self) -> usize {
        self.numerator.len() + self.denominator.len()
    }

    /// Append the coefficients, and say whether there are no others.
    fn read(&self, fraction: &Fraction, values: &mut Vec<u32>) -> bool {
        let parts = [
            (&self.numerator, &fraction.numerator, 0),
            (&self.denominator, &fraction.denominator, 1),
        ];
        for (powers, coefficients, implied) in parts {
            let before = values.len();
            values.extend(
                powers
                    .iter()
                    .map(|&power| coefficients.get(power).copied().unwrap_or(0)),
            );
            let found = values[before..].iter().filter(|c| **c != 0).count();
            if found + implied != coefficients.iter().filter(|c| **c != 0).count() {
                return false;
            }
        }
        true
    }
}

impl Curve {
    /// Numbers that depend on the attempt only. All points of the curve have
    /// larger coordinates: coefficients that one writes down, as `a - 10`,
    /// rarely vanish there, and more bits would make the lift longer.
    fn new(parameters: usize, attempt: u64, base: u64) -> Curve {
        let mut state = attempt.wrapping_add(1).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let bound = 1u64 << (10 + 4 * attempt);
        let shift = (0..parameters)
            .map(|_| {
                state ^= state >> 29;
                state = state.wrapping_mul(0xbf58_476d_1ce4_e5b9);
                (bound + (state >> 32) % bound) as u32
            })
            .collect();
        Curve { shift, base }
    }

    fn point(&self, z: u64, prime: Modulus) -> Vec<u64> {
        let mut power = z;
        let mut point = Vec::with_capacity(self.shift.len());
        for &shift in &self.shift {
            point.push(prime.add(prime.reduce(u64::from(shift)), power));
            power = prime.power(power, self.base);
        }
        point
    }

    /// The exponents of the shifted parameters in a power of `z`. `None` if
    /// there is no such monomial.
    fn digits(&self, power: usize) -> Option<Vec<u32>> {
        let mut rest = power as u64;
        let count = self.shift.len();
        let mut digits = Vec::with_capacity(count);
        for index in 0..count {
            // All of the rest belongs to the last one.
            let digit = if index + 1 == count {
                rest
            } else {
                rest % self.base
            };
            digits.push(u32::try_from(digit).ok()?);
            rest /= self.base;
        }
        Some(digits)
    }
}

impl Problem<'_> {
    fn attempts(
        &self,
        layout: &Layout,
        pace: &Pace<'_>,
    ) -> Result<Option<Vec<Sparse<Coefficient>>>, Stop> {
        // The numbers in the images are checked one by one.
        let mut primes = Primes::new(&[]);
        let degrees = self.generators.iter().flat_map(|f| &f.coefficients);
        let degrees = degrees.filter_map(Coefficient::total_degree).max();
        let mut base = 2 * degrees.unwrap_or(0) + 3;
        let mut attempt = 0;
        while attempt < ATTEMPTS as u64 {
            let curve = Curve::new(self.ring.parameters, attempt, base);
            let Some(prime) = primes.next(pace)? else {
                break;
            };
            let Some(first) = self.first(layout, prime, pace)? else {
                attempt += 1;
                continue;
            };
            let Some(fractions) = self.fractions(&first, &curve, prime, pace)? else {
                // Too many points, or a bad curve.
                attempt += 1;
                continue;
            };
            if !self.agrees(&first, &curve, &fractions, prime, pace)? {
                // With a larger `E` a second parameter would take too many
                // points.
                if self.ring.parameters < 2 || base > MOST_POINTS as u64 {
                    attempt += 1;
                } else {
                    base *= 2;
                }
                continue;
            }
            attempt += 1;
            let Some(candidate) =
                self.lifted_candidate(&first, &curve, &fractions, &mut primes, pace)?
            else {
                continue;
            };
            if certify::is_basis_of(self.ring, self.order, &self.generators, &candidate)? {
                let basis = certify::dehomogenized(self.ring, self.order, &candidate)?;
                return Ok(Some(basis));
            }
        }
        Ok(None)
    }

    /// The steps at a point that has nothing to do with the curve.
    fn first(
        &self,
        layout: &Layout,
        prime: Modulus,
        pace: &Pace<'_>,
    ) -> Result<Option<First>, Stop> {
        let point = self.point_outside(0, prime);
        let mut images = Vec::with_capacity(self.generators.len());
        for generator in &self.generators {
            let Some(coefficients) = self.values(generator, &point, prime, pace)? else {
                return Ok(None);
            };
            images.push(Sparse {
                width: generator.width,
                exponents: generator.exponents.clone(),
                coefficients,
            });
        }
        let learned = learn(HalfWord::new(prime), layout, &images, None, pace)?;
        Ok(learned.map(|(engine, steps)| First { engine, steps }))
    }

    /// Some numbers without any relation that one would expect.
    fn point_outside(&self, number: u64, prime: Modulus) -> Vec<u64> {
        (0..self.ring.parameters as u64)
            .map(|index| prime.power(3 + 2 * number, 1_000_003 + 7919 * index))
            .collect()
    }

    /// The coefficients of a generator at a point, `None` if one is 0.
    fn values(
        &self,
        generator: &Sparse<Coefficient>,
        point: &[u64],
        prime: Modulus,
        pace: &Pace<'_>,
    ) -> Result<Option<Vec<u32>>, Stop> {
        let mut values = Vec::with_capacity(generator.len());
        for coefficient in &generator.coefficients {
            let mut sum = 0;
            for (monomial, number) in coefficient.terms() {
                pace.charge(8 + work_of_residues(std::slice::from_ref(number)))?;
                let mut term = u64::from(residue(number, prime));
                for (&exponent, &base) in monomial.exponents().iter().zip(point) {
                    if exponent > 0 {
                        pace.charge(64)?;
                        term = prime.multiply(term, prime.power(base, u64::from(exponent)));
                    }
                }
                sum = prime.add(sum, term);
            }
            if sum == 0 {
                return Ok(None);
            }
            values.push(sum as u32);
        }
        Ok(Some(values))
    }

    /// The coefficients of the basis at several points, without the leading
    /// ones, one polynomial after the other. `None` if one of the points does
    /// not fit the first one.
    fn images(
        &self,
        first: &First,
        points: &[Vec<u64>; LANES],
        prime: Modulus,
        pace: &Pace<'_>,
    ) -> Result<Option<Vec<[u32; LANES]>>, Stop> {
        // The same field several times.
        let field = Lanes::new([prime; LANES]);
        let mut polynomials = Vec::with_capacity(self.generators.len());
        for &origin in &first.engine.origins {
            let generator = &self.generators[origin];
            let mut image = vec![[0; LANES]; generator.len()];
            for (lane, point) in points.iter().enumerate() {
                let Some(values) = self.values(generator, point, prime, pace)? else {
                    return Ok(None);
                };
                for (slot, value) in image.iter_mut().zip(values) {
                    slot[lane] = value;
                }
            }
            let Some(scale) = field.inverse(image[0]) else {
                return Ok(None);
            };
            polynomials.push(image.iter().map(|&c| field.multiply(c, scale)).collect());
        }
        if !replay(field, &first.steps, &mut polynomials, pace)? {
            return Ok(None);
        }
        let basis = &polynomials[first.engine.inputs..];
        let tails = basis.iter().flat_map(|polynomial| &polynomial[1..]);
        Ok(Some(tails.copied().collect()))
    }

    /// Append the values at the next points of the curve, `z = 1, 2, ...`, in
    /// batches, until there are `count`. Whether all of them fit.
    fn extend(
        &self,
        first: &First,
        curve: &Curve,
        prime: Modulus,
        batches: &mut Vec<Vec<[u32; LANES]>>,
        count: usize,
        pace: &Pace<'_>,
    ) -> Result<bool, Stop> {
        while batches.len() * LANES < count {
            pace.check()?;
            let start = (batches.len() * LANES) as u64;
            let points = std::array::from_fn(|lane| curve.point(start + lane as u64 + 1, prime));
            let Some(new) = self.images(first, &points, prime, pace)? else {
                return Ok(false);
            };
            batches.push(new);
        }
        Ok(true)
    }

    /// The coefficients as functions on the curve modulo a prime. `None` if a
    /// point does not fit, or if there would be too many.
    fn fractions(
        &self,
        first: &First,
        curve: &Curve,
        prime: Modulus,
        pace: &Pace<'_>,
    ) -> Result<Option<Vec<Fraction>>, Stop> {
        let basis = &first.engine.monomials[first.engine.inputs..];
        let size: usize = basis.iter().map(|monomials| monomials.len() - 1).sum();
        let mut batches = Vec::new();
        let mut found: Vec<Fraction> = Vec::with_capacity(size);
        let mut count = 2 * LANES;
        loop {
            if count > MOST_POINTS || count * size > MOST_VALUES {
                return Ok(None);
            }
            if !self.extend(first, curve, prime, &mut batches, count, pace)? {
                return Ok(None);
            }
            let interpolation = Interpolation::new(prime, count, pace)?;
            while found.len() < size {
                let Some(new) = interpolation.fraction(values(&batches, found.len()), pace)? else {
                    break;
                };
                found.push(new);
            }
            if found.len() == size {
                return Ok(Some(found));
            }
            count += (count / 2).next_multiple_of(LANES);
        }
    }

    /// Whether the functions, read as functions of all parameters, have the
    /// right values at some points that are not on the curve.
    fn agrees(
        &self,
        first: &First,
        curve: &Curve,
        fractions: &[Fraction],
        prime: Modulus,
        pace: &Pace<'_>,
    ) -> Result<bool, Stop> {
        let points: [Vec<u64>; LANES] =
            std::array::from_fn(|lane| self.point_outside(lane as u64 + 1, prime));
        let Some(images) = self.images(first, &points, prime, pace)? else {
            return Ok(false);
        };
        let value = |coefficients: &[u32], point: &[u64]| -> Option<u64> {
            let mut sum = 0;
            for (power, &coefficient) in coefficients.iter().enumerate() {
                if coefficient == 0 {
                    continue;
                }
                let mut term = u64::from(coefficient);
                let shifted = point.iter().zip(&curve.shift);
                for (digit, (&a, &shift)) in curve.digits(power)?.into_iter().zip(shifted) {
                    let base = prime.subtract(a, prime.reduce(u64::from(shift)));
                    term = prime.multiply(term, prime.power(base, u64::from(digit)));
                }
                sum = prime.add(sum, term);
            }
            Some(sum)
        };
        for (fraction, image) in fractions.iter().zip(&images) {
            let terms = fraction.numerator.len() + fraction.denominator.len();
            pace.charge((64 * LANES * terms) as u64)?;
            for (point, &expected) in points.iter().zip(image) {
                let above = value(&fraction.numerator, point);
                let below = value(&fraction.denominator, point);
                let (Some(above), Some(below)) = (above, below) else {
                    return Ok(false);
                };
                if below == 0 || above != prime.multiply(below, u64::from(expected)) {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// The functions with rational coefficients, as a basis without
    /// fractions.
    fn lifted_candidate(
        &self,
        first: &First,
        curve: &Curve,
        fractions: &[Fraction],
        primes: &mut Primes<'_>,
        pace: &Pace<'_>,
    ) -> Result<Option<Vec<Element<Coefficient>>>, Stop> {
        let supports: Vec<Support> = fractions.iter().map(Support::of).collect();
        let sizes: Vec<usize> = supports.iter().map(Support::len).collect();
        let needed = fractions
            .iter()
            .map(|f| f.numerator.len() + f.denominator.len() - 1 + SPARE_VALUES);
        let count = needed.max().unwrap_or(1).next_multiple_of(LANES);
        let further = || -> Result<Further, Stop> {
            let Some(prime) = primes.next(pace)? else {
                return Ok(Further::Exhausted);
            };
            let mut batches = Vec::new();
            if !self.extend(first, curve, prime, &mut batches, count, pace)? {
                return Ok(Further::Misfit);
            }
            let interpolation = Interpolation::new(prime, count, pace)?;
            let mut image = Vec::new();
            for (index, support) in supports.iter().enumerate() {
                let fraction = interpolation.fraction(values(&batches, index), pace)?;
                let fits = fraction.is_some_and(|fraction| support.read(&fraction, &mut image));
                if !fits {
                    return Ok(Further::Misfit);
                }
            }
            Ok(Further::Images(vec![(prime, image)]))
        };
        let Some((groups, _)) = lifted(&sizes, further, pace)? else {
            return Ok(None);
        };
        // The numbers over a common denominator, which is the constant of the
        // denominator.
        let mut functions = Vec::with_capacity(groups.len());
        for (support, group) in supports.iter().zip(&groups) {
            let Some((constant, rest)) = group.split_first() else {
                return Ok(None);
            };
            let (above, below) = rest.split_at(support.numerator.len());
            let numerator = support.numerator.iter().copied().zip(above);
            let denominator = support.denominator.iter().copied().zip(below);
            let denominator = std::iter::once((0, constant)).chain(denominator);
            let (Some(numerator), Some(denominator)) = (
                self.unshifted(curve, numerator, pace)?,
                self.unshifted(curve, denominator, pace)?,
            ) else {
                return Ok(None);
            };
            functions.push((numerator, denominator));
        }
        self.without_fractions(first, &functions, pace)
    }

    /// The polynomial in the parameters with these coefficients on the curve.
    fn unshifted<'v>(
        &self,
        curve: &Curve,
        terms: impl Iterator<Item = (usize, &'v Integer)>,
        pace: &Pace<'_>,
    ) -> Result<Option<Coefficient>, Stop> {
        let (run, count) = (pace.run(), self.ring.parameters);
        let mut shifted = Vec::new();
        for (power, number) in terms {
            let Some(digits) = curve.digits(power) else {
                return Ok(None);
            };
            shifted.push((Monomial::new(digits), number.clone()));
        }
        let mut polynomial = Coefficient::new(count, INNER, shifted)?;
        // One parameter after the other, by Horner's rule.
        for (index, &shift) in curve.shift.iter().enumerate() {
            let exponent = |term: &(Monomial, Integer)| term.0.exponents()[index];
            let top = polynomial.terms().iter().map(exponent).max().unwrap_or(0);
            let mut slices = vec![Vec::new(); top as usize + 1];
            for (monomial, number) in polynomial.terms() {
                let power = monomial.exponents()[index] as usize;
                slices[power].push((monomial.with_exponent(index, 0), number.clone()));
            }
            let parameter = Monomial::variable(count, index).expect("one of the parameters");
            let linear = Coefficient::new(
                count,
                INNER,
                vec![
                    (parameter, Integer::ONE),
                    (Monomial::one(count), Integer::from_i64(-i64::from(shift))),
                ],
            )?;
            let mut result = Coefficient::zero(count, INNER);
            for slice in slices.into_iter().rev() {
                pace.charge(16 * (1 + result.terms().len()) as u64)?;
                let slice = Coefficient::new(count, INNER, slice)?;
                result = result.multiply(&linear, run)?.add(&slice)?;
            }
            polynomial = result;
        }
        Ok(Some(polynomial))
    }

    /// The polynomials with the leading coefficient 1 and these others, times
    /// the least common denominator.
    fn without_fractions(
        &self,
        first: &First,
        functions: &[(Coefficient, Coefficient)],
        pace: &Pace<'_>,
    ) -> Result<Option<Vec<Element<Coefficient>>>, Stop> {
        let run = pace.run();
        let (engine, layout) = (&first.engine, &first.engine.layout);
        let mut candidate = Vec::new();
        let mut start = 0;
        for monomials in &engine.monomials[engine.inputs..] {
            let tail = &functions[start..][..monomials.len() - 1];
            start += tail.len();
            let mut common = self.ring.one();
            for (_, denominator) in tail {
                pace.check()?;
                let (_, _, rest) = common.gcd(denominator, run)?;
                common = common.multiply(&rest, run)?;
            }
            let mut polynomial = Sparse::with_capacity(layout.variables + 1, monomials.len());
            for (index, &monomial) in monomials.iter().enumerate() {
                let coefficient = match index.checked_sub(1) {
                    None => common.clone(),
                    Some(other) => {
                        let (numerator, denominator) = &tail[other];
                        let factor = self.ring.divide_exact(&common, denominator)?;
                        numerator.multiply(&factor, run)?
                    }
                };
                if coefficient.is_zero() {
                    return Ok(None);
                }
                let row = layout.unpack(engine.table.words(layout, monomial))?;
                polynomial.push(&row, coefficient);
            }
            remove_content(self.ring, &mut polynomial)?;
            candidate.push(plain(polynomial));
        }
        Ok(Some(candidate))
    }
}

/// The values of one coefficient at all points.
fn values(batches: &[Vec<[u32; LANES]>], index: usize) -> impl Iterator<Item = u32> + '_ {
    batches.iter().flat_map(move |batch| batch[index])
}
