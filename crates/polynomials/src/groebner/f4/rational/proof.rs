//! The proof that a candidate is the reduced basis over the rationals.
//!
//! **What is proved.** Let `F` be the generators, made homogeneous with a
//! new variable `t` that is last in the order, and `H` the lifted
//! polynomials of the homogeneous basis. If [`prove`] says `Proved`, then
//! `H` is a Gröbner basis of the ideal `(F)` over the rationals, and the
//! polynomials that [`Trace::result`] names are the reduced basis of the
//! ideal of the given, inhomogeneous generators, up to constant factors.
//! Nothing of this relies on the primes being lucky, on the lifted
//! coefficients being right, or on a probability. It relies on the code of
//! this module, on the pairs of [`pairs`](super::super::pairs), and on the
//! primes being distinct primes.
//!
//! **The equations.** The computation modulo the first prime `q` left a
//! matrix for each degree. Its lower rows are the generators of this degree
//! and multiples of elements of `H` of lower degree. For each such row `r`
//! there is to be an equation
//!
//! `D r = Σ x_k u_k + Σ y_j h_j`, with an integer `D ≠ 0`,
//!
//! where the `u_k` are the reducers, multiples of elements of lower degree
//! with distinct leading monomials, and the `h_j` are the elements of this
//! degree.
//!
//! **Why an equation holds.** All of it is scaled to integers. The factors
//! are known modulo each prime of a set with the product `M`; `x_k` and
//! `y_j` are taken of least absolute value modulo `M`. So the two sides are
//! equal modulo `M`, coefficient by coefficient. The bits of the factors and
//! of the largest coefficients bound the sum of the absolute values of all
//! terms, of both sides, by less than `M`. A multiple of `M` that is less
//! than `M` is 0. This needs distinct primes, or `M` would be less than
//! their product.
//!
//! **`H` lies in `(F)`.** By induction on the degree. Take the rows that
//! gave the `h_j`, as many as there are. Their left sides and the `u_k` lie
//! in `(F)`, so `Σ y_j h_j` does for each of these rows. The square matrix
//! of the integers `y_j` is invertible modulo a prime, hence over the
//! rationals, and each `h_j` is a combination of these sums. These are the
//! `y_j` with the denominator `D` of their row: without it their residues
//! would show nothing for a prime that divides `D`.
//!
//! **`F` lies in `(H)`**, by the equations of the generators themselves.
//! Each has to have a row, which is checked.
//!
//! **`H` is a Gröbner basis.** The two multiples of a pair, with the least
//! common multiple as their leading monomial, are rows of the matrix of its
//! degree, or a chain of such rows leads from one to the other. The equation
//! of a row has exactly one `u_k` with the row's leading monomial, so it
//! writes the S-polynomial as a sum with smaller leading monomials: a
//! standard representation. The pairs without rows are those that the
//! criteria of Gebauer and Möller omit. These look at leading monomials
//! only, and those of `H` are the ones modulo `q`: the lifted leading
//! coefficients are not 0.
//!
//! **The rows that gave nothing** often need no equation. Let `n` be the
//! number of variables with `t`, and `P` the polynomials. In degree `d`
//!
//! - `dim (P/(F))_d` over the rationals is at least the coefficient of `t^d`
//!   in `Π (1 - t^{d_i}) / (1 - t)^n`, if there are at most `n` generators,
//!   of degrees `d_i`: generic forms are a regular sequence, which has this
//!   dimension, and no forms of these degrees have a smaller one (Fröberg,
//!   "An inequality for Hilbert series of graded algebras", Math. Scand. 56,
//!   1985);
//! - the multiples of `H` of degree `d` lie in `(F)`, as above, and their
//!   leading monomials are known, so the dimension is at most the number of
//!   the other monomials.
//!
//! Where the two agree ([`hilbert`](super::super::hilbert)) these multiples
//! span `(F)_d`. So the generators of degree `d` and the S-polynomials of
//! this degree, which all lie in `(F)_d`, have standard representations
//! without more work.
//!
//! **With a known Hilbert function** of `(F)`, from a proved basis for another
//! order, no row that gave nothing needs an equation, in any degree. `H` lies
//! in `(F)`, so its leading monomials are among those of `(F)`, and if they
//! give the same Hilbert function they give all of them. Then `H` is a Gröbner
//! basis of `(F)` by definition, and no generator and no pair has to be looked
//! at (Traverso, "Hilbert functions and the Buchberger algorithm", J. Symbolic
//! Computation 22, 1996).
//!
//! **Without `t`.** For `t = 1` the elements of `H` are a Gröbner basis of
//! the given ideal: `t` is last, so the leading monomials only lose their
//! power of `t` (the layout has the order for it, also for the lexicographic
//! one). Those with minimal leading monomials remain, and a last step, with
//! equations of the same kind, reduces their tails. Its matrix of the `y_j`
//! is invertible too, so its results lie in the ideal; they have the leading
//! monomials of the minimal elements, and no term that another one divides.
//!
//! **Example.** `x^2 - y` and `x + p y` have the basis `x, y` modulo `p`,
//! but `x + p y, y^2 - y/p^2` over the rationals. With `x, y` as the
//! candidate no equation shows that `y` lies in the ideal: modulo another
//! prime the generators do not give it.

use verin_arithmetic::Integer;
use verin_number_theory::Modulus;

use super::super::engine::Step;
use super::super::field::{Field, HalfWord, Lanes};
use super::super::hilbert::{self, Hilbert};
use super::super::pace::{Pace, Stop};
use super::lift::{Candidate, SPARE_BITS};
use super::more;
use super::primes::{LANES, Primes, residue, work_of_residues};
use super::remainders::Remainders;
use super::trace::{Trace, monic};

/// `H` modulo a batch of primes.
struct Batch {
    primes: [Modulus; LANES],
    /// Monic.
    polynomials: Vec<Vec<[u32; LANES]>>,
    /// The leading coefficients of the integer polynomials, and their
    /// inverses.
    leading: Vec<([u32; LANES], [u32; LANES])>,
}

impl Batch {
    /// `None` if one of the primes divides a leading coefficient.
    fn new(
        polynomials: &[Vec<Integer>],
        primes: [Modulus; LANES],
        pace: &Pace<'_>,
    ) -> Result<Option<Batch>, Stop> {
        let field = Lanes::new(primes);
        let mut batch = Batch {
            primes,
            polynomials: Vec::with_capacity(polynomials.len()),
            leading: Vec::with_capacity(polynomials.len()),
        };
        for polynomial in polynomials {
            pace.charge(LANES as u64 * work_of_residues(polynomial))?;
            let Some((lead, monic)) = monic(field, polynomial, primes) else {
                return Ok(None);
            };
            let Some(inverse) = field.inverse(lead) else {
                return Ok(None);
            };
            batch.leading.push((lead, inverse));
            batch.polynomials.push(monic);
        }
        Ok(Some(batch))
    }
}

/// The most coefficients to keep of the candidate modulo the primes of a
/// proof, 1 GiB.
const LARGEST_IMAGE: usize = 1 << 28;

/// How often a denominator may be improved for one row and one set of
/// primes.
const DENOMINATORS: usize = 16;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Verdict {
    Proved,
    /// Something does not fit: the first prime, or a coefficient.
    Rejected,
    /// The proof would take too much memory or too many primes.
    TooLarge,
}

/// The factors `x_k` and then `y_j` of a row, for each batch of primes.
type Factors = Vec<Vec<[u32; LANES]>>;

struct Prover {
    /// The number of bits of the largest coefficient of each polynomial.
    sizes: Vec<u64>,
    batches: Vec<Batch>,
    /// For the primes of the first batch, the first two batches, ...: only
    /// those that were needed, since all of them take the cube of the number
    /// of primes in time and memory.
    remainders: Vec<Option<Remainders>>,
    /// The precision that comparing sizes needs.
    words: usize,
}

/// Whether the candidate is right. `known` is the Hilbert function of the
/// homogeneous ideal, proved.
pub(super) fn prove(
    trace: &Trace,
    candidate: &Candidate,
    known: Option<&Hilbert>,
    primes: &mut Primes<'_>,
    pace: &Pace<'_>,
) -> Result<Verdict, Stop> {
    let sizes: Vec<u64> = candidate
        .polynomials
        .iter()
        .map(|polynomial| {
            let bits = polynomial.iter().map(Integer::bit_length);
            bits.max().unwrap_or(0)
        })
        .collect();
    let largest = sizes.iter().copied().max().unwrap_or(0);
    let mut prover = Prover {
        sizes,
        batches: Vec::new(),
        remainders: Vec::new(),
        words: (largest / 64) as usize + 3,
    };
    let steps = &trace.steps[..trace.homogeneous];
    // Without a row for each generator there would be nothing to show that
    // it lies in the ideal.
    let mut covered = vec![false; trace.engine.inputs];
    for step in steps {
        for &row in step.matrix.lower() {
            if let Some(slot) = covered.get_mut(step.matrix.polynomial(row)) {
                *slot = true;
            }
        }
    }
    if let Some(known) = known {
        let own = Hilbert::of(&trace.engine.basis_leads()?, pace)?;
        if own.as_ref() != Some(known) {
            return Ok(Verdict::Rejected);
        }
    } else if covered.contains(&false) {
        return Ok(Verdict::Rejected);
    }
    let generic = generic_degrees(trace, pace)?;
    let size: usize = candidate.polynomials.iter().map(Vec::len).sum();
    let mut used = candidate.primes.as_chunks::<LANES>().0.iter();
    for (number, step) in trace.steps.iter().enumerate() {
        // The last step is none of the homogeneous ones.
        let skips = number < trace.homogeneous
            && (known.is_some() || generic.get(step.degree as usize).copied().unwrap_or(false));
        let rows = if skips {
            &step.useful[..]
        } else {
            step.matrix.lower()
        };
        if step.useful.len() != step.columns.len() {
            return Ok(Verdict::Rejected);
        }
        let mut denominator = Integer::ONE;
        // How many batches the row before needed, nearly.
        let mut enough = 1;
        let mut matrix: Vec<Vec<u32>> = Vec::with_capacity(step.useful.len());
        for &row in rows {
            let mut factors: Factors = Vec::new();
            let mut next = enough;
            loop {
                pace.check()?;
                let index = factors.len();
                if (index + 1) * LANES * size > LARGEST_IMAGE {
                    return Ok(Verdict::TooLarge);
                }
                while prover.batches.len() <= index {
                    let batch = match used.next() {
                        Some(batch) => *batch,
                        None => match primes.batch(pace)? {
                            Some(batch) => batch,
                            None => return Ok(Verdict::TooLarge),
                        },
                    };
                    prover.extend(&candidate.polynomials, batch, pace)?;
                }
                let Some(new) = prover.factors(step, row, index, pace)? else {
                    return Ok(Verdict::Rejected);
                };
                factors.push(new);
                if factors.len() < next {
                    continue;
                }
                next = more(LANES * factors.len()) / LANES;
                prover.prepare(factors.len(), pace)?;
                // The denominator of the row before often fits this one. If
                // it does not, it may be needlessly large.
                if prover.holds(step, row, &factors, &mut denominator, pace)? {
                    break;
                }
                let mut own = Integer::ONE;
                if prover.holds(step, row, &factors, &mut own, pace)? {
                    denominator = own;
                    break;
                }
            }
            enough = (factors.len() - 1).max(1);
            if step.useful.contains(&row) {
                let prime = prover.batches[0].primes[0];
                let (field, scale) = (HalfWord::new(prime), residue(&denominator, prime));
                let own = &factors[0][step.matrix.reducers()..];
                let integers = own.iter().map(|lanes| field.multiply(lanes[0], scale));
                matrix.push(integers.collect());
            }
        }
        if matrix.len() != step.columns.len() {
            return Ok(Verdict::Rejected);
        }
        if let Some(batch) = prover.batches.first()
            && !is_invertible(matrix, batch.primes[0], pace)?
        {
            return Ok(Verdict::Rejected);
        }
    }
    Ok(Verdict::Proved)
}

/// The degrees in which the rows that gave nothing need no equation.
fn generic_degrees(trace: &Trace, pace: &Pace<'_>) -> Result<Vec<bool>, Stop> {
    let engine = &trace.engine;
    let inputs = engine.leads[..engine.inputs].iter();
    let forms: Vec<u64> = inputs.map(|lead| lead.degree).collect();
    let steps = &trace.steps[..trace.homogeneous];
    let top = steps.last().map_or(0, |step| step.degree);
    hilbert::generic(engine.basis_leads()?, &forms, top, pace)
}

/// Whether a matrix is square and invertible modulo a prime.
fn is_invertible(mut rows: Vec<Vec<u32>>, prime: Modulus, pace: &Pace<'_>) -> Result<bool, Stop> {
    let size = rows.len();
    if rows.iter().any(|row| row.len() != size) {
        return Ok(false);
    }
    let field = HalfWord::new(prime);
    for column in 0..size {
        let Some(found) = (column..size).find(|&row| rows[row][column] != 0) else {
            return Ok(false);
        };
        rows.swap(found, column);
        let (above, below) = rows.split_at_mut(column + 1);
        let pivot = &above[column];
        let Some(scale) = field.inverse(pivot[column]) else {
            return Ok(false);
        };
        for row in below {
            pace.charge(1 + 4 * (size - column) as u64)?;
            let factor = field.multiply(row[column], scale);
            for (slot, &entry) in row[column..].iter_mut().zip(&pivot[column..]) {
                let difference = field.subtract_product(field.load(*slot), factor, entry);
                *slot = field.reduce(difference).unwrap_or(0);
            }
        }
    }
    Ok(true)
}

impl Prover {
    /// Use another batch of primes, unless one divides a leading
    /// coefficient.
    fn extend(
        &mut self,
        polynomials: &[Vec<Integer>],
        primes: [Modulus; LANES],
        pace: &Pace<'_>,
    ) -> Result<(), Stop> {
        if let Some(batch) = Batch::new(polynomials, primes, pace)? {
            self.batches.push(batch);
            self.remainders.push(None);
        }
        Ok(())
    }

    /// Make the remainders for the first `count` batches, before
    /// [`Prover::holds`] with so many.
    fn prepare(&mut self, count: usize, pace: &Pace<'_>) -> Result<(), Stop> {
        if self.remainders[count - 1].is_none() {
            let batches = self.batches[..count].iter();
            let all: Vec<Modulus> = batches.flat_map(|b| b.primes).collect();
            self.remainders[count - 1] = Some(Remainders::new(&all, self.words, pace)?);
        }
        Ok(())
    }

    /// The factors `x_k` and `y_j` of a row modulo the primes of a batch,
    /// with `D = 1`.
    fn factors(
        &self,
        step: &Step,
        row: u32,
        batch: usize,
        pace: &Pace<'_>,
    ) -> Result<Option<Vec<[u32; LANES]>>, Stop> {
        let Batch {
            primes,
            polynomials,
            leading,
        } = &self.batches[batch];
        let field = Lanes::new(*primes);
        let basis = &polynomials[step.first..][..step.columns.len()];
        let factors =
            step.matrix
                .combination(field, polynomials, row, &step.columns, basis, pace)?;
        let Some(mut factors) = factors else {
            return Ok(None);
        };
        // From monic polynomials to the integer ones.
        let own = leading[step.matrix.polynomial(row)].0;
        for (index, factor) in factors.iter_mut().enumerate() {
            if *factor != [0; LANES] {
                let inverse = leading[polynomial_of(step, index)].1;
                *factor = field.multiply(*factor, field.multiply(own, inverse));
            }
        }
        Ok(Some(factors))
    }

    /// Whether the primes suffice to prove the equation of a row. The
    /// denominator `D` is a guess to start with, and is improved.
    fn holds(
        &self,
        step: &Step,
        row: u32,
        factors: &[Vec<[u32; LANES]>],
        denominator: &mut Integer,
        pace: &Pace<'_>,
    ) -> Result<bool, Stop> {
        let remainders = self.remainders[factors.len() - 1]
            .as_ref()
            .expect("they were prepared");
        let mut used: Vec<usize> = Vec::with_capacity(factors[0].len());
        used.extend(
            (0..factors[0].len())
                .filter(|&index| factors.iter().any(|batch| batch[index] != [0; LANES])),
        );
        // So many terms at most, each with less than so many bits.
        let terms = u64::from((used.len() + 1).next_power_of_two().trailing_zeros());
        let Some(limit) = remainders.bits().checked_sub(1 + terms) else {
            return Ok(false);
        };
        let primes = self.batches[..factors.len()].iter().flat_map(|b| b.primes);
        let primes: Vec<Modulus> = primes.collect();
        for _ in 0..DENOMINATORS {
            if denominator.bit_length() + self.sizes[step.matrix.polynomial(row)] > limit {
                return Ok(false);
            }
            let work = work_of_residues(std::slice::from_ref(denominator));
            pace.charge(primes.len() as u64 * work)?;
            let scale: Vec<(HalfWord, u32)> = primes
                .iter()
                .map(|&prime| (HalfWord::new(prime), residue(denominator, prime)))
                .collect();
            // Of `D` times the factor.
            let residues = |index: usize| {
                let values = factors.iter().flat_map(move |batch| batch[index]);
                values
                    .zip(&scale)
                    .map(|(value, (field, scale))| field.multiply(value, *scale))
            };
            let mut large = None;
            for &index in &used {
                let bits = remainders.bound(residues(index), pace)?;
                if bits + self.sizes[polynomial_of(step, index)] > limit {
                    large = Some(index);
                    break;
                }
            }
            let Some(index) = large else {
                return Ok(true);
            };
            let value = remainders.combine(residues(index), pace)?;
            let Some(quotient) = remainders.fraction(&value, pace)? else {
                return Ok(false);
            };
            let (above, below) = (quotient.numerator(), quotient.denominator());
            if *below == Integer::ONE
                || above.bit_length() + below.bit_length() + SPARE_BITS > remainders.bits()
            {
                return Ok(false);
            }
            denominator.multiply_assign(below, pace.run())?;
        }
        Ok(false)
    }
}

/// The polynomial that a factor of a row belongs to.
fn polynomial_of(step: &Step, index: usize) -> usize {
    match index.checked_sub(step.matrix.reducers()) {
        Some(own) => step.first + own,
        None => step.matrix.reducer(index),
    }
}
