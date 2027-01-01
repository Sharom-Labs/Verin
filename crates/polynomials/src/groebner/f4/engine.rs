//! The steps of the algorithm: selection, symbolic preprocessing, reduction,
//! and the reduced basis at the end.

use std::collections::HashSet;

use crate::PolynomialError;

use super::super::sparse::Sparse;
use super::field::Field;
use super::hilbert::Hilbert;
use super::matrix::{Found, Matrix, Reduced};
use super::monomials::{Layout, Table};
use super::pace::{Pace, Stop};
use super::pairs::{Lead, Pairs, compare_turn};

/// The work to put a term into the table of a matrix, on average.
const WORK_PER_INSERTION: u64 = 8;

/// The matrix of a step, for its repetition over another field.
pub(super) struct Step {
    pub(super) matrix: Matrix,
    /// The rows that gave the new polynomials.
    pub(super) useful: Vec<u32>,
    pub(super) degree: u64,
    /// The first new polynomial.
    pub(super) first: usize,
    /// The columns of the new polynomials.
    pub(super) columns: Vec<Vec<u32>>,
}

pub(super) struct Engine<F: Field> {
    field: F,
    pub(super) layout: Layout,
    /// The monomials of the polynomials.
    pub(super) table: Table,
    /// The generators and then the polynomials of the basis: their monomials
    /// in decreasing order and their coefficients, the first one 1.
    pub(super) monomials: Vec<Vec<u32>>,
    pub(super) coefficients: Vec<Vec<F::Coefficient>>,
    pub(super) leads: Vec<Lead>,
    /// The number of generators, and which of the given ones they are.
    pub(super) inputs: usize,
    pub(super) origins: Vec<usize>,
    /// The polynomials whose leading monomial no later one divides, the
    /// shortest first, and their packed leading monomials.
    active: Vec<u32>,
    active_words: Vec<u64>,
    pairs: Pairs,
    steps: Option<Vec<Step>>,
    /// That of the ideal, if it is known and homogeneous.
    hilbert: Option<Hilbert>,
}

/// A generator as the engine has it.
struct Input<C> {
    origin: usize,
    lead: Lead,
    monomials: Vec<u32>,
    coefficients: Vec<C>,
}

/// The reduced basis by decreasing leading monomial, for inputs whose terms
/// decrease in the layout's order.
pub(super) fn basis<F: Field>(
    field: F,
    layout: &Layout,
    inputs: &[Sparse<F::Coefficient>],
    pace: &Pace<'_>,
) -> Result<Vec<Sparse<F::Coefficient>>, Stop> {
    let mut engine = Engine::new(field, layout, inputs)?;
    if engine.complete(pace)? {
        let mut one = Sparse::zero(layout.variables + 1);
        one.push(&vec![0; layout.variables + 1], field.element(1));
        return Ok(vec![one]);
    }
    engine.reduced(pace)
}

/// A basis and the steps that led to it.
type Learned<F> = (Engine<F>, Vec<Step>);

/// The basis of homogeneous polynomials with the steps that led to it. Each
/// polynomial found is one of the reduced basis: only those of a lower
/// degree and those found with it could reduce it. `None` if a constant
/// turned up, which ends the computation before all pairs had their turn.
///
/// With the Hilbert function of the ideal, pairs are left out once their
/// degree has all of its leading monomials (Traverso, "Hilbert functions and
/// the Buchberger algorithm", J. Symbolic Computation 22, 1996). `None` also
/// if the ideal has another one.
pub(super) fn learn<F: Field>(
    field: F,
    layout: &Layout,
    inputs: &[Sparse<F::Coefficient>],
    hilbert: Option<&Hilbert>,
    pace: &Pace<'_>,
) -> Result<Option<Learned<F>>, Stop> {
    let mut engine = Engine::new(field, layout, inputs)?;
    engine.steps = Some(Vec::new());
    engine.hilbert = hilbert.cloned();
    if engine.complete(pace)? {
        return Ok(None);
    }
    let steps = engine.steps.take();
    Ok(steps.map(|steps| (engine, steps)))
}

impl<F: Field> Engine<F> {
    fn new(
        field: F,
        layout: &Layout,
        polynomials: &[Sparse<F::Coefficient>],
    ) -> Result<Engine<F>, Stop> {
        let mut table = Table::new();
        let mut inputs = Vec::new();
        for (origin, polynomial) in polynomials.iter().enumerate() {
            if !polynomial.is_zero() {
                inputs.push(input(field, layout, &mut table, origin, polynomial)?);
            }
        }
        inputs.sort_by(|a, b| compare_turn(layout, a.lead.view(), b.lead.view()));
        let mut engine = Engine {
            field,
            layout: layout.clone(),
            table,
            monomials: Vec::new(),
            coefficients: Vec::new(),
            leads: Vec::new(),
            inputs: inputs.len(),
            origins: Vec::new(),
            active: Vec::new(),
            active_words: Vec::new(),
            pairs: Pairs::new(),
            steps: None,
            hilbert: None,
        };
        for input in inputs {
            engine.origins.push(input.origin);
            engine.leads.push(input.lead);
            engine.monomials.push(input.monomials);
            engine.coefficients.push(input.coefficients);
        }
        Ok(engine)
    }

    /// Extend the generators to a Gröbner basis. Whether that ended early: the
    /// ideal is the whole ring, or does not have the Hilbert function.
    fn complete(&mut self, pace: &Pace<'_>) -> Result<bool, Stop> {
        let one = vec![0; self.layout.words];
        // The next generator.
        let mut next = 0;
        let mut matrix = Matrix::new();
        loop {
            pace.check()?;
            pace.charge(2 * self.pairs.len() as u64)?;
            // A generator counts as a pair whose least common multiple is
            // its leading monomial.
            let mut turn = self.pairs.next(&self.layout);
            if next < self.inputs {
                let lead = &self.leads[next];
                if turn
                    .as_ref()
                    .is_none_or(|turn| compare_turn(&self.layout, lead.view(), turn.view()).is_lt())
                {
                    turn = Some(lead.clone());
                }
            }
            let Some(turn) = turn else {
                return Ok(false);
            };
            let missing = self.missing(turn.degree, pace)?;
            if missing == Some(0) {
                self.pairs.take(&self.layout, &turn);
                while next < self.inputs && self.leads[next].degree == turn.degree {
                    next += 1;
                }
                continue;
            }
            matrix.clear();
            self.add_pairs(&mut matrix, &turn, pace)?;
            while next < self.inputs
                && compare_turn(&self.layout, self.leads[next].view(), turn.view()).is_eq()
            {
                self.add_row(&mut matrix, next as u32, &one, false, pace)?;
                next += 1;
            }
            self.preprocess(&mut matrix, |_| false, pace)?;
            sort(&mut matrix, &self.layout, pace)?;
            let enough = match missing {
                None => usize::MAX,
                Some(missing) => match usize::try_from(missing) {
                    Ok(missing) => missing,
                    Err(_) => return Ok(true),
                },
            };
            let (found, useful) =
                matrix.echelon(self.field, &self.coefficients, matrix.lower(), enough, pace)?;
            if missing.is_some() && found.len() != enough {
                return Ok(true);
            }
            let first = self.monomials.len();
            let columns = found.iter().map(|row| row.columns.clone()).collect();
            for row in found {
                if self.insert(&matrix, row, pace)? {
                    return Ok(true);
                }
            }
            if let Some(steps) = &mut self.steps {
                steps.push(Step {
                    matrix: std::mem::replace(&mut matrix, Matrix::new()),
                    useful,
                    degree: turn.degree,
                    first,
                    columns,
                });
            }
        }
    }

    /// How many leading monomials of a degree are still to be found, if the
    /// Hilbert function tells it.
    fn missing(&self, degree: u64, pace: &Pace<'_>) -> Result<Option<i128>, Stop> {
        let Some(hilbert) = &self.hilbert else {
            return Ok(None);
        };
        let leads = self.basis_leads()?;
        hilbert.missing(leads, self.layout.variables, degree, pace)
    }

    /// The exponents of the leading monomials of the basis, without the total
    /// degree.
    pub(super) fn basis_leads(&self) -> Result<Vec<Vec<u32>>, Stop> {
        let exponents = |lead: &Lead| -> Result<Vec<u32>, Stop> {
            Ok(self.layout.unpack(&lead.words)?[1..].to_vec())
        };
        self.leads[self.inputs..].iter().map(exponents).collect()
    }

    fn add_row(
        &self,
        matrix: &mut Matrix,
        polynomial: u32,
        factor: &[u64],
        reduces: bool,
        pace: &Pace<'_>,
    ) -> Result<(), Stop> {
        let monomials = &self.monomials[polynomial as usize];
        pace.charge(WORK_PER_INSERTION * (1 + monomials.len() as u64))?;
        matrix.add(
            &self.layout,
            &self.table,
            monomials,
            polynomial,
            factor,
            reduces,
        )?;
        Ok(())
    }

    /// The rows of the pairs whose turn it is. For each least common
    /// multiple the multiples of the polynomials with a pair, one of them as
    /// the reducer of the others.
    fn add_pairs(&mut self, matrix: &mut Matrix, turn: &Lead, pace: &Pace<'_>) -> Result<(), Stop> {
        let pairs = self.pairs.take(&self.layout, turn);
        for group in pairs.chunk_by(|a, b| a.multiple == b.multiple) {
            let mut members: Vec<u32> = group.iter().flat_map(|p| [p.first, p.second]).collect();
            members.sort_unstable();
            members.dedup();
            members.sort_by_key(|&number| self.monomials[number as usize].len());
            let multiple = self.pairs.multiples.words(&self.layout, group[0].multiple);
            for number in members {
                let factor: Vec<u64> = multiple
                    .iter()
                    .zip(&self.leads[number as usize].words)
                    .map(|(a, b)| a - b)
                    .collect();
                self.add_row(matrix, number, &factor, true, pace)?;
            }
        }
        Ok(())
    }

    /// Add a reducer for each monomial of the matrix that a leading monomial
    /// of the basis divides, except where `skip`.
    fn preprocess(
        &self,
        matrix: &mut Matrix,
        skip: impl Fn(&[u64]) -> bool,
        pace: &Pace<'_>,
    ) -> Result<(), Stop> {
        let size = self.layout.words;
        let mut factor = vec![0; size];
        let mut next = 0;
        while (next as usize) < matrix.table.len() {
            let monomial = next;
            next += 1;
            if matrix.has_reducer(monomial) {
                continue;
            }
            let words = matrix.table.words(&self.layout, monomial);
            let divisor = self
                .active_words
                .chunks_exact(size)
                .position(|lead| self.layout.divides(lead, words));
            pace.charge(1 + divisor.unwrap_or(self.active.len()) as u64)?;
            let Some(divisor) = divisor else {
                continue;
            };
            if skip(words) {
                continue;
            }
            let lead = &self.active_words[divisor * size..][..size];
            for (slot, (a, b)) in factor.iter_mut().zip(words.iter().zip(lead)) {
                *slot = a - b;
            }
            self.add_row(matrix, self.active[divisor], &factor, true, pace)?;
        }
        Ok(())
    }

    /// Add a row of the echelon form to the basis. Whether it is a constant.
    fn insert(
        &mut self,
        matrix: &Matrix,
        row: Reduced<F::Coefficient>,
        pace: &Pace<'_>,
    ) -> Result<bool, Stop> {
        pace.charge(
            WORK_PER_INSERTION
                * (row.columns.len() + 4 * self.active.len() + self.pairs.len()) as u64,
        )?;
        let mut monomials = Vec::with_capacity(row.columns.len());
        for &column in &row.columns {
            let words = matrix.monomial(&self.layout, column);
            monomials.push(self.table.insert(&self.layout, words));
        }
        let lead = Lead {
            words: self.table.words(&self.layout, monomials[0]).to_vec(),
            degree: self.table.degree(monomials[0]),
        };
        if lead.degree == 0 {
            return Ok(true);
        }
        let new = self.monomials.len() as u32;
        self.monomials.push(monomials);
        self.coefficients.push(row.coefficients);
        self.leads.push(lead);
        self.pairs
            .update(&self.layout, &self.leads, &self.active, new);
        let (layout, leads, monomials) = (&self.layout, &self.leads, &self.monomials);
        let lead = &leads[new as usize].words;
        self.active
            .retain(|&number| !layout.divides(lead, &leads[number as usize].words));
        // The first divisor found is the shortest one.
        let length = |number: u32| monomials[number as usize].len();
        let at = self
            .active
            .partition_point(|&number| length(number) <= length(new));
        self.active.insert(at, new);
        self.active_words.clear();
        for &number in &self.active {
            self.active_words
                .extend_from_slice(&leads[number as usize].words);
        }
        Ok(false)
    }

    /// The step from a basis to the reduced one: the polynomials with
    /// minimal leading monomials, by increasing leading monomial, their
    /// tails reduced.
    pub(super) fn last_step(&self, pace: &Pace<'_>) -> Result<(Step, Found<F::Coefficient>), Stop> {
        let (layout, leads) = (&self.layout, &self.leads);
        // By increasing leading monomial, a divisor comes before its
        // multiples.
        let mut order = self.active.clone();
        order.sort_by(|&a, &b| layout.compare(leads[a as usize].view(), leads[b as usize].view()));
        let mut minimal: Vec<u32> = Vec::new();
        for number in order {
            let words = &leads[number as usize].words;
            pace.charge(minimal.len() as u64)?;
            if !minimal
                .iter()
                .any(|&other| layout.divides(&leads[other as usize].words, words))
            {
                minimal.push(number);
            }
        }
        let mut matrix = Matrix::new();
        let one = vec![0; layout.words];
        for &number in &minimal {
            self.add_row(&mut matrix, number, &one, false, pace)?;
        }
        let known: HashSet<&[u64]> = minimal
            .iter()
            .map(|&number| &leads[number as usize].words[..])
            .collect();
        self.preprocess(&mut matrix, |words| known.contains(words), pace)?;
        sort(&mut matrix, layout, pace)?;
        let (found, useful) = matrix.echelon(
            self.field,
            &self.coefficients,
            matrix.lower(),
            usize::MAX,
            pace,
        )?;
        let step = Step {
            matrix,
            useful,
            degree: 0,
            first: self.monomials.len(),
            columns: found.iter().map(|row| row.columns.clone()).collect(),
        };
        Ok((step, found))
    }

    /// The polynomials of a homogeneous basis without the last variable.
    pub(super) fn dehomogenize(&self, layout: &Layout) -> Result<Engine<F>, Stop> {
        let mut table = Table::new();
        let mut words = Vec::new();
        let mut numbers = Vec::with_capacity(self.table.len());
        for number in 0..self.table.len() as u32 {
            let mut row = self.layout.unpack(self.table.words(&self.layout, number))?;
            let last = row.pop().unwrap_or(0);
            row[0] -= last;
            words.clear();
            layout.pack(&row, &mut words)?;
            numbers.push(table.insert(layout, &words));
        }
        let monomials: Vec<Vec<u32>> = self
            .monomials
            .iter()
            .map(|own| own.iter().map(|&m| numbers[m as usize]).collect())
            .collect();
        let leads: Vec<Lead> = monomials
            .iter()
            .map(|own| Lead {
                words: table.words(layout, own[0]).to_vec(),
                degree: table.degree(own[0]),
            })
            .collect();
        let mut active: Vec<u32> = (self.inputs as u32..monomials.len() as u32).collect();
        active.sort_by_key(|&number| monomials[number as usize].len());
        let active_words = active
            .iter()
            .flat_map(|&number| leads[number as usize].words.iter().copied())
            .collect();
        Ok(Engine {
            field: self.field,
            layout: layout.clone(),
            table,
            monomials,
            coefficients: self.coefficients.clone(),
            leads,
            inputs: self.inputs,
            origins: Vec::new(),
            active,
            active_words,
            pairs: Pairs::new(),
            steps: None,
            hilbert: None,
        })
    }
}

impl<F: Field> Engine<F> {
    fn reduced(&self, pace: &Pace<'_>) -> Result<Vec<Sparse<F::Coefficient>>, Stop> {
        let (step, found) = self.last_step(pace)?;
        let mut basis = Vec::with_capacity(found.len());
        for row in found.iter().rev() {
            let mut polynomial =
                Sparse::with_capacity(self.layout.variables + 1, row.columns.len());
            for (&column, &coefficient) in row.columns.iter().zip(&row.coefficients) {
                let words = step.matrix.monomial(&self.layout, column);
                polynomial.push(&self.layout.unpack(words)?, coefficient);
            }
            basis.push(polynomial);
        }
        Ok(basis)
    }
}

fn input<F: Field>(
    field: F,
    layout: &Layout,
    table: &mut Table,
    origin: usize,
    polynomial: &Sparse<F::Coefficient>,
) -> Result<Input<F::Coefficient>, Stop> {
    let mut monomials = Vec::with_capacity(polynomial.len());
    let mut words = Vec::new();
    for index in 0..polynomial.len() {
        words.clear();
        layout.pack(polynomial.row(index), &mut words)?;
        monomials.push(table.insert(layout, &words));
    }
    debug_assert!(
        monomials
            .windows(2)
            .all(|pair| table.compare(layout, pair[0], pair[1]).is_gt())
    );
    let scale = field
        .inverse(polynomial.coefficients[0])
        .ok_or(PolynomialError::NotInvertible)?;
    Ok(Input {
        origin,
        lead: Lead {
            words: table.words(layout, monomials[0]).to_vec(),
            degree: table.degree(monomials[0]),
        },
        monomials,
        coefficients: polynomial
            .coefficients
            .iter()
            .map(|&c| field.multiply(c, scale))
            .collect(),
    })
}

fn sort(matrix: &mut Matrix, layout: &Layout, pace: &Pace<'_>) -> Result<(), Stop> {
    let (entries, columns) = matrix.size();
    let depth = u64::from(columns.max(1).ilog2());
    pace.charge(entries as u64 + 4 * columns as u64 * depth)?;
    matrix.sort(layout);
    Ok(())
}
