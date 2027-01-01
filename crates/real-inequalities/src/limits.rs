//! Step limits. Every search counts its steps against a fixed number and
//! stops there, so the same question gives the same answer on any machine.

use std::cell::Cell;
use std::fmt;
use std::rc::Rc;

use verin_arithmetic::ArithmeticError;
use verin_execution::{Interrupt, Run};
use verin_polynomials::PolynomialError;

/// What ran out before an answer was reached.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Limit {
    /// Pivots of the simplex method.
    SimplexPivots,
    /// Inequalities kept while variables are projected out.
    ProjectionRows,
    /// Atoms of the formulas built by virtual substitution.
    SubstitutionAtoms,
    /// Polynomials in the projection sets of a cylindrical decomposition.
    ProjectionPolynomials,
    /// Cells visited by a cylindrical decomposition.
    Cells,
    /// Intervals built by the covering method.
    CoveringIntervals,
    /// Exact division steps at points with algebraic coordinates.
    AlgebraicReductions,
    /// A polynomial operation could not separate its roots or certify a
    /// factorization within its own bounds.
    PolynomialSearch,
    /// Work on polynomials: products, remainders, resultants, factors, and
    /// roots, by the size of what goes in and what may come out.
    PolynomialWork,
    /// The certificate found did not pass its check. The answer is withheld.
    CertificateRejected,
    /// The projection meets a polynomial that vanishes on a whole line, which
    /// the covering method doesn't treat; or, in quantifier elimination, the
    /// signs don't tell the cells of such a line apart.
    VanishingPolynomial,
}

impl fmt::Display for Limit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let text = match self {
            Limit::SimplexPivots => "the limit on simplex pivots was reached",
            Limit::ProjectionRows => "the limit on projected linear inequalities was reached",
            Limit::SubstitutionAtoms => {
                "the limit on formula size in virtual substitution was reached"
            }
            Limit::ProjectionPolynomials => "the limit on projection polynomials was reached",
            Limit::Cells => "the limit on cells was reached",
            Limit::CoveringIntervals => "the limit on covering intervals was reached",
            Limit::AlgebraicReductions => {
                "the limit on exact steps with algebraic coordinates was reached"
            }
            Limit::PolynomialSearch => "a polynomial operation stayed undecided within its bounds",
            Limit::PolynomialWork => "the limit on work with polynomials was reached",
            Limit::CertificateRejected => "the certificate found did not pass its check",
            Limit::VanishingPolynomial => {
                "a polynomial vanishes on a whole line over the sample point"
            }
        };
        f.write_str(text)
    }
}

/// How many steps each method may take.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Limits {
    pub simplex_pivots: u64,
    pub projection_rows: u64,
    pub substitution_atoms: u64,
    pub projection_polynomials: u64,
    pub cells: u64,
    pub covering_intervals: u64,
    pub algebraic_reductions: u64,
    /// Products, remainders, resultants, factors, and roots, each counted
    /// before it begins by what it may take, in units of about a nanosecond.
    /// Every term kept in memory was counted with 64 of them or more, so this
    /// bounds memory as well.
    pub polynomial_work: u64,
}

impl Default for Limits {
    fn default() -> Limits {
        Limits {
            simplex_pivots: 20_000,
            projection_rows: 2_000,
            substitution_atoms: 20_000,
            projection_polynomials: 400,
            cells: 20_000,
            covering_intervals: 5_000,
            algebraic_reductions: 50_000,
            polynomial_work: 1_000_000_000,
        }
    }
}

/// Why a computation stopped without a result.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Stop {
    Limit(Limit),
    Error(PolynomialError),
}

impl From<PolynomialError> for Stop {
    fn from(error: PolynomialError) -> Stop {
        match error {
            PolynomialError::Undecided => Stop::Limit(Limit::PolynomialSearch),
            other => Stop::Error(other),
        }
    }
}

impl From<Interrupt> for Stop {
    fn from(interrupt: Interrupt) -> Stop {
        Stop::Error(PolynomialError::Interrupted(interrupt))
    }
}

impl From<ArithmeticError> for Stop {
    fn from(error: ArithmeticError) -> Stop {
        Stop::Error(PolynomialError::from(error))
    }
}

/// The run together with the steps left.
pub(crate) struct Work<'a> {
    run: &'a Run,
    limits: Limits,
    simplex_pivots: Cell<u64>,
    substitution_atoms: Cell<u64>,
    cells: Cell<u64>,
    covering_intervals: Cell<u64>,
    algebraic_reductions: Cell<u64>,
    polynomial_work: Cell<u64>,
    /// Polynomial work of all methods that were tried for one question.
    total: Rc<Cell<u64>>,
}

/// A question is given up after this many times the polynomial work that one
/// method may take.
const METHODS: u64 = 4;

impl<'a> Work<'a> {
    pub(crate) fn new(run: &'a Run, limits: &Limits) -> Work<'a> {
        Work {
            run,
            limits: limits.clone(),
            simplex_pivots: Cell::new(0),
            substitution_atoms: Cell::new(0),
            cells: Cell::new(0),
            covering_intervals: Cell::new(0),
            algebraic_reductions: Cell::new(0),
            polynomial_work: Cell::new(0),
            total: Rc::new(Cell::new(0)),
        }
    }

    /// The same question with all steps of one method left, so that one method
    /// doesn't starve the next. Only the total of polynomial work goes on.
    pub(crate) fn fresh(&self) -> Work<'a> {
        Work {
            total: Rc::clone(&self.total),
            ..Work::new(self.run, &self.limits)
        }
    }

    pub(crate) fn run(&self) -> &'a Run {
        self.run
    }

    pub(crate) fn limits(&self) -> &Limits {
        &self.limits
    }

    fn spend(
        &self,
        counter: &Cell<u64>,
        amount: u64,
        allowed: u64,
        limit: Limit,
    ) -> Result<(), Stop> {
        self.run.check()?;
        let used = counter.get().saturating_add(amount);
        if used > allowed {
            return Err(Stop::Limit(limit));
        }
        counter.set(used);
        Ok(())
    }

    pub(crate) fn pivot(&self) -> Result<(), Stop> {
        self.spend(
            &self.simplex_pivots,
            1,
            self.limits.simplex_pivots,
            Limit::SimplexPivots,
        )
    }

    pub(crate) fn substituted_atoms(&self, count: u64) -> Result<(), Stop> {
        self.spend(
            &self.substitution_atoms,
            count,
            self.limits.substitution_atoms,
            Limit::SubstitutionAtoms,
        )
    }

    pub(crate) fn cell(&self) -> Result<(), Stop> {
        self.spend(&self.cells, 1, self.limits.cells, Limit::Cells)
    }

    pub(crate) fn covering_interval(&self) -> Result<(), Stop> {
        self.spend(
            &self.covering_intervals,
            1,
            self.limits.covering_intervals,
            Limit::CoveringIntervals,
        )
    }

    pub(crate) fn reduction(&self) -> Result<(), Stop> {
        self.spend(
            &self.algebraic_reductions,
            1,
            self.limits.algebraic_reductions,
            Limit::AlgebraicReductions,
        )
    }

    pub(crate) fn polynomials(&self, amount: u64) -> Result<(), Stop> {
        self.spend(
            &self.total,
            amount,
            self.limits.polynomial_work.saturating_mul(METHODS),
            Limit::PolynomialWork,
        )?;
        self.spend(
            &self.polynomial_work,
            amount,
            self.limits.polynomial_work,
            Limit::PolynomialWork,
        )
    }
}
