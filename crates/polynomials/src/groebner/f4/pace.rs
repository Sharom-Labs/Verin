//! Interruption, counted work, and turns with a rival algorithm.
//!
//! Everything in F4 that takes time charges its work to a [`Pace`]. That is
//! where the limits of the run take effect. It is also where Buchberger's
//! algorithm, if it takes part, gets its turn: now and then the rival goes on
//! for a share ([`share`]) of the work that F4 has done. So the first of the
//! two to finish has cost a small multiple of what it would cost alone,
//! whichever it is, and nobody has to predict which one is faster. The turns
//! depend on counted work only, never on time.

use std::cell::{Cell, RefCell};

use verin_arithmetic::ArithmeticError;
use verin_execution::{Interrupt, Run};

use super::super::buchberger::Computation;
use super::super::coefficients::Coefficients;
use super::super::reduction::Element;
use super::super::work::Meter;
use super::monomials::Overflow;
use crate::PolynomialError;

/// Work between two checks of the run.
const CHECK_INTERVAL: u64 = 1 << 16;

/// Work of F4 between two turns of the rival at least, and as a share of the
/// work so far: a pause has a cost, and a turn grows with what is at stake.
const LEAST_TURN: u64 = 1 << 20;
const TURN_SHARE: u64 = 4;

/// What the rival may use besides its head start once F4 has used `work`. A
/// unit of it takes about twice as long as one of F4, whose numbers are
/// short, so this is about half of the time of F4. Where Buchberger's
/// algorithm is the faster one by far it finishes within its head start or
/// soon after it, and a race that lasts longer is more often won by F4.
fn share(work: u64) -> u64 {
    work / 4
}

/// Why F4 ended without a result.
#[derive(Debug)]
pub(in crate::groebner) enum Stop {
    /// An exponent outgrew its packed field.
    Overflow,
    /// The rival has the basis.
    Overtaken,
    /// The run stopped it, or a composite modulus.
    Failed(PolynomialError),
}

impl From<Overflow> for Stop {
    fn from(_: Overflow) -> Stop {
        Stop::Overflow
    }
}

impl From<PolynomialError> for Stop {
    fn from(error: PolynomialError) -> Stop {
        Stop::Failed(error)
    }
}

impl From<Interrupt> for Stop {
    fn from(interrupt: Interrupt) -> Stop {
        Stop::Failed(interrupt.into())
    }
}

impl From<ArithmeticError> for Stop {
    fn from(error: ArithmeticError) -> Stop {
        Stop::Failed(error.into())
    }
}

/// Buchberger's algorithm on the same inputs.
pub(super) struct Rival<'r, R: Coefficients> {
    computation: Computation<'r, R>,
    meter: Meter,
    /// How it ended. An exponent that is too large ends it with an error,
    /// which counts only if F4 gives up too.
    end: Option<Result<Vec<Element<R::Value>>, PolynomialError>>,
}

impl<'r, R: Coefficients> Rival<'r, R> {
    /// A computation that has used up its head start, which `meter` counted.
    pub(super) fn new(computation: Computation<'r, R>, meter: Meter) -> Rival<'r, R> {
        Rival {
            computation,
            meter,
            end: None,
        }
    }

    pub(super) fn finish(mut self) -> Result<Vec<Element<R::Value>>, PolynomialError> {
        if let Some(end) = self.end {
            return end;
        }
        self.meter.allow(u64::MAX);
        Ok(self
            .computation
            .advance(&self.meter)?
            .expect("an unlimited computation finishes"))
    }
}

/// A rival over any coefficients.
pub(super) trait Contender {
    /// Go on until the work in all is `limit`. Whether the basis is there.
    fn advance(&mut self, limit: u64) -> Result<bool, PolynomialError>;
}

impl<R: Coefficients> Contender for Rival<'_, R> {
    fn advance(&mut self, limit: u64) -> Result<bool, PolynomialError> {
        self.meter.allow(limit);
        while self.end.is_none() && !self.meter.is_exhausted() {
            match self.computation.advance(&self.meter) {
                Ok(basis) => self.end = basis.map(Ok),
                Err(error @ PolynomialError::ExponentOverflow) => self.end = Some(Err(error)),
                Err(error) => return Err(error),
            }
        }
        Ok(matches!(self.end, Some(Ok(_))))
    }
}

pub(in crate::groebner) struct Pace<'r> {
    run: &'r Run,
    used: Cell<u64>,
    /// The work at which the run is checked again.
    check_at: Cell<u64>,
    /// The work at which the rival has its turn.
    turn_at: Cell<u64>,
    /// What the rival used before F4 began.
    head_start: u64,
    rival: Option<&'r RefCell<dyn Contender + 'r>>,
}

impl<'r> Pace<'r> {
    pub(super) fn alone(run: &'r Run) -> Pace<'r> {
        Pace {
            run,
            used: Cell::new(0),
            check_at: Cell::new(CHECK_INTERVAL),
            turn_at: Cell::new(u64::MAX),
            head_start: 0,
            rival: None,
        }
    }

    /// Against a rival that has used `head_start` already.
    pub(super) fn against(
        run: &'r Run,
        rival: &'r RefCell<dyn Contender + 'r>,
        head_start: u64,
    ) -> Pace<'r> {
        Pace {
            turn_at: Cell::new(LEAST_TURN),
            head_start,
            rival: Some(rival),
            ..Pace::alone(run)
        }
    }

    pub(super) fn run(&self) -> &'r Run {
        self.run
    }

    /// Stop if the run says so.
    pub(super) fn check(&self) -> Result<(), Stop> {
        Ok(self.run.check()?)
    }

    /// Count work that is about to be done.
    #[inline]
    pub(super) fn charge(&self, units: u64) -> Result<(), Stop> {
        let used = self.used.get().saturating_add(units);
        self.used.set(used);
        if used < self.check_at.get() {
            return Ok(());
        }
        self.pause(used)
    }

    #[cold]
    fn pause(&self, used: u64) -> Result<(), Stop> {
        self.run.check()?;
        self.check_at.set(used.saturating_add(CHECK_INTERVAL));
        if used < self.turn_at.get() {
            return Ok(());
        }
        let turn = LEAST_TURN.max(used / TURN_SHARE);
        self.turn_at.set(used.saturating_add(turn));
        let limit = self.head_start.saturating_add(share(used));
        match self.rival {
            Some(rival) if rival.borrow_mut().advance(limit)? => Err(Stop::Overtaken),
            _ => Ok(()),
        }
    }
}
