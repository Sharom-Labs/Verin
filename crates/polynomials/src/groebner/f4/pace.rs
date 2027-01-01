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

use verin_arithmetic::{ArithmeticError, Integer};
use verin_execution::{Interrupt, Run};

use super::super::buchberger::Computation;
use super::super::coefficients::Integers;
use super::super::reduction::Element;
use super::super::work::Meter;
use super::monomials::Overflow;
use crate::PolynomialError;

/// Work between two checks of the run.
const CHECK_INTERVAL: u64 = 1 << 16;

/// Work of F4 between two turns of the rival at least, and as a share of the
/// work so far: a pause has a cost, and a turn grows with what is at stake.
const LEAST_TURN: u64 = 1 << 22;
const TURN_SHARE: u64 = 4;

/// Work of about a second, see [`share`].
const LONG: u64 = 1 << 30;

/// What the rival may use besides its head start once F4 has used `work`: a
/// half, and a quarter of what goes beyond [`LONG`]. Where Buchberger's
/// algorithm is the faster one by far it finishes within its head start or
/// soon after it, and a race that lasts longer is more often won by F4.
fn share(work: u64) -> u64 {
    work / 4 + work.min(LONG) / 4
}

/// Why F4 ended without a result.
#[derive(Debug)]
pub(super) enum Stop {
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
pub(super) struct Rival<'r> {
    computation: Computation<'r, Integers<'r>>,
    meter: Meter,
}

impl<'r> Rival<'r> {
    pub(super) fn new(computation: Computation<'r, Integers<'r>>) -> Rival<'r> {
        Rival {
            computation,
            meter: Meter::with_limit(0),
        }
    }

    /// Go on until the work in all is `limit`; the basis, if that is enough.
    pub(super) fn advance(
        &mut self,
        limit: u64,
    ) -> Result<Option<Vec<Element<Integer>>>, PolynomialError> {
        self.meter.allow(limit);
        while !self.meter.is_exhausted() {
            if let Some(basis) = self.computation.advance(&self.meter)? {
                return Ok(Some(basis));
            }
        }
        Ok(None)
    }

    pub(super) fn finish(mut self) -> Result<Vec<Element<Integer>>, PolynomialError> {
        self.meter.allow(u64::MAX);
        Ok(self
            .computation
            .advance(&self.meter)?
            .expect("an unlimited computation finishes"))
    }
}

/// The state of the rival in a race.
enum Race<'r> {
    Alone,
    Running(Box<Rival<'r>>),
    Won(Vec<Element<Integer>>),
    /// The rival had to give up, which only an exponent can make it do.
    Lost(PolynomialError),
}

/// How a race ended for the rival.
pub(super) enum Outcome<'r> {
    Basis(Vec<Element<Integer>>),
    Unfinished(Box<Rival<'r>>),
    Failed(PolynomialError),
}

pub(super) struct Pace<'r> {
    run: &'r Run,
    used: Cell<u64>,
    /// The work at which the run is checked again.
    check_at: Cell<u64>,
    /// The work at which the rival has its turn.
    turn_at: Cell<u64>,
    /// What the rival used before F4 began.
    head_start: u64,
    race: RefCell<Race<'r>>,
}

impl<'r> Pace<'r> {
    pub(super) fn alone(run: &'r Run) -> Pace<'r> {
        Pace {
            run,
            used: Cell::new(0),
            check_at: Cell::new(CHECK_INTERVAL),
            turn_at: Cell::new(u64::MAX),
            head_start: 0,
            race: RefCell::new(Race::Alone),
        }
    }

    /// Against a rival that has used `head_start` already.
    pub(super) fn against(run: &'r Run, rival: Box<Rival<'r>>, head_start: u64) -> Pace<'r> {
        Pace {
            turn_at: Cell::new(LEAST_TURN),
            head_start,
            race: RefCell::new(Race::Running(rival)),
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
        let mut race = self.race.borrow_mut();
        if let Race::Running(rival) = &mut *race {
            match rival.advance(self.head_start.saturating_add(share(used))) {
                Ok(None) => {}
                Ok(Some(basis)) => {
                    *race = Race::Won(basis);
                    return Err(Stop::Overtaken);
                }
                Err(error @ PolynomialError::ExponentOverflow) => *race = Race::Lost(error),
                Err(error) => return Err(Stop::Failed(error)),
            }
        }
        Ok(())
    }

    /// What became of the rival; `None` if there was none.
    pub(super) fn outcome(self) -> Option<Outcome<'r>> {
        match self.race.into_inner() {
            Race::Alone => None,
            Race::Running(rival) => Some(Outcome::Unfinished(rival)),
            Race::Won(basis) => Some(Outcome::Basis(basis)),
            Race::Lost(error) => Some(Outcome::Failed(error)),
        }
    }
}
