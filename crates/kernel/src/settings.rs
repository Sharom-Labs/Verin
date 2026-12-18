use std::time::Duration;

use verin_execution::DEFAULT_THREADS;

use crate::EvidenceLevel;

/// How `Float` arithmetic rounds. Guaranteed (ball) arithmetic is unaffected.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum Rounding {
    /// Round to nearest, ties to even.
    #[default]
    Nearest,
    TowardZero,
    TowardPositiveInfinity,
    TowardNegativeInfinity,
}

/// The settings in effect for a call: an immutable value, shared by pointer.
///
/// Lazy values capture the settings at creation and keep them. Never in
/// settings: assumptions, printing, dialect, seeds, cache control.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Settings {
    /// Working precision in bits (`digits=` converts to bits).
    pub precision_bits: u32,
    pub rounding: Rounding,
    pub time_limit: Option<Duration>,
    pub memory_limit: Option<u64>,
    pub memory_limit_engine: Option<u64>,
    /// Threads a call may use (default [`DEFAULT_THREADS`]). Like the
    /// limits, it is read once, into the call's `Run`, when a binding enters
    /// a call scope: engine code reads `ctx.run().threads()`, and a nested
    /// [`Ctx::with_settings`](crate::Ctx::with_settings) inside a call does
    /// not change it. It never changes a result.
    pub threads: usize,
    pub recording: bool,
    pub minimum_evidence: Option<EvidenceLevel>,
}

impl Default for Settings {
    fn default() -> Settings {
        Settings {
            precision_bits: 53,
            rounding: Rounding::Nearest,
            time_limit: None,
            memory_limit: None,
            memory_limit_engine: None,
            threads: DEFAULT_THREADS,
            recording: false,
            minimum_evidence: None,
        }
    }
}

impl Settings {
    /// The parts that can change a result, for cache keys. Limits, threads,
    /// and recording never change a result, so they are excluded.
    pub fn result_key(&self) -> (u32, Rounding) {
        (self.precision_bits, self.rounding)
    }
}
