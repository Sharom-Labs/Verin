//! Certificate kinds and formats, the step recorder, and the checker framework.
//!
//! - [`Recording`] collects steps while `Settings.recording` is on;
//!   construction rules contribute steps that cite Lean theorems.
//! - [`rewrite_chain`] turns recorded steps into a certificate; the
//!   [`checkers`] confirm certificates and operation results by exact
//!   evaluation; [`format`] writes and reads certificates and steps as
//!   versioned bytes; [`lean`] writes a Lean proof script for a certificate.

pub mod certificate;
pub mod checkers;
pub mod format;
pub mod lean;
mod recording;
pub mod theorems;

use cedar_kernel::{RegistrationError, RegistryBuilder};

pub use certificate::{
    EXPANSION, FACTORIZATION, GCD_COFACTORS, REWRITE_CHAIN, claim, rewrite_chain,
    rewrite_chain_steps,
};
pub use checkers::{check_certificate, check_claim, check_step, checked_operations, first_refuted};
pub use recording::{RecordedStep, Recording, record};

/// Registers the certificate kinds and the operations' checkers.
pub fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    certificate::register(builder)?;
    checkers::register(builder)
}
