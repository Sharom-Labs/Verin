//! Certificate kinds and formats, the step recorder, and the checker framework.
//!
//! - [`Recording`] collects steps while `Settings.recording` is on;
//!   construction rules contribute steps that cite Lean theorems.
//! - [`rewrite_chain`] turns recorded steps into a certificate; the
//!   [`checkers`] confirm certificates and operation results by exact
//!   evaluation; [`lean`] writes a Lean proof script for a certificate.
//!   `verin-format` writes and reads certificates and steps as versioned
//!   bytes and lists the theorems a certificate may cite.

pub mod certificate;
pub mod checkers;
pub mod core;
pub mod lean;
mod recording;
mod scalars;

use verin_kernel::{RegistrationError, RegistryBuilder};

pub use certificate::{
    EXPANSION, FACTORIZATION, GCD_COFACTORS, REWRITE_CHAIN, claim, rewrite_chain,
    rewrite_chain_steps,
};
pub use checkers::{
    check_certificate, check_claim, check_step, checked_certificate_kinds, checked_operations,
    exact_simplification, first_refuted,
};
pub use recording::{Recording, check_operation_step, record};
pub use verin_format::RecordedStep;

/// Registers the certificate kinds and the operations' checkers.
pub fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    certificate::register(builder)?;
    checkers::register(builder)
}
