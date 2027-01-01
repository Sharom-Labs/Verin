//! Linear inequalities in any number of variables over the rationals.
//!
//! Satisfiability is decided by the simplex method for bounded variables of
//! Dutertre and de Moura ("A fast linear-arithmetic solver for DPLL(T)",
//! 2006), with strict inequalities by an infinitesimal (Lemma 1 there), and
//! Bland's rule, which ends it. "No solution" comes with multipliers that add
//! the inequalities up to a contradiction (Farkas 1902; with strict ones,
//! Motzkin's transposition theorem, 1936); "a solution" with a rational point.

mod certificate;
mod form;
mod infinitesimal;
mod optimum;
mod projection;
mod simplex;
mod system;

pub use certificate::{FarkasCertificate, LinearConstraint, LinearRelation};
pub use form::LinearForm;
pub use optimum::{LinearBound, LinearRay};
pub(crate) use optimum::{LinearInfimum, minimize};
pub use projection::project_linear;
pub use system::LinearRefutation;
pub(crate) use system::{LinearAnswer, LinearSystem, decide, read};
