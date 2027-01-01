//! Exact answers to polynomial inequalities over the real numbers: whether a
//! condition has a solution, whether it always holds, an equivalent condition
//! without quantifiers, and the least and greatest values of a function.
//!
//! Nothing here runs unasked: no construction and no ordinary operation calls
//! this crate. Every search stops at a fixed number of steps ([`Limits`]), and
//! an answer is exact or [`Outcome::Undecided`] with the [`Limit`] reached,
//! never a guess. Floating-point numbers are not used. Nothing is claimed as
//! proved: what an answer rests on, and how far its certificate has been
//! checked, is said by [`Reason`] and [`Verification`].
//!
//! | Question | Function | Certificate |
//! |---|---|---|
//! | Is there a solution? | [`sometimes`] | a point, or a refutation |
//! | Does it always hold? | [`always`] | a refutation of the negation, or a counterexample |
//! | For which parameters? | [`eliminate_quantifiers`], [`solution_intervals`] | none |
//! | How small, how large? | [`optimize`] | a point, and a refutation of "beyond" |
//! | Shadow of a polyhedron | [`project_linear`] | none |
//!
//! Conditions are [`Formula`]s in integer polynomials; only
//! [`read_condition`] knows expressions. See docs/design/real-inequalities.md.

mod counted;
mod covering;
mod decide;
mod decomposition;
mod elimination;
mod formula;
mod limits;
mod linear;
mod optimum;
mod order;
mod point;
mod polynomial;
mod reading;
mod reduction;
mod sign_set;
mod statement;
mod substitution;
mod witness;

pub use covering::CoveringNode;
pub use decide::{Always, Existence, Outcome, always, sometimes};
pub use decomposition::Quantifier;
pub use elimination::{
    QuantifiedFormula, SolutionInterval, eliminate_quantifiers, solution_intervals,
};
pub use formula::{Atom, Formula};
pub use limits::{Limit, Limits};
pub use linear::{
    FarkasCertificate, LinearBound, LinearConstraint, LinearForm, LinearRay, LinearRefutation,
    LinearRelation, project_linear,
};
pub use optimum::{BoundReason, Goal, Objective, OptimalValue, Optimum, beyond, optimize};
pub use point::{AlgebraicCoordinate, Coordinate, Point};
pub use polynomial::Polynomial;
pub use reading::read_condition;
pub use reduction::SolvedEquation;
pub use sign_set::SignSet;
pub use statement::Statement;
pub use witness::{Reason, Refutation, Verification, Witness};
