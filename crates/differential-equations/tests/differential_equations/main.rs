//! Tests of the algorithms for ordinary differential equations. The crate
//! is internal, so these call its modules directly.

mod engine;
mod support;

mod check;
mod first_order;
mod higher_order;
mod initial_data;
mod kovacic;
mod linear;
mod operators;
mod polynomials;
mod series;
mod systems;
