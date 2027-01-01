//! `series_expansion`: Taylor, Laurent, and Puiseux expansions in one
//! variable about a point, with an explicit big-O remainder, and the
//! machinery limits will build on.
//!
//! - [`truncated`]: the engine's value, dense coefficients of
//!   `t^(k/q)` and a remainder `O(t^(order/q))`;
//! - [`coefficient`]: exact rational coefficients on a fast path,
//!   polynomials in their atoms otherwise ([`symbolic`]);
//! - [`recurrences`]: each function of a series in `O(n²)` coefficient
//!   operations;
//! - [`expand`], [`functions`]: from an expression to its series, one
//!   memoized pass asking each node for the precision it must reach;
//! - [`branches`]: branch cuts and branch points, guarded as derivatives
//!   are;
//! - [`requirements`]: the parameters that must not vanish;
//! - [`point`]: the expansion variable `t → 0` for each point and side;
//! - [`node`]: the result as the expression `truncated_series(...)`;
//! - [`reading`]: the value back from its printed parts;
//! - [`operations`]: the declared operations.

mod airy;
mod argument;
pub(crate) mod arithmetic;
mod bessel;
mod bessel_composed_origin;
mod bessel_log;
mod bessel_regular;
mod beta;
pub(crate) mod branches;
mod coefficient;
mod elliptic;
mod expand;
mod exponential_basis;
mod functions;
mod gamma;
mod general;
pub(crate) use general::sum_power_series;
mod hypergeometric;
mod infinite;
mod integrals;
mod jacobi;
mod lambert;
pub(crate) mod leading;
mod lerch;
mod lerch_boundary;
pub(crate) mod node;
pub(crate) mod operations;
pub(crate) mod point;
mod polylog;
mod rational_product;
pub(crate) mod reading;
mod recurrences;
pub(crate) mod requirements;
mod symbolic;
mod truncated;
mod zeta;

use verin_kernel::{Ctx, Error, ErrorKind, Expr, NodeView};

use expand::Expander;
pub(crate) use point::Place;
use truncated::{Bound, Series};

/// How many times the whole expansion is retried with more padding when
/// cancellation leaves it short of the bound.
const RETRIES: u32 = 6;

/// The expansion of `expression` at `place` through exponent
/// `up_to_numerator / up_to_denominator` inclusive, with the guards it
/// needs and the rule theorems it relies on.
pub(crate) fn series_of(
    ctx: &Ctx<'_>,
    expression: Expr,
    place: Place,
    up_to_numerator: i64,
    up_to_denominator: i64,
) -> Result<(Series, Vec<Expr>, Vec<&'static str>), Error> {
    let bound = Bound::new(up_to_numerator, up_to_denominator);
    let (value, mut input_guards) = match ctx.view(expression)? {
        NodeView::Guarded { value, conditions } => (value, conditions.to_vec()),
        _ => (expression, Vec::new()),
    };
    let mut padding = 0;
    for _ in 0..RETRIES {
        let mut expander = Expander::new(ctx, place)?;
        let series = expander.expand(value, bound.plus_integer(padding))?;
        if series.meets(bound) {
            let series = series.truncated_to(bound);
            let mut guards = std::mem::take(&mut input_guards);
            let own = expander.guards_near_point()?;
            for guard in own {
                if !guards.contains(&guard) {
                    guards.push(guard);
                }
            }
            guards.extend(expander.conditions_beside(&series, &guards)?);
            return Ok((series, guards, expander.cites));
        }
        padding = if padding == 0 { 1 } else { padding * 2 };
    }
    Err(Error::new(
        ErrorKind::PrecisionNotReached,
        "series_expansion lost too many terms to cancellation to reach up_to; the expression may be zero to high order in a form the expansion cannot simplify",
    ))
}

/// `series` at `place` as the expression `truncated_series(...)`, under
/// `guards`.
pub(crate) fn build(
    ctx: &Ctx<'_>,
    place: &Place,
    series: &Series,
    guards: &[Expr],
) -> Result<Expr, Error> {
    let node = node::build(ctx, place, series)?;
    crate::derivative::guard(ctx, node, guards)
}
