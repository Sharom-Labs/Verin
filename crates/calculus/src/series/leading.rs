//! The leading term of an expansion, which is all a limit needs: the first
//! nonzero coefficient `c·t^e` (with `c` a polynomial in `log t` for a
//! log-series), or the knowledge that every coefficient through `t⁰`
//! vanishes, so the expression tends to zero.
//!
//! Every coefficient the engine reports is exact, so the first nonzero one
//! is the true leading term even when cancellation stopped the expansion
//! short of the bound asked for; only an expansion with no nonzero
//! coefficient and a remainder not beyond `t⁰` is retried with padding.

use verin_kernel::{Ctx, Error, ErrorKind, Expr, NodeView};

use super::coefficient::Coefficient;
use super::expand::Expander;
use super::point::Place;
use super::truncated::Bound;

/// How far past `t⁰` a probing call looks for a leading term.
const PROBE_LIMIT: i64 = 64;

/// Products of terms of symbolic coefficients in one search. A difference
/// that is zero in disguise cancels at every length, and with several atoms
/// in the coefficients their number of terms grows like a power of it.
const LARGEST_WORK: usize = 200_000;

/// `c·t^(numerator/denominator)`, `c = Σ c_k·(log t)^k`.
#[derive(Clone, Debug)]
pub(crate) struct LeadingTerm {
    pub(crate) numerator: i64,
    pub(crate) denominator: i64,
    /// The nonzero coefficients of `(log t)^k`, by ascending `k`.
    pub(crate) by_log_power: Vec<(u32, Expr)>,
    /// Whether a coefficient still mentions the variable (`1/log t`): then
    /// it varies like a rational function of `log t`, more slowly than any
    /// power of `t`, but it is no constant.
    pub(crate) varies: bool,
}

#[derive(Clone, Debug)]
pub(crate) enum Leading {
    /// Every coefficient through `t⁰` is zero and the remainder is
    /// `O(t^e·|log t|^L)` with `e > 0` (or the expression is exactly 0).
    Vanishes,
    Term(LeadingTerm),
}

/// The leading behavior of an expression at a place, with the guards the
/// expansion needs (cut guards, the input's own guards, `u ≠ 0` for the
/// parameters it divides by: [`super::requirements`]) and the rule
/// theorems it cites.
#[derive(Clone, Debug)]
pub(crate) struct Found {
    pub(crate) leading: Leading,
    pub(crate) guards: Vec<Expr>,
    pub(crate) cites: Vec<&'static str>,
}

/// The leading term of `expression` at `place`, or [`Leading::Vanishes`]
/// when every coefficient through `t⁰` is zero.
pub(crate) fn leading_term(ctx: &Ctx<'_>, expression: Expr, place: Place) -> Result<Found, Error> {
    leading_term_beyond(ctx, expression, place, false, None)
}

/// [`leading_term`], looking past `t⁰` (up to [`PROBE_LIMIT`]) when
/// `probe` is set, so a vanishing expression still gets its leading term;
/// with `log_value`, an expression equal to `log t` along the path is used
/// for it (so `log t` is a coefficient like any other).
pub(crate) fn leading_term_beyond(
    ctx: &Ctx<'_>,
    expression: Expr,
    place: Place,
    probe: bool,
    log_value: Option<Expr>,
) -> Result<Found, Error> {
    let (value, mut guards) = match ctx.view(expression)? {
        NodeView::Guarded { value, conditions } => (value, conditions.to_vec()),
        _ => (expression, Vec::new()),
    };
    let mut padding = 0;
    let attempts = if probe {
        super::RETRIES + 7
    } else {
        super::RETRIES
    };
    let mut products_left = LARGEST_WORK;
    for _ in 0..attempts {
        let mut expander = Expander::new(ctx, place)?;
        expander.arithmetic.products_left.set(Some(products_left));
        expander.log_value = log_value;
        let series = expander.expand(value, Bound::new(padding, 1))?;
        products_left = expander.arithmetic.products_left.get().unwrap_or(0);
        let leading = if series.valuation().is_some() {
            let c = &series.coefficients[0];
            let by_log_power = if let Coefficient::Rational(_) = c {
                // The common leading coefficient cannot contain log(t).
                // Avoid constructing and interning that expression just
                // to discard it, even at a shifted point or infinity.
                vec![(0, expander.arithmetic.to_expr(c)?)]
            } else {
                split_by_log(&expander, c, place.log_basis(ctx)?)?
            };
            let mut varies = false;
            for &(_, c) in &by_log_power {
                varies |= expander.mentions(c)?;
            }
            Some(Leading::Term(LeadingTerm {
                numerator: series.start,
                denominator: series.denominator,
                by_log_power,
                varies,
            }))
        } else if series.is_zero_exactly()
            || (series.order > 0 && !(probe && padding < PROBE_LIMIT))
        {
            Some(Leading::Vanishes)
        } else {
            None
        };
        if let Some(leading) = leading {
            let Some(conditions) = expander.nonzero_conditions()? else {
                return Err(super::requirements::unreadable_divisor());
            };
            for guard in expander.guards_near_point()?.into_iter().chain(conditions) {
                if !guards.contains(&guard) {
                    guards.push(guard);
                }
            }
            return Ok(Found {
                leading,
                guards,
                cites: expander.cites,
            });
        }
        padding = if padding == 0 { 1 } else { padding * 2 };
    }
    Err(Error::new(
        ErrorKind::PrecisionNotReached,
        "the expansion lost every term to cancellation before reaching its leading term",
    ))
}

/// `c` as `Σ c_k·(log t)^k`, the coefficients built as expressions.
fn split_by_log(
    expander: &Expander<'_, '_>,
    c: &Coefficient,
    log_atom: Expr,
) -> Result<Vec<(u32, Expr)>, Error> {
    let arithmetic = &expander.arithmetic;
    let Coefficient::Symbolic(s) = c else {
        return Ok(vec![(0, arithmetic.to_expr(c)?)]);
    };
    if !s
        .terms
        .iter()
        .any(|(monomial, _)| monomial.iter().any(|&(atom, _)| atom == log_atom))
    {
        return Ok(vec![(0, arithmetic.to_expr(c)?)]);
    }
    let mut groups: Vec<(u32, Vec<_>)> = Vec::new();
    for (monomial, q) in &s.terms {
        let power = monomial
            .iter()
            .find(|&&(atom, _)| atom == log_atom)
            .map_or(0, |&(_, k)| k);
        let rest: Vec<_> = monomial
            .iter()
            .copied()
            .filter(|&(atom, _)| atom != log_atom)
            .collect();
        match groups.iter_mut().find(|(k, _)| *k == power) {
            Some((_, terms)) => terms.push((rest, q.clone())),
            None => groups.push((power, vec![(rest, q.clone())])),
        }
    }
    groups.sort_by_key(|(k, _)| *k);
    let mut result = Vec::with_capacity(groups.len());
    for (power, terms) in groups {
        let terms = super::symbolic::collect(expander.ctx, terms)?;
        if !terms.is_empty() {
            result.push((power, super::symbolic::to_expr(expander.ctx, &terms)?));
        }
    }
    Ok(result)
}
