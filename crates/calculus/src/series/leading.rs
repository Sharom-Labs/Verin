//! The leading term of an expansion, which is all a limit needs: the first
//! nonzero coefficient `c·t^e` (with `c` a polynomial in `log t` for a
//! log-series), or the knowledge that every coefficient through `t⁰`
//! vanishes, so the expression tends to zero.
//!
//! Every coefficient the engine reports is exact, so the first nonzero one
//! is the true leading term even when cancellation stopped the expansion
//! short of the bound asked for; only an expansion with no nonzero
//! coefficient and a remainder not beyond `t⁰` is retried with padding.

use cedar_kernel::{Ctx, Error, ErrorKind, Expr, NodeView};

use super::coefficient::Coefficient;
use super::expand::Expander;
use super::point::Place;
use super::truncated::Bound;

/// `c·t^(numerator/denominator)`, `c = Σ c_k·(log t)^k`.
#[derive(Clone, Debug)]
pub(crate) struct LeadingTerm {
    pub(crate) numerator: i64,
    pub(crate) denominator: i64,
    /// The nonzero coefficients of `(log t)^k`, by ascending `k`.
    pub(crate) by_log_power: Vec<(u32, Expr)>,
}

#[derive(Clone, Debug)]
pub(crate) enum Leading {
    /// Every coefficient through `t⁰` is zero and the remainder is
    /// `O(t^e·|log t|^L)` with `e > 0` (or the expression is exactly 0).
    Vanishes,
    Term(LeadingTerm),
}

/// The leading behavior of an expression at a place, with the guards the
/// expansion needs (cut guards, the input's own guards) and the rule
/// theorems it cites.
#[derive(Clone, Debug)]
pub(crate) struct Found {
    pub(crate) leading: Leading,
    pub(crate) guards: Vec<Expr>,
    pub(crate) cites: Vec<&'static str>,
}

/// The leading term of `expression` at `place`.
pub(crate) fn leading_term(ctx: &Ctx<'_>, expression: Expr, place: Place) -> Result<Found, Error> {
    let (value, mut guards) = match ctx.view(expression)? {
        NodeView::Guarded { value, conditions } => (value, conditions.to_vec()),
        _ => (expression, Vec::new()),
    };
    let mut padding = 0;
    for _ in 0..super::RETRIES {
        let mut expander = Expander::new(ctx, place)?;
        let series = expander.expand(value, Bound::new(padding, 1))?;
        let leading = if series.valuation().is_some() {
            let log_atom = place.log_basis(ctx)?;
            let c = &series.coefficients[0];
            Some(Leading::Term(LeadingTerm {
                numerator: series.start,
                denominator: series.denominator,
                by_log_power: split_by_log(&expander, c, log_atom)?,
            }))
        } else if series.is_zero_exactly() || series.order > 0 {
            Some(Leading::Vanishes)
        } else {
            None
        };
        if let Some(leading) = leading {
            for guard in expander.guards {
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
