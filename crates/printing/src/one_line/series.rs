//! Series values, `truncated_series(x, a, side, start, order, logs, c₀, …)`
//! (registered by `cedar-calculus`; see its `series::node`): the terms in
//! the order they matter as the point is approached, ascending powers of
//! `t` (`x - a`, `a - x` on the left, `1/x` at `∞`), then the remainder,
//! `1 + x + x²/2 + O(x³)`.

use cedar_kernel::{BuiltinFunction, Ctx, Error, Expr, FunctionId, Integer, NodeView, Rational};

use super::Printer;
use crate::operators::level;
use crate::structure::is_negative_term;

const TRUNCATED_SERIES: &str = "truncated_series";

/// The series head's identifier, if registered.
pub(crate) fn head(ctx: &Ctx<'_>) -> Option<FunctionId> {
    ctx.registry().function(TRUNCATED_SERIES)
}

/// The parts of a series value to print.
pub(crate) struct Parts {
    /// `c·t^e` for each nonzero coefficient, ascending.
    pub(crate) terms: Vec<Expr>,
    /// `t^order·log(t)^logs`, the argument of `O(...)`.
    pub(crate) remainder: Expr,
    /// The variable, for the approach.
    pub(crate) variable: Expr,
    /// `x → a⁺` or `x → a⁻` for one-sided expansions, `x → ∞` at infinity,
    /// and `x → a` (mark `""`) when the remainder alone does not say where
    /// the expansion is: a point that is not a number, or a remainder `1`.
    pub(crate) approach: Option<(Expr, &'static str)>,
}

fn rational(ctx: &Ctx<'_>, e: Expr) -> Option<(i64, i64)> {
    match ctx.view(e).ok()? {
        NodeView::Integer(n) => Some((n.to_i64()?, 1)),
        NodeView::Rational(q) => Some((q.numerator().to_i64()?, q.denominator().to_i64()?)),
        _ => None,
    }
}

/// `t^e`. At `±∞` (`t = ±1/x`) an integer power is written `±x^(-e)`
/// directly: `(1/x)^e` would carry the condition `x ≠ 0` that construction
/// gives powers of `1/x`, which holds on the path anyway.
fn basis_power(
    ctx: &Ctx<'_>,
    x: Expr,
    side: i64,
    basis: Expr,
    e: &Rational,
) -> Result<Expr, Error> {
    if (side == 2 || side == -2) && e.is_integer() {
        let power = ctx.power(x, ctx.rational(e.negate())?)?;
        let odd = e.numerator().to_i64().is_some_and(|n| n % 2 != 0);
        return if side == -2 && odd {
            ctx.multiply(ctx.integer(Integer::from_i64(-1))?, power)
        } else {
            Ok(power)
        };
    }
    ctx.power(basis, ctx.rational(e.clone())?)
}

/// The terms and remainder of a well-formed series value, or `None`.
pub(crate) fn parts(ctx: &Ctx<'_>, arguments: &[Expr]) -> Result<Option<Parts>, Error> {
    let [x, a, side, start, order, logs, coefficients @ ..] = arguments else {
        return Ok(None);
    };
    let (Some(side), Some((sn, sd)), Some((on, od)), Some((logs, 1))) = (
        rational(ctx, *side).filter(|s| s.1 == 1).map(|s| s.0),
        rational(ctx, *start),
        rational(ctx, *order),
        rational(ctx, *logs),
    ) else {
        return Ok(None);
    };
    let minus_one = ctx.integer(Integer::from_i64(-1))?;
    let basis = match side {
        -1 => ctx.add(*a, ctx.multiply(minus_one, *x)?)?,
        2 => ctx.power(*x, minus_one)?,
        -2 => ctx.multiply(minus_one, ctx.power(*x, minus_one)?)?,
        _ => ctx.add(*x, ctx.multiply(minus_one, *a)?)?,
    };
    let run = ctx.run();
    let start = Rational::new(Integer::from_i64(sn), Integer::from_i64(sd), run)?;
    let order = Rational::new(Integer::from_i64(on), Integer::from_i64(od), run)?;
    let mut terms = Vec::with_capacity(coefficients.len());
    if !coefficients.is_empty() {
        let count = Rational::from_integer(Integer::from_i64(coefficients.len() as i64));
        let step = order.subtract(&start, run)?.divide(&count, run)?;
        let mut exponent = start;
        for &c in coefficients {
            let zero = matches!(ctx.view(c)?, NodeView::Integer(n) if n.is_zero());
            if !zero {
                let power = basis_power(ctx, *x, side, basis, &exponent)?;
                terms.push(ctx.multiply(c, power)?);
            }
            exponent = exponent.add(&step, run)?;
        }
    }
    let mut remainder = basis_power(ctx, *x, side, basis, &order)?;
    if logs > 0 {
        let log = ctx.construct_builtin(BuiltinFunction::Log, &[basis])?;
        let log_power = ctx.power(log, ctx.integer(Integer::from_i64(logs))?)?;
        remainder = ctx.multiply(remainder, log_power)?;
    }
    let approach = match side {
        1 => Some((*a, "⁺")),
        -1 => Some((*a, "⁻")),
        2 => Some((*a, "∞")),
        -2 => Some((*a, "-∞")),
        _ if rational(ctx, *a).is_none() || (on == 0 && logs == 0) => Some((*a, "")),
        _ => None,
    };
    Ok(Some(Parts {
        terms,
        remainder,
        variable: *x,
        approach,
    }))
}

impl Printer<'_, '_> {
    /// `1 + x + x²/2 + O(x³)`, `√x + O(x^(3/2), x → 0⁺)`.
    #[cold]
    #[inline(never)]
    pub(super) fn series(&mut self, parts: Parts) -> Result<(), Error> {
        for (index, &term) in parts.terms.iter().enumerate() {
            if index == 0 {
                self.expression(term, level::SUM)?;
                continue;
            }
            if is_negative_term(self.ctx, term, true)? {
                let minus_one = self.ctx.integer(Integer::from_i64(-1))?;
                let positive = self.ctx.multiply(minus_one, term)?;
                self.out.push_str(" - ");
                self.expression(positive, level::PRODUCT)?;
            } else {
                self.out.push_str(" + ");
                self.expression(term, level::PRODUCT)?;
            }
        }
        if !parts.terms.is_empty() {
            self.out.push_str(" + ");
        }
        self.out.push_str("O(");
        self.expression(parts.remainder, level::SUM)?;
        if let Some((point, mark)) = parts.approach {
            self.out.push_str(", ");
            self.expression(parts.variable, level::SUM)?;
            self.out.push_str(" → ");
            match mark {
                "∞" | "-∞" => self.out.push_str(mark),
                "" => self.expression(point, level::SUM)?,
                // The side mark reads as a superscript of the point.
                _ => {
                    self.expression(point, level::ATOM)?;
                    self.out.push_str(mark);
                }
            }
        }
        self.out.push(')');
        Ok(())
    }
}
