//! Arithmetic on jets in the same expansion coordinate. Never treat a
//! missing coefficient as zero at or above the input remainder.

use verin_kernel::{Ctx, Error, ErrorKind, Expr, NodeView, Value};

use super::coefficient::{Arithmetic, Coefficient};
use super::expand::Expander;
use super::operations::{MAX_ORDER, stored};
use super::point::Place;
use super::requirements::{stated, with_unstated};
use super::truncated::{Bound, Series, gcd};
use super::{build, infinite, series_of};

pub(crate) fn add(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    binary(ctx, args, false)
}

pub(crate) fn multiply(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    binary(ctx, args, true)
}

fn binary(ctx: &Ctx<'_>, args: &[Value], product: bool) -> Result<Value, Error> {
    let [Value::Expr(a), Value::Expr(b)] = args else {
        return Err(crate::invalid("other", "expected two series expansions"));
    };
    let (a, b) = (ctx.force_bounded(*a)?, ctx.force_bounded(*b)?);
    let ai = infinite::source(ctx, a)?;
    let bi = infinite::source(ctx, b)?;
    if let (Some((ap, aa)), Some((bp, ba))) = (&ai, &bi) {
        same_place(*ap, *bp)?;
        let (Value::Expr(a), Value::Expr(b)) = (&aa[0], &ba[0]) else {
            return Err(crate::invalid("series", "expected series sources"));
        };
        let mut args = aa.clone();
        args[0] = Value::Expr(if product {
            ctx.multiply(*a, *b)?
        } else {
            ctx.add(*a, *b)?
        });
        return infinite::pending(ctx, &args).map(Value::Expr);
    }
    let ((place, mut a, mut guards), mut b, extra) = match (ai, bi) {
        (Some((place, args)), None) | (None, Some((place, args))) => {
            let (finite, guards) = stored(
                ctx,
                if matches!(ctx.view(a)?, NodeView::Pending(_)) {
                    b
                } else {
                    a
                },
            )?;
            same_place(finite.place, place)?;
            let Value::Expr(source) = args[0] else {
                return Err(crate::invalid("series", "expected a series source"));
            };
            let (other, extra) = if product {
                product_prefix(ctx, source, place, &finite.series)?
            } else {
                let (other, extra, _) = series_of(
                    ctx,
                    source,
                    place,
                    finite.series.order,
                    finite.series.denominator,
                )?;
                (other, extra)
            };
            ((place, finite.series, guards), other, extra)
        }
        (None, None) => {
            let (a, guards) = stored(ctx, a)?;
            let (b, extra) = stored(ctx, b)?;
            same_place(a.place, b.place)?;
            ((a.place, a.series, guards), b.series, extra)
        }
        (Some(_), Some(_)) => unreachable!("handled two infinite series above"),
    };
    guards.extend(extra);
    // What a term of an operand states is lost where the terms cancel.
    let mut conditions = stated(ctx, place, &a)?;
    conditions.extend(stated(ctx, place, &b)?);
    check_grid(&a, &b)?;
    let arithmetic = Arithmetic::new(ctx);
    // Stored jets omit the logarithmic degree of their coefficients. It is
    // needed in a product, and for what a sum drops at the other's remainder.
    let cut = |s: &Series, by: &Series| {
        i128::from(by.order) * i128::from(s.denominator)
            < i128::from(s.order) * i128::from(by.denominator)
    };
    let needed = [product || cut(&a, &b), product || cut(&b, &a)];
    let mut expander = Expander::new(ctx, place)?;
    let mut log_atom = None;
    for (series, needed) in [&mut a, &mut b].into_iter().zip(needed) {
        if needed {
            let degree = log_degree(&arithmetic, place, &mut expander, &mut log_atom, series)?;
            // Including the remainder's degree also covers the product of
            // the two remainders (essential when neither has known terms).
            series.coefficient_logs = degree.max(series.logs);
        }
    }
    let result = if product {
        Series::multiply(&arithmetic, &a, &b)?
    } else {
        Series::add(&arithmetic, &a, &b)?
    };
    // If the computed prefix of an unbounded operand is exactly zero,
    // keep an explicit order on the resulting finite jet.
    let result = if result.is_exact() {
        result.truncated(a.order.min(b.order))
    } else {
        result
    };
    let guards = with_unstated(ctx, guards, conditions, &result.coefficients)?;
    build(ctx, &place, &result, &guards).map(Value::Expr)
}

/// The highest power of `log t` in a coefficient, read from its monomials.
/// `log_atom` keeps the atom that stands for the logarithm.
fn log_degree(
    arithmetic: &Arithmetic<'_, '_>,
    place: Place,
    expander: &mut Expander<'_, '_>,
    log_atom: &mut Option<Expr>,
    series: &Series,
) -> Result<u32, Error> {
    let ctx = arithmetic.ctx;
    let mut limit = 0;
    for coefficient in &series.coefficients {
        let Coefficient::Symbolic(symbolic) = coefficient else {
            continue;
        };
        for (monomial, _) in &symbolic.terms {
            ctx.check()?;
            let mut degree = 0u32;
            for &(atom, power) in monomial {
                if expander.mentions(atom)? {
                    let log = match *log_atom {
                        Some(e) => e,
                        None => {
                            let log = place.log_basis(ctx)?;
                            let value = match ctx.view(log)? {
                                NodeView::Guarded { value, .. } => value,
                                _ => log,
                            };
                            // The reciprocal charts store -log(±x).
                            // Its single varying polynomial atom is log(±x).
                            let as_coefficient = arithmetic.read(value)?;
                            let Coefficient::Symbolic(s) = as_coefficient else {
                                return Err(crate::invalid(
                                    "series",
                                    "invalid logarithmic coordinate",
                                ));
                            };
                            let [(monomial, _)] = s.terms.as_slice() else {
                                return Err(crate::invalid(
                                    "series",
                                    "invalid logarithmic coordinate",
                                ));
                            };
                            let &[(e, 1)] = monomial.as_slice() else {
                                return Err(crate::invalid(
                                    "series",
                                    "invalid logarithmic coordinate",
                                ));
                            };
                            *log_atom = Some(e);
                            e
                        }
                    };
                    if atom != log {
                        return Err(crate::invalid(
                            "series",
                            "a coefficient contains the expansion variable outside log(t)",
                        ));
                    }
                    // Each monomial has at most one entry for the log atom.
                    degree = power;
                }
            }
            limit = limit.max(degree);
        }
    }
    Ok(limit)
}

fn check_grid(a: &Series, b: &Series) -> Result<(), Error> {
    let q =
        i128::from(a.denominator / gcd(a.denominator, b.denominator)) * i128::from(b.denominator);
    if q > i128::from(MAX_ORDER)
        || [a, b].into_iter().any(|s| {
            let scale = q / i128::from(s.denominator);
            [s.start, if s.is_exact() { s.start } else { s.order }]
                .into_iter()
                .any(|e| (i128::from(e) * scale).abs() > i128::from(MAX_ORDER))
                || (s.coefficients.len() as i128) * scale > i128::from(MAX_ORDER)
        })
    {
        return Err(Error::new(
            ErrorKind::PrecisionNotReached,
            "combined series grid exceeds the precision limit",
        ));
    }
    Ok(())
}

/// A finite jet with valuation `v` and remainder `O(t^r)` knows `r-v`
/// powers relative to its leading term. Match that relative precision in
/// the unbounded germ, not its absolute cutoff, so only the finite input
/// limits the product's order.
fn product_prefix(
    ctx: &Ctx<'_>,
    source: Expr,
    place: Place,
    finite: &Series,
) -> Result<(Series, Vec<Expr>), Error> {
    let mut expander = Expander::new(ctx, place)?;
    let mut other = expander.expand(source, Bound::new(0, 1))?;
    if !other.is_zero_exactly() && other.valuation().is_none() {
        // The first remainder is a lower bound on the unknown valuation.
        // Jump to it rather than probing term by term from zero.
        other = expander.with_valuation(source, Bound::new(other.order, other.denominator))?;
    }
    let mut guards = std::mem::take(&mut expander.guards);
    guards.extend(expander.conditions_beside(&other, &guards)?);
    if let (Some(v), Some(w)) = (finite.valuation(), other.valuation())
        && !other.is_exact()
    {
        check_grid(finite, &other)?;
        // Request through the boundary inclusively: a refinement may
        // discover a finer grid than was visible in the leading term.
        let bound = Bound::new(finite.order - v, finite.denominator).minus(-w, other.denominator);
        if !other.meets(bound) {
            let (refined, extra, _) =
                series_of(ctx, source, place, bound.numerator, bound.denominator)?;
            other = refined;
            for guard in extra {
                if !guards.contains(&guard) {
                    guards.push(guard);
                }
            }
        }
    }
    Ok((other, guards))
}

fn same_place(a: Place, b: Place) -> Result<(), Error> {
    if a.variable == b.variable && a.point == b.point && a.side == b.side {
        Ok(())
    } else {
        Err(crate::invalid(
            "other",
            "series arithmetic needs the same variable, expansion point and side",
        ))
    }
}
