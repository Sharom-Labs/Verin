//! Arithmetic on jets in the same expansion coordinate. Never treat a
//! missing coefficient as zero at or above the input remainder.

use verin_kernel::{Ctx, Error, ErrorKind, NodeView, Value};

use super::coefficient::{Arithmetic, Coefficient};
use super::expand::Expander;
use super::operations::{MAX_ORDER, stored};
use super::point::Place;
use super::truncated::{Series, gcd};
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
            let (other, extra, _) = series_of(
                ctx,
                source,
                place,
                finite.series.order,
                finite.series.denominator,
            )?;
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
    let q =
        i128::from(a.denominator / gcd(a.denominator, b.denominator)) * i128::from(b.denominator);
    if q > i128::from(MAX_ORDER)
        || [&a, &b].into_iter().any(|s| {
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
    let arithmetic = Arithmetic::new(ctx);
    let result = if product {
        // Stored jets omit the logarithmic degree of their coefficients.
        // Recover it from their monomials, not from the remainder's degree.
        let mut expander = Expander::new(ctx, place)?;
        let mut log_atom = None;
        for series in [&mut a, &mut b] {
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
                            let log = match log_atom {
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
                                    log_atom = Some(e);
                                    e
                                }
                            };
                            if atom != log {
                                return Err(crate::invalid(
                                    "series",
                                    "a coefficient contains the expansion variable outside log(t)",
                                ));
                            }
                            degree = degree.saturating_add(power);
                        }
                    }
                    limit = limit.max(degree);
                }
            }
            // Including the remainder's degree also covers the product of
            // the two remainders (essential when neither has known terms).
            series.coefficient_logs = limit.max(series.logs);
        }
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
    build(ctx, &place, &result, &guards).map(Value::Expr)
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
