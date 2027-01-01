//! Equations that become `w' = r(w) t'(x)` in some `w(x, y)`: separable
//! ones, and those the other methods bring to this form.

use verin_kernel::{BuiltinFunction as F, Error, Expr, Integer, Truth};

use super::{Branch, found, not_applicable, not_found};
use crate::build;
use crate::pieces;
use crate::problem::{Candidates, Equation, Family, Found, Kind, Method, Relation, Solver};
use crate::services::{Root, zeros};

/// A change to a variable `w` with `dw/dx = rate(w) · time'(x)`.
#[derive(Clone, Copy, Debug)]
pub struct Change {
    /// The symbol `w`.
    pub w: Expr,
    /// In `w` alone.
    pub rate: Expr,
    /// In `x` alone.
    pub time: Expr,
    /// `w` in `x` and `y`.
    pub forward: Expr,
    /// `y` in `x` and `w`.
    pub backward: Expr,
}

/// `∫ dw/rate(w) = time(x) + C`, and the constants `w` with
/// `rate(w) = 0`, which dividing by the rate loses.
pub fn solve_by_quadrature(
    solver: &Solver<'_, '_>,
    equation: &Equation,
    change: &Change,
    method: Method,
) -> Result<Found, Error> {
    let ctx = solver.ctx;
    let real = equation.is_real(ctx)?;
    let mut families = Vec::new();
    let mut ignored = Vec::new();
    let time = build::unguard(ctx, change.time, &mut ignored)?;
    // Whether no candidate was dropped and no antiderivative narrows the
    // real line.
    let mut all = !real || build::is_real_where(ctx, time, &[])?;

    let at_rest = zeros(ctx, solver.services, change.rate, change.w)?;
    for Root { value, condition } in &at_rest.values {
        let y = build::substitute(ctx, change.backward, &[(change.w, *value)])?;
        if let Some(y) = y {
            families.push(
                Family::explicit(y, &[], Kind::Singular, method).with_conditions(&[*condition]),
            );
        } else {
            all = false;
        }
    }

    let one = build::integer(ctx, 1)?;
    let integrand = build::divide(ctx, one, change.rate)?;
    let elapsed = solver.services.integrate(ctx, integrand, change.w)?;
    let elapsed = build::unguard(ctx, elapsed, &mut ignored)?;
    let constant = solver.symbol(real)?;
    // An integral with parameters can have cases.
    let in_w = Equation {
        x: change.w,
        ..equation.clone()
    };
    for case in pieces::cases(solver, &in_w, elapsed)? {
        let elapsed = case.value;
        let relation = match absorb_logarithms(solver, elapsed)? {
            // Σ nᵢ log|vᵢ| = m (time + C₁), so Π vᵢ^nᵢ = C exp(m time): one C
            // stands for exp(m C₁) and for both signs, and for zero too where
            // that is a solution.
            Some(Absorbed {
                above,
                below,
                multiple,
            }) => {
                let exponent = build::multiply(ctx, &[multiple, time])?;
                let growth = exponential_up_to_sign(solver, exponent)?;
                let right = build::multiply(ctx, &[constant, growth, below])?;
                build::subtract(ctx, above, right)?
            }
            None => {
                all = all && (!real || build::is_real_where(ctx, elapsed, &case.conditions)?);
                build::subtract(ctx, elapsed, build::add(ctx, &[time, constant])?)?
            }
        };
        let roots = solver.services.solve(ctx, relation, change.w)?;
        let (general, no_loss) = super::families_of_roots(
            solver,
            equation,
            &roots.values,
            constant,
            method,
            &|value| build::substitute(ctx, change.backward, &[(change.w, value)]),
        )?;
        all = all && no_loss;
        families.extend(general.into_iter().map(|family| case.family(family)));
        if !roots.complete || roots.values.is_empty() {
            let Some(implicit) = build::substitute(ctx, relation, &[(change.w, change.forward)])?
            else {
                all = false;
                continue;
            };
            families.push(case.family(Family::new(
                Relation::Implicit(implicit),
                &[constant],
                Kind::General,
                method,
            )));
        }
    }
    if families.is_empty() {
        return not_found("no solution of the separated equation");
    }
    if all && at_rest.complete {
        // On an interval a solution is at rest everywhere or, where the
        // rate is Lipschitz, nowhere: solutions can only leave a zero of
        // the rate where its derivative is unbounded.
        let steepness = build::derivative(ctx, change.rate, change.w)?;
        let Some(steepness) = build::substitute(ctx, steepness, &[(change.w, change.forward)])?
        else {
            return found(Candidates::of(families));
        };
        let mut guards = Vec::new();
        let steepness = build::unguard(ctx, steepness, &mut guards)?;
        // The derivative may be undefined somewhere.
        let partial = verin_kernel::FactBits::HAS_PARTIAL;
        let singular = ctx.facts(steepness)?.bits.contains(partial);
        if singular || !guards.is_empty() {
            let rate = build::substitute(ctx, change.rate, &[(change.w, change.forward)])?;
            return found(match rate {
                Some(rate) => Candidates::complete(families, vec![rate]),
                None => Candidates::of(families),
            });
        }
        return found(Candidates::complete(families, Vec::new()));
    }
    found(Candidates::of(families))
}

/// `exp(e)` with `exp(n log|v|)` as `vⁿ` for an integer `n`: equal up to a
/// sign on each side of a zero of `v`, which a constant factor takes up.
fn exponential_up_to_sign(solver: &Solver<'_, '_>, e: Expr) -> Result<Expr, Error> {
    let ctx = solver.ctx;
    let (mut product, mut rest) = (Vec::new(), Vec::new());
    for term in build::terms(ctx, build::rewritten(ctx, "expand", e)?)? {
        let (mut coefficient, mut argument, mut plain) = (verin_kernel::Rational::ONE, None, true);
        for factor in build::factors(ctx, term)? {
            if let Some(value) = build::rational_value(ctx, factor)? {
                coefficient = coefficient.multiply(&value, ctx.run())?;
            } else if let Some(&[inner]) = build::arguments_of(ctx, factor, F::Log)?
                && argument.is_none()
            {
                argument = Some(inner);
            } else {
                plain = false;
            }
        }
        match argument {
            Some(argument) if plain && coefficient.is_integer() => {
                let argument = match build::arguments_of(ctx, argument, F::Magnitude)? {
                    Some(&[inner]) if build::is_real(ctx, inner)? => inner,
                    _ => argument,
                };
                product.push(ctx.power(argument, build::rational(ctx, &coefficient)?)?);
            }
            _ => rest.push(term),
        }
    }
    if !rest.is_empty() {
        product.push(build::exponential(ctx, build::add(ctx, &rest)?)?);
    }
    build::multiply(ctx, &product)
}

/// `(1/m) Σ nᵢ log(vᵢ)`, or with `log|vᵢ|`, for integers `nᵢ`.
struct Absorbed {
    /// The product of `vᵢ^nᵢ` with `nᵢ > 0`.
    above: Expr,
    /// The product of `vᵢ^(-nᵢ)` with `nᵢ < 0`.
    below: Expr,
    /// `m`.
    multiple: Expr,
}

fn absorb_logarithms(solver: &Solver<'_, '_>, e: Expr) -> Result<Option<Absorbed>, Error> {
    let ctx = solver.ctx;
    let expanded = build::rewritten(ctx, "expand", e)?;
    let mut parts = Vec::new();
    let mut multiple = Integer::ONE;
    for term in build::terms(ctx, expanded)? {
        let mut coefficient = verin_kernel::Rational::ONE;
        let mut logarithm = None;
        for factor in build::factors(ctx, term)? {
            if let Some(value) = build::rational_value(ctx, factor)? {
                coefficient = coefficient.multiply(&value, ctx.run())?;
            } else if let Some(&[argument]) = build::arguments_of(ctx, factor, F::Log)?
                && logarithm.is_none()
            {
                logarithm = Some(match build::arguments_of(ctx, argument, F::Magnitude)? {
                    Some(&[inner]) => inner,
                    _ => argument,
                });
            } else {
                return Ok(None);
            }
        }
        let Some(argument) = logarithm else {
            return Ok(None);
        };
        let below = coefficient.denominator().clone();
        let common = multiple.gcd(&below, ctx.run())?;
        let (share, _) = below.divide_floor(&common, ctx.run())?;
        multiple = multiple.multiply(&share, ctx.run())?;
        parts.push((argument, coefficient));
    }
    let scale = verin_kernel::Rational::from_integer(multiple.clone());
    let (mut above, mut below) = (Vec::new(), Vec::new());
    for (argument, coefficient) in parts {
        let power = coefficient.multiply(&scale, ctx.run())?;
        let size = build::rational(ctx, &power.abs())?;
        let factor = ctx.power(argument, size)?;
        if power.signum() < 0 {
            below.push(factor);
        } else {
            above.push(factor);
        }
    }
    Ok(Some(Absorbed {
        above: build::multiply(ctx, &above)?,
        below: build::multiply(ctx, &below)?,
        multiple: ctx.integer(multiple)?,
    }))
}

/// `f = g(x) h(y)`, or `None`.
fn separate(solver: &Solver<'_, '_>, branch: &Branch<'_>) -> Result<Option<(Expr, Expr)>, Error> {
    let ctx = solver.ctx;
    let (x, y, f) = (branch.x(), branch.y(), branch.slope);
    let factored = build::rewritten(ctx, "factor", f)?;
    for form in [f, factored] {
        let (mut in_x, mut in_y, mut mixed) = (Vec::new(), Vec::new(), false);
        for factor in build::factors(ctx, form)? {
            if !build::mentions(ctx, factor, y)? {
                in_x.push(factor);
            } else if !build::mentions(ctx, factor, x)? {
                in_y.push(factor);
            } else {
                mixed = true;
            }
        }
        if !mixed {
            return Ok(Some((
                build::multiply(ctx, &in_x)?,
                build::multiply(ctx, &in_y)?,
            )));
        }
    }
    // f(x, b) f(a, y) = f(a, b) f(x, y) for any a, b.
    for (a, b) in [(1, 1), (2, 1), (1, 2), (3, 2)] {
        let at = [(x, build::integer(ctx, a)?), (y, build::integer(ctx, b)?)];
        let (Some(in_x), Some(in_y), Some(corner)) = (
            build::substitute(ctx, f, &at[1..])?,
            build::substitute(ctx, f, &at[..1])?,
            build::substitute(ctx, f, &at)?,
        ) else {
            continue;
        };
        if solver.services.is_zero(ctx, corner)? != Truth::False {
            continue;
        }
        let left = build::multiply(ctx, &[in_x, in_y])?;
        let right = build::multiply(ctx, &[corner, f])?;
        if solver.is_zero(build::subtract(ctx, left, right)?)? {
            return Ok(Some((build::divide(ctx, in_x, corner)?, in_y)));
        }
        return Ok(None);
    }
    Ok(None)
}

pub(super) fn separable(solver: &Solver<'_, '_>, branch: &Branch<'_>) -> Result<Found, Error> {
    let ctx = solver.ctx;
    let Some((in_x, in_y)) = separate(solver, branch)? else {
        return not_applicable();
    };
    let time = solver.services.integrate(ctx, in_x, branch.x())?;
    let y = branch.y();
    solve_by_quadrature(
        solver,
        branch.equation,
        &Change {
            w: y,
            rate: in_y,
            time,
            forward: y,
            backward: y,
        },
        Method::Separable,
    )
}
