//! Where the special functions have a value. Their derivative rules hold
//! on the analytic domain only; a value can exist at more points: an
//! endpoint of a cut (`polylog(1, order=s)` for `Re s > 1`), the origin of
//! a fractional power (`gamma_upper(0, s=a)` for `Re a > 0`), a real
//! amplitude of any size, or a nonreal Jacobi argument. A term without the
//! variable needs only its value, and a result that contains a value states
//! no more than that the value exists.

use verin_core_functions::decide;
use verin_kernel::{BuiltinFunction as B, Ctx, Error, ErrorKind, Expr, FactBits, Integer, Truth};

use super::{named::Named, parameterized_integrals::member};

fn integer(ctx: &Ctx<'_>, value: i64) -> Result<Expr, Error> {
    ctx.integer(Integer::from_i64(value))
}

fn equal(ctx: &Ctx<'_>, z: Expr, point: i64) -> Result<Expr, Error> {
    ctx.construct_builtin(B::Equal, &[z, integer(ctx, point)?])
}

fn real_part_above(ctx: &Ctx<'_>, z: Expr, bound: i64) -> Result<Expr, Error> {
    let function = ctx
        .registry()
        .function("real_part")
        .ok_or_else(|| Error::new(ErrorKind::Internal, "real_part is not registered"))?;
    let real = ctx.construct(function, &[z])?;
    ctx.construct_builtin(B::Greater, &[real, integer(ctx, bound)?])
}

/// The requirements of the value `f(args)`, for the functions with values
/// beyond the analytic domain of their derivative rule.
pub(super) fn conditions(
    ctx: &Ctx<'_>,
    f: Named,
    args: &[Expr],
    out: &mut Vec<Expr>,
) -> Result<(), Error> {
    let mut analytic = Vec::new();
    let beyond = match (f, args) {
        (
            Named::GeneralizedExponentialIntegral | Named::GammaLower | Named::GammaUpper,
            &[z, a],
        ) => {
            super::parameterized_integrals::conditions(ctx, f, z, a, &mut analytic)?;
            let bound = i64::from(f == Named::GeneralizedExponentialIntegral);
            vec![equal(ctx, z, 0)?, real_part_above(ctx, a, bound)?]
        }
        (Named::LogarithmicIntegral, &[u]) => {
            let from_pole = ctx.add(u, integer(ctx, -1)?)?;
            super::definedness::require_nonzero(ctx, from_pole, out)?;
            if !ctx.facts(u)?.bits.contains(FactBits::POSITIVE) {
                let cut = member(ctx, u, "NonpositiveReals")?;
                analytic.push(ctx.construct_builtin(B::Not, &[cut])?);
            }
            vec![equal(ctx, u, 0)?]
        }
        (Named::Polylog, &[z, s]) => {
            super::zeta_polylog::conditions(ctx, f, args, &mut analytic)?;
            vec![equal(ctx, z, 1)?, real_part_above(ctx, s, 1)?]
        }
        (Named::Lerch, &[z, s, a]) => {
            super::lambert_lerch::conditions(ctx, f, args, &mut analytic)?;
            vec![
                equal(ctx, z, 1)?,
                real_part_above(ctx, s, 1)?,
                real_part_above(ctx, a, 0)?,
            ]
        }
        (Named::BesselJ | Named::BesselI, &[x, nu]) => {
            super::bessel::conditions(ctx, f, args, &mut analytic)?;
            vec![equal(ctx, x, 0)?, real_part_above(ctx, nu, 0)?]
        }
        (Named::EllipticFirst | Named::EllipticSecond | Named::EllipticThird, _) => {
            super::elliptic::value_conditions(ctx, f, args, &mut analytic)?;
            let Some(real) = super::elliptic::real_conditions(ctx, f, args)? else {
                out.append(&mut analytic);
                return Ok(());
            };
            real
        }
        (Named::JacobiSn | Named::JacobiCn | Named::JacobiDn, _) => {
            super::jacobi_elliptic::conditions(ctx, args, &mut analytic)?;
            super::jacobi_elliptic::regular_conditions(ctx, args)?
        }
        _ => unreachable!("only the functions listed in `Walk::call`"),
    };
    either(ctx, analytic, beyond, out)
}

/// Requires all of `analytic` or all of `beyond`; only one of them where
/// the facts refute the other, and nothing open where they prove one.
fn either(
    ctx: &Ctx<'_>,
    analytic: Vec<Expr>,
    beyond: Vec<Expr>,
    out: &mut Vec<Expr>,
) -> Result<(), Error> {
    let mut open = Vec::new();
    let mut refuted = false;
    for condition in analytic {
        match decide(ctx, condition)? {
            Truth::True => out.push(condition),
            truth => {
                refuted |= truth == Truth::False;
                open.push(condition);
            }
        }
    }
    if open.is_empty() {
        return Ok(());
    }
    let mut rest = Vec::new();
    for condition in beyond {
        match decide(ctx, condition)? {
            Truth::True => {}
            Truth::False => {
                out.append(&mut open);
                return Ok(());
            }
            _ => rest.push(condition),
        }
    }
    if refuted || rest.is_empty() {
        out.append(&mut rest);
        return Ok(());
    }
    let all = |parts: &[Expr]| match parts {
        [only] => Ok(*only),
        _ => ctx.construct_builtin(B::And, parts),
    };
    out.push(ctx.construct_builtin(B::Or, &[all(&open)?, all(&rest)?])?);
    Ok(())
}
