//! First pass: find the generators and the root order of each base.

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, FactBits, IdMap, IdSet, NodeView};

use super::{Exponent, Key, Mode, exponent};
use crate::error::not_polynomial;

/// Each generator key with the least common multiple of the root orders
/// it appears with (1 for plain generators), and whether every number
/// outside the generators is an integer.
pub(super) fn collect(
    ctx: &Ctx<'_>,
    expressions: &[Expr],
    mode: Mode,
) -> Result<(IdMap<Key, u32>, bool), Error> {
    let mut roots: IdMap<Key, u32> = IdMap::default();
    let mut seen: IdSet<Expr> = IdSet::default();
    let mut pending: Vec<Expr> = expressions.to_vec();
    let mut integral = true;
    while let Some(e) = pending.pop() {
        let view = ctx.view(e)?;
        if matches!(view, NodeView::Rational(_)) {
            integral = false;
            continue;
        }
        if matches!(view, NodeView::Integer(_)) || !seen.insert(e) {
            continue;
        }
        ctx.check()?;
        match view {
            NodeView::Call {
                function,
                arguments,
            } if function == BuiltinFunction::Add.id()
                || function == BuiltinFunction::Multiply.id() =>
            {
                pending.extend_from_slice(arguments);
            }
            NodeView::Call {
                function,
                arguments: &[base, power],
            } if function == BuiltinFunction::Power.id() => {
                visit_power(ctx, e, base, power, mode, &mut roots, &mut pending)?;
            }
            _ => insert(ctx, &mut roots, (e, false), 1)?,
        }
    }
    Ok((roots, integral))
}

fn visit_power(
    ctx: &Ctx<'_>,
    whole: Expr,
    base: Expr,
    power: Expr,
    mode: Mode,
    roots: &mut IdMap<Key, u32>,
    pending: &mut Vec<Expr>,
) -> Result<(), Error> {
    match exponent(ctx, power)? {
        Exponent::Natural(_) => pending.push(base),
        Exponent::NegativeInteger(_) => match mode {
            Mode::Polynomial => insert(ctx, roots, (base, true), 1)?,
            Mode::Fraction => pending.push(base),
            Mode::Strict | Mode::NumericRoots => return Err(negative_power()),
        },
        Exponent::Root {
            denominator,
            negative,
            ..
        } => {
            let order = u32::try_from(denominator).map_err(|_| too_large())?;
            match (negative, mode) {
                (false, _) | (true, Mode::Fraction) => insert(ctx, roots, (base, false), order)?,
                (true, Mode::Polynomial) => insert(ctx, roots, (base, true), order)?,
                (true, Mode::NumericRoots) if nonzero_rational(ctx, base)? => {
                    insert(ctx, roots, (base, true), order)?;
                }
                (true, Mode::Strict | Mode::NumericRoots) => return Err(negative_power()),
            }
        }
        Exponent::Other => insert(ctx, roots, (whole, false), 1)?,
    }
    Ok(())
}

fn nonzero_rational(ctx: &Ctx<'_>, base: Expr) -> Result<bool, Error> {
    Ok(match ctx.view(base)? {
        NodeView::Integer(n) => !n.is_zero(),
        NodeView::Rational(q) => !q.is_zero(),
        _ => false,
    })
}

fn negative_power() -> Error {
    not_polynomial(
        "gcd",
        "an argument has a negative power (it is a rational function)",
    )
}

fn insert(ctx: &Ctx<'_>, roots: &mut IdMap<Key, u32>, key: Key, order: u32) -> Result<(), Error> {
    let facts = ctx.facts(key.0)?;
    if !facts.is_finite_scalar() {
        return Err(if !facts.bits.contains(FactBits::SCALAR) {
            not_polynomial(
                "this operation",
                "a part is not a scalar (polynomial algebra here is commutative)",
            )
        } else {
            // A symbol in `ExtendedReals`, a value with an infinity inside,
            // or one whose set proves nothing finite.
            not_polynomial(
                "this operation",
                "a part may be infinite, and ring laws fail there (∞ - ∞ has no value)",
            )
        });
    }
    let entry = roots.entry(key).or_insert(1);
    let gcd = verin_number_theory::gcd_u64(u64::from(*entry), u64::from(order));
    let lcm = u64::from(*entry) / gcd * u64::from(order);
    *entry = u32::try_from(lcm).map_err(|_| too_large())?;
    Ok(())
}

fn too_large() -> Error {
    crate::error::from_polynomial(verin_polynomials::PolynomialError::ExponentOverflow)
}
