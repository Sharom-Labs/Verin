//! Find a real rational square under a principal root without guessing its
//! sign. The algebra factorization is a proposal, not a certificate.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, ErrorKind, Expr, NodeView};

use crate::methods::Tools;
use crate::rewrite::{factor_slice, integer, power_parts, product, sign, small_integer};

struct Scan {
    left: u8,
    pole: bool,
    symbols: [Option<Expr>; 5],
}

// Bound the expanded support as well as the input tree: multiplying
// short sums can otherwise hide a large dense factorization problem.
const MAX_TERMS: u16 = 64;

fn laurent(
    ctx: &Ctx<'_>,
    expr: Expr,
    power: u64,
    monomial: bool,
    scan: &mut Scan,
) -> Result<Option<u16>, Error> {
    let Some(n) = scan.left.checked_sub(1) else {
        return Ok(None);
    };
    scan.left = n;
    match ctx.view(expr)? {
        NodeView::Integer(n) => Ok((n.bit_length() <= 32).then_some(1)),
        NodeView::Rational(q) => {
            Ok((q.numerator().bit_length().max(q.denominator().bit_length()) <= 32).then_some(1))
        }
        NodeView::Symbol(_) => {
            for symbol in &mut scan.symbols {
                if symbol.is_none() || *symbol == Some(expr) {
                    *symbol = Some(expr);
                    return Ok(Some(1));
                }
            }
            Ok(None)
        }
        NodeView::Call {
            function,
            arguments,
        } if (!monomial && function == B::Add.id()) || function == B::Multiply.id() => {
            let sum = function == B::Add.id();
            let mut terms = if sum { 0 } else { 1 };
            for &arg in arguments {
                let Some(n) = laurent(ctx, arg, power, monomial, scan)? else {
                    return Ok(None);
                };
                terms = if sum { terms + n } else { terms * n };
                if terms > MAX_TERMS {
                    return Ok(None);
                }
            }
            Ok(Some(terms))
        }
        NodeView::Call {
            function,
            arguments: [base, exponent],
        } if function == B::Power.id() => {
            let Some(n) = small_integer(ctx, *exponent)?
                .filter(|n| (1..=12 / power).contains(&n.unsigned_abs()))
            else {
                return Ok(None);
            };
            scan.pole |= n < 0;
            // Permit products of monomials under an integer power, not
            // large dense powers or inverses of arbitrary sums.
            laurent(ctx, *base, power * n.unsigned_abs(), true, scan)
        }
        _ => Ok(None),
    }
}

pub(super) fn recover(
    tools: &Tools<'_, '_>,
    base: Expr,
    half: Expr,
) -> Result<Option<Expr>, Error> {
    let ctx = tools.ctx;
    if !matches!(ctx.view(base)?, NodeView::Call { function, .. } if function == B::Add.id()) {
        return Ok(None);
    }
    let mut scan = Scan {
        left: 96,
        pole: false,
        symbols: [None; 5],
    };
    if laurent(ctx, base, 1, false, &mut scan)?.is_none() || !scan.pole {
        return Ok(None);
    }
    for symbol in scan.symbols.into_iter().flatten() {
        if !sign(ctx, symbol)?.real {
            return Ok(None);
        }
    }
    let factored = match super::super::rational::operation(tools, "factor", base) {
        Ok(e) => e,
        Err(e) if matches!(e.kind, ErrorKind::Undefined { .. }) => return Ok(None),
        Err(e) => return Err(e),
    };
    if factored == base {
        return Ok(None);
    }
    let (value, guards) = match ctx.view(factored)? {
        NodeView::Guarded { value, conditions } => (value, conditions),
        _ => (factored, &[][..]),
    };
    let mut root = Vec::new();
    for &factor in factor_slice(ctx, &value)? {
        match ctx.view(factor)? {
            NodeView::Integer(_) | NodeView::Rational(_) => {
                let scalar = ctx.power(factor, half)?;
                if !matches!(
                    ctx.view(scalar)?,
                    NodeView::Integer(_) | NodeView::Rational(_)
                ) {
                    return Ok(None);
                }
                root.push(scalar);
            }
            _ => {
                let (base, Some(exp)) = power_parts(ctx, factor)? else {
                    return Ok(None);
                };
                let Some(n) = small_integer(ctx, exp)?.filter(|n| *n != 0 && n % 2 == 0) else {
                    return Ok(None);
                };
                if !sign(ctx, base)?.real {
                    return Ok(None);
                }
                root.push(ctx.power(base, integer(ctx, n / 2)?)?);
            }
        }
    }
    let output = ctx.construct_builtin(B::Magnitude, &[product(ctx, &root)?])?;
    ctx.guarded(output, guards).map(Some)
}
