//! The explicit evaluator, unlike normal construction, has no eager
//! 10,000-bit folding cutoff. It still polls the enclosing run.

use crate::{exact, factorial};
use verin_kernel::{BuiltinFunction as B, Ctx, Error, ErrorKind, Expr, NodeKind, NodeView};

/// Finish a residual exact call after its children have been evaluated.
pub fn evaluate_exact_call(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(e)?
    else {
        return Ok(e);
    };
    if function == B::Add.id() || function == B::Multiply.id() {
        // Do not multiply a prefix of a symbolic or non-scalar expression.
        for &arg in arguments {
            if !matches!(ctx.node_kind(arg)?, NodeKind::Integer | NodeKind::Rational) {
                return Ok(e);
            }
        }
        let mut numbers = arguments.iter().map(|&arg| exact::number(ctx, arg));
        let Some(first) = numbers.next().transpose()?.flatten() else {
            return Ok(e);
        };
        let addition = function == B::Add.id();
        let mut value = first;
        for other in numbers {
            ctx.check()?;
            let other = other?.expect("exact operands were checked above");
            value = if addition {
                value.add(&other, ctx.run())?
            } else {
                value.multiply(&other, ctx.run())?
            };
        }
        return exact::leaf(ctx, value);
    }
    if function == B::Power.id()
        && let [base, exponent] = arguments
        && let NodeView::Integer(exponent) = ctx.view(*exponent)?
        && let Some(base) = exact::number(ctx, *base)?
    {
        let index = exponent.to_i64().ok_or_else(too_large)?;
        if base.numerator().is_zero() && index < 0 {
            return Err(Error::new(
                ErrorKind::Undefined { condition: None },
                "zero cannot be raised to a negative power",
            ));
        }
        let operand_bits = base
            .numerator()
            .bit_length()
            .max(base.denominator().bit_length());
        check_addressable(
            u128::from(operand_bits.saturating_sub(1)) * u128::from(index.unsigned_abs()),
        )?;
        return exact::leaf(ctx, base.power(index, ctx.run())?);
    }
    if factorial::is_factorial(ctx, function)
        && let [arg] = arguments
        && let NodeView::Integer(n) = ctx.view(*arg)?
        && !n.is_negative()
    {
        let n = n.to_i64().ok_or_else(too_large)?;
        let half = (n / 2) as u64;
        // Each of the last half of the factors is at least n/2.
        check_addressable(u128::from(half) * u128::from(half.checked_ilog2().unwrap_or(0)))?;
        return ctx.integer(factorial::product(ctx, 2, n)?);
    }
    Ok(e)
}

fn check_addressable(lower_bits: u128) -> Result<(), Error> {
    if lower_bits >= (isize::MAX as u128) * 8 {
        Err(too_large())
    } else {
        Ok(())
    }
}

fn too_large() -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: "expression".into(),
        },
        "this exact value is too large to materialize; keep the compact expression",
    )
}
