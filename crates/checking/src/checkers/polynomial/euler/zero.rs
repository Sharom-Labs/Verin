//! A guarded zero retains the original domain when its guards are precisely
//! the nonzero tests of the inverted subexpressions, and all other operations
//! are total. In that case no Laurent-polynomial domain factoring is needed.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, NodeView};

use super::{
    Coordinates, Gaussian, Input, MAX_DEPTH, MAX_NODES, Side, euler, finite_symbol, reading,
};

/// `None` means the syntactic domain proof could not be used. Leave it to the
/// general checker, which also handles equivalent but nonidentical guards.
pub(super) fn shortcut(ctx: &Ctx<'_>, input: Expr, output: Expr) -> Result<Option<bool>, Error> {
    let (value, _) = super::split(ctx, output)?;
    if !matches!(ctx.view(value)?, NodeView::Integer(n) if n.is_zero()) {
        return Ok(None);
    }
    let mut bases = Vec::new();
    let mut remaining = MAX_NODES;
    if !denominators(ctx, input, &mut bases, &mut remaining, 0)? {
        return Ok(None);
    }
    let guards = bases
        .into_iter()
        .map(|base| ctx.construct_builtin(B::NotEqual, &[base, value]))
        .collect::<Result<Vec<_>, _>>()?;
    if output != ctx.guarded(value, &guards)? {
        return Ok(None);
    }
    let mut coordinates = Coordinates::new(ctx);
    coordinates.composite_angles = true;
    let Some(left) = coordinates.lower(ctx, Input::Expr(input), 0)? else {
        return Ok(None);
    };
    if !coordinates.waves {
        return Ok(None);
    }
    let right = Side::Value(super::Term::Constant(Gaussian::from_i64(0)));
    let width = 3 * (coordinates.symbols.len() + 1);
    let d = Gaussian::from_i64(coordinates.denominator);
    match euler::agrees(width, &d, &left, &right, ctx.run()) {
        Ok(answer) => Ok(Some(answer)),
        Err(verin_arithmetic::ArithmeticError::Interrupted(i)) => Err(i.into()),
        Err(_) => Ok(None),
    }
}

fn denominators(
    ctx: &Ctx<'_>,
    e: Expr,
    bases: &mut Vec<Expr>,
    left: &mut usize,
    depth: usize,
) -> Result<bool, Error> {
    if *left == 0 || depth >= MAX_DEPTH {
        return Ok(false);
    }
    *left -= 1;
    match ctx.view(e)? {
        NodeView::Integer(_) | NodeView::Rational(_) => Ok(true),
        NodeView::Symbol(_) => finite_symbol(ctx, e),
        NodeView::Call {
            function,
            arguments,
        } => {
            let args = if function == B::Power.id() {
                if reading::is_imaginary_unit(ctx, arguments)? {
                    return Ok(true);
                }
                let Some(n) = reading::integer_exponent(ctx, arguments)?.filter(|&n| n != 0) else {
                    return Ok(false);
                };
                let [base, _] = arguments else {
                    return Ok(false);
                };
                if n < 0 && !bases.contains(base) {
                    bases.push(*base);
                }
                std::slice::from_ref(base)
            } else if [B::Add, B::Multiply, B::Exp, B::Sin, B::Cos]
                .iter()
                .any(|f| f.id() == function)
            {
                arguments
            } else {
                return Ok(false);
            };
            for &arg in args {
                if !denominators(ctx, arg, bases, left, depth + 1)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        _ => Ok(false),
    }
}
