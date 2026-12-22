//! Dispatch, factor observation, and solves shared by matrix decompositions.

use verin_kernel::{
    Ctx, Decorations, Error, ErrorKind, Expr, FunctionDescriptor, FunctionProperties, NodeView,
    RegistrationError, RegistryBuilder, Value,
};

use super::{from_rational, invalid, matrix_argument, not_square, rational_matrix, spectral};
use crate::exact::{
    rational::RationalMatrix,
    triangular::{self, LuPivot},
};
use crate::matrix::{split_guards, with_guards};

const LU: &str = "lu_decomposition";
const PLUQ: &str = "pluq_decomposition";
const LDL: &str = "ldl_decomposition";
const PLDL: &str = "pldl_decomposition";

pub(crate) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    for (name, arity) in [(LU, 3), (PLUQ, 4), (LDL, 2), (PLDL, 3)] {
        builder.function(FunctionDescriptor {
            name: name.into(),
            decorations: Decorations::default(),
            arity: Some(arity),
            properties: FunctionProperties::default(),
            construct: None,
            facts: None,
        })?;
    }
    builder.operation("decomposition", decompose)?;
    builder.operation("decomposition.factor", factor)?;
    builder.operation("decomposition.solve", solve)
}

fn decompose(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let [matrix, Value::Text(kind), over, pivoting] = args else {
        return Err(invalid("kind", "choose a matrix decomposition kind"));
    };
    if matches!(kind.as_str(), "eigen" | "jordan") {
        if !matches!(pivoting, Value::Nothing) {
            return Err(invalid(
                "pivoting",
                "this decomposition does not use pivoting",
            ));
        }
        return spectral::decompose(ctx, matrix, over, kind == "jordan");
    }
    if !matches!(over, Value::Nothing) {
        return Err(invalid("over", "this decomposition does not use over"));
    }
    let pivoting = match pivoting {
        Value::Nothing => None,
        Value::Text(choice) => Some(choice.as_str()),
        _ => return Err(invalid("pivoting", "expected a pivot strategy")),
    };
    let (dense, guards) = matrix_argument(ctx, "decomposition", args, 0)?;
    let a = rational_matrix(ctx, &dense)?
        .ok_or_else(|| invalid("matrix", "expected exact rational entries"))?;
    match kind.as_str() {
        "lu" => {
            let pivot = match pivoting {
                None | Some("partial") => LuPivot::Partial,
                Some("none") => LuPivot::None,
                Some("full") => LuPivot::Full,
                Some("rook") => LuPivot::Rook,
                _ => return Err(invalid("pivoting", "LU uses none, partial, full, or rook")),
            };
            let lu = triangular::lu(a, pivot, ctx.run())?;
            if let Some(q) = lu.q {
                publish(ctx, PLUQ, &[lu.p, lu.l, lu.u, q], &guards)
            } else {
                publish(ctx, LU, &[lu.p, lu.l, lu.u], &guards)
            }
        }
        "ldl" => {
            let pivot = match pivoting {
                None | Some("none") => false,
                Some("full") => true,
                _ => {
                    return Err(invalid(
                        "pivoting",
                        "LDL uses none or full symmetric pivoting",
                    ));
                }
            };
            if !dense.is_square() {
                return Err(not_square("LDL", &dense));
            }
            let ldl = triangular::ldl(a, pivot, ctx.run())?;
            if let Some(p) = ldl.p {
                publish(ctx, PLDL, &[p, ldl.l, ldl.d], &guards)
            } else {
                publish(ctx, LDL, &[ldl.l, ldl.d], &guards)
            }
        }
        _ => Err(invalid("kind", "use eigen, jordan, lu, or ldl")),
    }
}

fn internal(message: &str) -> Error {
    Error::new(ErrorKind::Internal, message)
}

fn publish(
    ctx: &Ctx<'_>,
    head: &str,
    factors: &[RationalMatrix],
    guards: &[Expr],
) -> Result<Value, Error> {
    let factors = factors
        .iter()
        .map(|m| from_rational(ctx, m))
        .collect::<Result<Vec<_>, _>>()?;
    let function = ctx
        .registry()
        .function(head)
        .ok_or_else(|| internal("missing decomposition result constructor"))?;
    Ok(Value::Expr(with_guards(
        ctx,
        ctx.construct(function, &factors)?,
        guards,
    )?))
}

fn parts<'a>(ctx: &Ctx<'a>, args: &[Value]) -> Result<(&'a str, &'a [Expr], Vec<Expr>), Error> {
    let bad = || invalid("decomposition", "expected a matrix decomposition");
    let Some(Value::Expr(value)) = args.first() else {
        return Err(bad());
    };
    let (value, guards) = split_guards(ctx, ctx.force(*value)?)?;
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(value)?
    else {
        return Err(bad());
    };
    let head = ctx
        .registry()
        .function_descriptor(function)
        .ok_or_else(bad)?;
    Ok((&head.name, arguments, guards))
}

fn factor(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let (head, factors, guards) = parts(ctx, args)?;
    let Some(Value::Text(letter)) = args.get(1) else {
        return Err(invalid("factor", "expected a factor letter"));
    };
    let letters: &[&str] = match head {
        "eigen_decomposition" => &["V", "D"],
        "jordan_decomposition" => &["P", "J"],
        LU => &["P", "L", "U"],
        PLUQ => &["P", "L", "U", "Q"],
        LDL => &["L", "D"],
        PLDL => &["P", "L", "D"],
        _ => return Err(invalid("decomposition", "expected a matrix decomposition")),
    };
    let index = letters
        .iter()
        .position(|name| *name == letter)
        .ok_or_else(|| {
            invalid(
                "factor",
                format!("this decomposition has no {letter} factor"),
            )
        })?;
    let result = factors
        .get(index)
        .ok_or_else(|| internal("missing decomposition factor"))?;
    Ok(Value::Expr(with_guards(ctx, *result, &guards)?))
}

fn solve(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let (head, factors, guards) = parts(ctx, args)?;
    let Some(Value::Expr(b)) = args.get(1) else {
        return Err(invalid("right_side", "expected a right-side matrix"));
    };
    let solve = |a, b| call_matrix(ctx, "linear_solve", &[a, b]);
    let multiply = |a, b| call_matrix(ctx, "matrix_multiply", &[a, b]);
    let transpose = |a| call_matrix(ctx, "transpose", &[a]);
    let x = match (head, factors) {
        ("eigen_decomposition" | "jordan_decomposition", &[p, j]) => {
            multiply(p, solve(j, solve(p, *b)?)?)?
        }
        (LU | PLUQ, [p, l, u, rest @ ..]) => {
            let x = solve(*u, solve(*l, multiply(transpose(*p)?, *b)?)?)?;
            match rest {
                [q] => multiply(transpose(*q)?, x)?,
                _ => x,
            }
        }
        (LDL, &[l, d]) => solve(transpose(l)?, solve(d, solve(l, *b)?)?)?,
        (PLDL, &[p, l, d]) => {
            let y = multiply(transpose(p)?, *b)?;
            multiply(p, solve(transpose(l)?, solve(d, solve(l, y)?)?)?)?
        }
        _ => return Err(invalid("decomposition", "expected a matrix decomposition")),
    };
    Ok(Value::Expr(with_guards(ctx, x, &guards)?))
}

fn call_matrix(ctx: &Ctx<'_>, name: &str, args: &[Expr]) -> Result<Expr, Error> {
    let op = ctx
        .operation(name)
        .ok_or_else(|| internal("missing matrix operation"))?;
    match ctx.call(
        op,
        &args.iter().map(|&e| Value::Expr(e)).collect::<Vec<_>>(),
    )? {
        Value::Expr(e) => Ok(e),
        _ => Err(internal("expected a matrix result")),
    }
}
