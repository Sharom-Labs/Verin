//! A generator's label is data, never a free symbol. Code must rebuild
//! its scope even when a symbol in the caller has exactly the same name.
use crate::{Form, write_text};
use verin_kernel::{Ctx, Error, Expr, FunctionId, NodeView};

pub(crate) fn write(
    ctx: &Ctx<'_>,
    out: &mut String,
    f: FunctionId,
    args: &[Expr],
    code: bool,
) -> Result<bool, Error> {
    let Some(desc) = ctx.registry().function_descriptor(f) else {
        return Ok(false);
    };
    // Symbolic matrix operators use the public notation, not the internal
    // names of the registered calls. Keep products in their original order.
    let form = if code { Form::Code } else { Form::OneLine };
    match (desc.name.as_str(), args) {
        ("matrix", rows) if code => {
            out.push_str("Matrix([");
            for (i, &row) in rows.iter().enumerate() {
                if i != 0 {
                    out.push_str(", ")
                }
                if let NodeView::Call { arguments, .. } = ctx.view(row)? {
                    out.push('[');
                    for (column, &item) in arguments.iter().enumerate() {
                        if column != 0 {
                            out.push_str(", ")
                        }
                        write_text(ctx, item, form, out)?;
                    }
                    out.push(']');
                }
            }
            out.push_str("])");
            return Ok(true);
        }
        ("linear_solve", [a, b]) if code => {
            write_text(ctx, *a, form, out)?;
            out.push_str(".linear_solve(");
            write_text(ctx, *b, form, out)?;
            out.push(')');
            return Ok(true);
        }
        ("matrix_exp", [a]) => {
            out.push_str("exp(");
            write_text(ctx, *a, form, out)?;
            out.push(')');
            return Ok(true);
        }
        (op @ ("matrix_add" | "matrix_multiply" | "matrix_power"), [a, b]) => {
            out.push('(');
            write_text(ctx, *a, form, out)?;
            out.push_str(match op {
                "matrix_add" => " + ",
                "matrix_multiply" if code => " * ",
                "matrix_multiply" => "·",
                _ if code => "**",
                _ => "^",
            });
            write_text(ctx, *b, form, out)?;
            out.push(')');
            return Ok(true);
        }
        (op @ ("trace" | "determinant" | "transpose" | "inverse"), [a]) if code => {
            write_text(ctx, *a, form, out)?;
            out.push('.');
            out.push_str(op);
            out.push_str("()");
            if matches!(op, "inverse" | "determinant") {
                out.push_str(".evaluate()")
            }
            return Ok(true);
        }
        ("entry", [a, i, j]) if code => {
            write_text(ctx, *a, form, out)?;
            out.push('[');
            write_text(ctx, *i, Form::OneLine, out)?;
            out.push_str(", ");
            write_text(ctx, *j, Form::OneLine, out)?;
            out.push(']');
            return Ok(true);
        }
        _ => {}
    }
    let (r, cs) = match (desc.name.as_str(), args) {
        ("PolynomialRing", a) => (a, None),
        ("Indeterminate" | "ring_element", [r, cs @ ..]) => {
            let NodeView::Call {
                function,
                arguments,
            } = ctx.view(*r)?
            else {
                return Ok(false);
            };
            if Some(function) != ctx.registry().function("PolynomialRing") {
                return Ok(false);
            }
            (arguments, Some(cs))
        }
        _ => return Ok(false),
    };
    let [domain, chars] = r else { return Ok(false) };
    let Some(name) = read_label(ctx, *chars)? else {
        return Ok(false);
    };
    let mut ring = format!("PolynomialRing({name:?}, coefficient_domain=");
    write_text(ctx, *domain, form, &mut ring)?;
    ring.push(')');
    let Some(cs) = cs else {
        out.push_str(&ring);
        if code {
            out.push_str("[0]")
        }
        return Ok(true);
    };
    let x = if code { format!("{ring}[1]") } else { name };
    if cs.is_empty() {
        out.push_str(&x);
        return Ok(true);
    }
    if code || cs.len() > 1 {
        out.push('(')
    }
    let mut first = true;
    for (i, &c) in cs.iter().enumerate().rev() {
        let n = match ctx.view(c)? {
            NodeView::Integer(n) => n.to_i64(),
            _ => None,
        };
        if n == Some(0) && cs.len() > 1 {
            continue;
        }
        if !first {
            out.push_str(" + ")
        }
        first = false;
        if i == 0 || n != Some(1) {
            if code && cs.len() == 1 {
                out.push_str(&ring);
                out.push_str("[0](")
            }
            let mut coefficient = String::new();
            write_text(ctx, c, form, &mut coefficient)?;
            let parens = coefficient.contains(" + ") || coefficient.contains(" - ");
            if parens {
                out.push('(')
            }
            out.push_str(&coefficient);
            if parens {
                out.push(')')
            }
            if code && cs.len() == 1 {
                out.push(')')
            }
            if i > 0 {
                out.push(if code { '*' } else { '·' })
            }
        }
        if i > 0 {
            out.push_str(&x)
        }
        if i > 1 {
            out.push_str(if code { "**" } else { "^" });
            out.push_str(&i.to_string())
        }
    }
    if code || cs.len() > 1 {
        out.push(')')
    }
    Ok(true)
}

/// The generator's stored name. It is data, not a symbol in the workspace.
pub(crate) fn read_label(
    ctx: &Ctx<'_>,
    chars: verin_kernel::Expr,
) -> Result<Option<String>, Error> {
    let NodeView::Call { arguments, .. } = ctx.view(chars)? else {
        return Ok(None);
    };
    let mut name = String::new();
    for &c in arguments {
        let NodeView::Integer(n) = ctx.view(c)? else {
            return Ok(None);
        };
        let Some(c) = n
            .to_i64()
            .and_then(|n| u32::try_from(n).ok())
            .and_then(char::from_u32)
        else {
            return Ok(None);
        };
        name.push(c)
    }
    Ok(Some(name))
}
