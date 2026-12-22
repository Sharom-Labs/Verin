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
        ("ring_partial", [ring, value, indices]) => {
            write_text(ctx, *value, form, out)?;
            if code && let NodeView::Call { arguments, .. } = ctx.view(*indices)? {
                out.push_str("({");
                for (j, &index) in arguments.iter().enumerate() {
                    let NodeView::Integer(i) = ctx.view(index)? else {
                        return Ok(false);
                    };
                    let Some(i) = i.to_i64() else {
                        return Ok(false);
                    };
                    if j > 0 {
                        out.push_str(", ");
                    }
                    write_text(ctx, *ring, form, out)?;
                    // The ring code selects item 0; select the generator instead.
                    if out.ends_with("[0]") {
                        out.truncate(out.len() - 3);
                    }
                    out.push_str(&format!("[{}]: 0", i + 1));
                }
                out.push_str("})");
            }
            return Ok(true);
        }
        ("matrix_in_ring", [domain, body]) => {
            if code {
                out.push_str("Matrix(");
            }
            write_text(ctx, *body, form, out)?;
            out.push_str(if code { ", entry_domain=" } else { " over " });
            write_text(ctx, *domain, form, out)?;
            if code {
                out.push(')');
            }
            return Ok(true);
        }
        ("symmetric_matrix", rows) if code => {
            // Rebuild the stored triangle, not a different dense expression.
            out.push_str("Expression.parse(\"symmetric_matrix\")(");
            for (i, &row) in rows.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                if let NodeView::Call { arguments, .. } = ctx.view(row)? {
                    out.push_str("Expression.parse(\"tuple\")(");
                    for (column, &item) in arguments.iter().enumerate() {
                        if column != 0 {
                            out.push_str(", ");
                        }
                        write_text(ctx, item, form, out)?;
                    }
                    out.push(')');
                }
            }
            out.push(')');
            return Ok(true);
        }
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
            out.push_str(if op == "determinant" { "det" } else { op });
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
    let Some(labels) = read_labels(ctx, *chars)? else {
        return Ok(false);
    };
    if labels.len() > 1 {
        return write_several(ctx, out, desc.name.as_str(), cs, *domain, &labels, code);
    }
    let [name] = labels.as_slice() else {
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
    let x = if code {
        format!("{ring}[1]")
    } else {
        name.to_owned()
    };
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

/// The original one-variable encoding stores one tuple of characters; a
/// several-variable ring stores a tuple of these labels in written order.
pub(crate) fn read_labels(ctx: &Ctx<'_>, value: Expr) -> Result<Option<Vec<String>>, Error> {
    if let Some(name) = read_label(ctx, value)? {
        return Ok(Some(vec![name]));
    }
    let NodeView::Call { arguments, .. } = ctx.view(value)? else {
        return Ok(None);
    };
    let mut result = Vec::new();
    for &arg in arguments {
        let Some(label) = read_label(ctx, arg)? else {
            return Ok(None);
        };
        result.push(label);
    }
    Ok(Some(result))
}

fn write_several(
    ctx: &Ctx<'_>,
    out: &mut String,
    head: &str,
    terms: Option<&[Expr]>,
    domain: Expr,
    labels: &[String],
    code: bool,
) -> Result<bool, Error> {
    let form = if code { Form::Code } else { Form::OneLine };
    let names = labels
        .iter()
        .map(|s| format!("{s:?}"))
        .collect::<Vec<_>>()
        .join(", ");
    let mut ring = format!("PolynomialRing({names}, coefficient_domain=");
    write_text(ctx, domain, form, &mut ring)?;
    ring.push(')');
    let Some(terms) = terms else {
        out.push_str(&ring);
        if code {
            out.push_str("[0]");
        }
        return Ok(true);
    };
    let generator = |i: usize| {
        if code {
            format!("{ring}[{}]", i + 1)
        } else {
            labels[i].clone()
        }
    };
    let natural = |v: Expr| -> Result<Option<usize>, Error> {
        Ok(match ctx.view(v)? {
            NodeView::Integer(n) => n.to_i64().and_then(|n| usize::try_from(n).ok()),
            _ => None,
        })
    };
    if head == "Indeterminate" {
        let [index] = terms else {
            return Ok(false);
        };
        let Some(i) = natural(*index)?.filter(|&i| i < labels.len()) else {
            return Ok(false);
        };
        out.push_str(&generator(i));
        return Ok(true);
    }
    let mut printed = Vec::new();
    for &term in terms.iter().rev() {
        let NodeView::Call {
            arguments: [c, powers @ ..],
            ..
        } = ctx.view(term)?
        else {
            return Ok(false);
        };
        if powers.len() != labels.len() {
            return Ok(false);
        }
        let mut factors = Vec::new();
        for (i, &v) in powers.iter().enumerate() {
            let Some(n) = natural(v)? else {
                return Ok(false);
            };
            if n > 0 {
                let mut x = generator(i);
                if n > 1 {
                    x.push_str(if code { "**" } else { "^" });
                    x.push_str(&n.to_string());
                }
                factors.push(x);
            }
        }
        if factors.is_empty() || natural(*c)? != Some(1) {
            let mut coefficient = String::new();
            write_text(ctx, *c, form, &mut coefficient)?;
            if factors.is_empty() && code {
                coefficient = format!("{ring}[0]({coefficient})");
            } else if !factors.is_empty()
                && (coefficient.contains(" + ") || coefficient.contains(" - "))
            {
                coefficient = format!("({coefficient})");
            }
            factors.insert(0, coefficient);
        }
        printed.push(factors.join(if code { "*" } else { "·" }));
    }
    if code || printed.len() > 1 {
        out.push('(');
    }
    out.push_str(&printed.join(" + "));
    if code || printed.len() > 1 {
        out.push(')');
    }
    Ok(true)
}
