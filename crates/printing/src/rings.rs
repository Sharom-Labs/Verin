//! A generator's label is data, never a free symbol. Code must rebuild
//! its scope even when a symbol in the caller has exactly the same name.
use crate::code::name::write_string;
use verin_kernel::{Ctx, Error, Expr, FunctionId, NodeView};

/// Where an operand stands, so its printer knows when to parenthesize it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Place {
    /// Between delimiters: never parenthesized.
    Item,
    /// Left and right of `+`.
    LeftTerm,
    RightTerm,
    /// Left and right of a product sign.
    LeftFactor,
    RightFactor,
    /// Under an exponent, or before a method call.
    Base,
    Exponent,
}

/// The printer an operand goes back to. Operands share its binder names,
/// fresh-symbol numbers, and treatment of holds; a printer started afresh
/// on an operand would lose the names of the enclosing binders.
pub(crate) trait Operands {
    fn text(&mut self) -> &mut String;
    fn operand(&mut self, e: Expr, place: Place) -> Result<(), Error>;
}

/// An operand's text on its own, for forms that repeat or inspect it.
fn separately(printer: &mut impl Operands, e: Expr, place: Place) -> Result<String, Error> {
    let start = printer.text().len();
    printer.operand(e, place)?;
    Ok(printer.text().split_off(start))
}

/// `PolynomialRing("x", coefficient_domain=`.
fn ring_start(labels: &[String]) -> String {
    let mut ring = String::from("PolynomialRing(");
    for label in labels {
        write_string(label, &mut ring);
        ring.push_str(", ");
    }
    ring.push_str("coefficient_domain=");
    ring
}

pub(crate) fn write(
    ctx: &Ctx<'_>,
    out: &mut impl Operands,
    f: FunctionId,
    args: &[Expr],
    code: bool,
) -> Result<bool, Error> {
    let Some(desc) = ctx.registry().function_descriptor(f) else {
        return Ok(false);
    };
    // Symbolic matrix operators use the public notation, not the internal
    // names of the registered calls. Keep products in their original order.
    match (desc.name.as_str(), args) {
        ("ring_partial", [ring, value, indices]) => {
            let place = if code { Place::Base } else { Place::Item };
            out.operand(*value, place)?;
            if code && let NodeView::Call { arguments, .. } = ctx.view(*indices)? {
                out.text().push_str("({");
                for (j, &index) in arguments.iter().enumerate() {
                    let NodeView::Integer(i) = ctx.view(index)? else {
                        return Ok(false);
                    };
                    let Some(i) = i.to_i64() else {
                        return Ok(false);
                    };
                    if j > 0 {
                        out.text().push_str(", ");
                    }
                    out.operand(*ring, Place::Item)?;
                    // The ring code selects item 0; select the generator instead.
                    let text = out.text();
                    if text.ends_with("[0]") {
                        text.truncate(text.len() - 3);
                    }
                    out.text().push_str(&format!("[{}]: 0", i + 1));
                }
                out.text().push_str("})");
            }
            return Ok(true);
        }
        ("matrix_in_ring", [domain, body]) => {
            if code {
                out.text().push_str("Matrix(");
            }
            out.operand(*body, Place::Item)?;
            out.text().push_str(if code { ", entry_domain=" } else { " over " });
            out.operand(*domain, Place::Item)?;
            if code {
                out.text().push(')');
            }
            return Ok(true);
        }
        ("symmetric_matrix", rows) if code => {
            // Rebuild the stored triangle, not a different dense expression.
            out.text().push_str("Expression.parse(\"symmetric_matrix\")(");
            for (i, &row) in rows.iter().enumerate() {
                if i > 0 {
                    out.text().push_str(", ");
                }
                if let NodeView::Call { arguments, .. } = ctx.view(row)? {
                    out.text().push_str("Expression.parse(\"tuple\")(");
                    for (column, &item) in arguments.iter().enumerate() {
                        if column != 0 {
                            out.text().push_str(", ");
                        }
                        out.operand(item, Place::Item)?;
                    }
                    out.text().push(')');
                }
            }
            out.text().push(')');
            return Ok(true);
        }
        ("matrix", rows) if code => {
            out.text().push_str("Matrix([");
            for (i, &row) in rows.iter().enumerate() {
                if i != 0 {
                    out.text().push_str(", ")
                }
                if let NodeView::Call { arguments, .. } = ctx.view(row)? {
                    out.text().push('[');
                    for (column, &item) in arguments.iter().enumerate() {
                        if column != 0 {
                            out.text().push_str(", ")
                        }
                        out.operand(item, Place::Item)?;
                    }
                    out.text().push(']');
                }
            }
            out.text().push_str("])");
            return Ok(true);
        }
        ("linear_solve", [a, b]) if code => {
            out.operand(*a, Place::Base)?;
            out.text().push_str(".linear_solve(");
            out.operand(*b, Place::Item)?;
            out.text().push(')');
            return Ok(true);
        }
        ("matrix_exp", [a]) => {
            out.text().push_str("exp(");
            out.operand(*a, Place::Item)?;
            out.text().push(')');
            return Ok(true);
        }
        (op @ ("matrix_add" | "matrix_multiply" | "matrix_power"), [a, b]) => {
            out.text().push('(');
            let (left, sign, right) = match op {
                "matrix_add" => (Place::LeftTerm, " + ", Place::RightTerm),
                "matrix_multiply" => (
                    Place::LeftFactor,
                    if code { " * " } else { "·" },
                    Place::RightFactor,
                ),
                _ => (
                    Place::Base,
                    if code { "**" } else { "^" },
                    Place::Exponent,
                ),
            };
            out.operand(*a, left)?;
            out.text().push_str(sign);
            out.operand(*b, right)?;
            out.text().push(')');
            return Ok(true);
        }
        (op @ ("trace" | "determinant" | "transpose" | "inverse"), [a]) if code => {
            out.operand(*a, Place::Base)?;
            out.text().push('.');
            out.text().push_str(if op == "determinant" { "det" } else { op });
            out.text().push_str("()");
            if matches!(op, "inverse" | "determinant") {
                out.text().push_str(".evaluate()")
            }
            return Ok(true);
        }
        ("entry", [a, i, j]) if code => {
            out.operand(*a, Place::Base)?;
            out.text().push('[');
            index(ctx, out, *i)?;
            out.text().push_str(", ");
            index(ctx, out, *j)?;
            out.text().push(']');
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
    let mut ring = ring_start(&labels);
    ring.push_str(&separately(out, *domain, Place::Item)?);
    ring.push(')');
    let Some(cs) = cs else {
        out.text().push_str(&ring);
        if code {
            out.text().push_str("[0]")
        }
        return Ok(true);
    };
    let x = if code {
        format!("{ring}[1]")
    } else {
        name.to_owned()
    };
    if cs.is_empty() {
        out.text().push_str(&x);
        return Ok(true);
    }
    if code || cs.len() > 1 {
        out.text().push('(')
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
            out.text().push_str(" + ")
        }
        first = false;
        if i == 0 || n != Some(1) {
            if code && cs.len() == 1 {
                out.text().push_str(&ring);
                out.text().push_str("[0](")
            }
            let coefficient = separately(out, c, Place::Item)?;
            let parens = coefficient.contains(" + ") || coefficient.contains(" - ");
            if parens {
                out.text().push('(')
            }
            out.text().push_str(&coefficient);
            if parens {
                out.text().push(')')
            }
            if code && cs.len() == 1 {
                out.text().push(')')
            }
            if i > 0 {
                out.text().push(if code { '*' } else { '·' })
            }
        }
        if i > 0 {
            out.text().push_str(&x)
        }
        if i > 1 {
            out.text().push_str(if code { "**" } else { "^" });
            out.text().push_str(&i.to_string())
        }
    }
    if code || cs.len() > 1 {
        out.text().push(')')
    }
    Ok(true)
}

/// A matrix index: a plain number where it is one.
fn index(ctx: &Ctx<'_>, out: &mut impl Operands, e: Expr) -> Result<(), Error> {
    if let NodeView::Integer(value) = ctx.view(e)? {
        crate::numbers::write_integer(out.text(), value, false);
        return Ok(());
    }
    out.operand(e, Place::Item)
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
    out: &mut impl Operands,
    head: &str,
    terms: Option<&[Expr]>,
    domain: Expr,
    labels: &[String],
    code: bool,
) -> Result<bool, Error> {
    let mut ring = ring_start(labels);
    ring.push_str(&separately(out, domain, Place::Item)?);
    ring.push(')');
    let Some(terms) = terms else {
        out.text().push_str(&ring);
        if code {
            out.text().push_str("[0]");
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
        out.text().push_str(&generator(i));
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
            let mut coefficient = separately(out, *c, Place::Item)?;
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
        out.text().push('(');
    }
    out.text().push_str(&printed.join(" + "));
    if code || printed.len() > 1 {
        out.text().push(')');
    }
    Ok(true)
}
