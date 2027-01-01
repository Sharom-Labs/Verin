//! Names in the code form: plain Python names where possible, otherwise
//! `Symbol("x", decorations=Decorations(over="hat"))`.

use verin_kernel::{
    BuiltinFunction, Ctx, Decorations, Error, ErrorKind, Expr, FunctionDescriptor, FunctionId,
    NodeView,
};

use crate::names::mark_name;
use crate::numbers::write_unsigned;

const KEYWORDS: [&str; 35] = [
    "False", "None", "True", "and", "as", "assert", "async", "await", "break", "class", "continue",
    "def", "del", "elif", "else", "except", "finally", "for", "from", "global", "if", "import",
    "in", "is", "lambda", "nonlocal", "not", "or", "pass", "raise", "return", "try", "while",
    "with", "yield",
];

/// A name Python reads as a plain identifier (ASCII only, to stay readable).
pub(super) fn is_python_name(name: &str) -> bool {
    let mut chars = name.chars();
    matches!(chars.next(), Some(c) if c.is_ascii_alphabetic() || c == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
        && !KEYWORDS.contains(&name)
}

/// Registered names and Python helpers emitted by the code printer must
/// stay available even when a workspace symbol has the same spelling.
pub(super) fn bare_symbol(ctx: &Ctx<'_>, name: &str, decorations: &Decorations) -> bool {
    decorations.is_empty()
        && is_python_name(name)
        && !matches!(
            name,
            "ComplexInterval"
                | "Condition"
                | "Decorations"
                | "Expression"
                | "Float"
                | "Function"
                | "Integer"
                | "Matrix"
                | "Operator"
                | "Piecewise"
                | "Rational"
                | "Rule"
                | "SequencePatternVariable"
                | "Slot"
                | "Symbol"
                | "Tuple"
                | "__import__"
                | "arctan"
                | "bytes"
                | "pattern_variables"
                | "special"
                | "units"
        )
        && ctx.registry().function(name).is_none()
        && ctx.registry().operation(name).is_none()
}

/// A named function is stored as a symbol with a function-space domain.
pub(super) fn function_domain(
    ctx: &Ctx<'_>,
    domain: Option<Expr>,
) -> Result<Option<(Expr, Option<Expr>)>, Error> {
    let Some(domain) = domain else {
        return Ok(None);
    };
    match ctx.view(domain)? {
        NodeView::Call {
            function,
            arguments: [codomain, arity],
        } if Some(function) == ctx.registry().function("Functions") => Ok(Some((
            *codomain,
            matches!(ctx.view(*arity)?, NodeView::Integer(_)).then_some(*arity),
        ))),
        _ => Ok(None),
    }
}

pub(super) fn descriptor<'w>(
    ctx: &Ctx<'w>,
    id: FunctionId,
) -> Result<&'w FunctionDescriptor, Error> {
    ctx.registry().function_descriptor(id).ok_or_else(|| {
        Error::new(
            ErrorKind::Internal,
            "a node names a function that is not registered; please report this bug",
        )
    })
}

pub(super) fn write_function(ctx: &Ctx<'_>, id: FunctionId, out: &mut String) -> Result<(), Error> {
    if id == BuiltinFunction::NegativeInfinity.id() {
        out.push_str("-infinity");
        return Ok(());
    }
    let descriptor = descriptor(ctx, id)?;
    write_constructor("Function", &descriptor.name, &descriptor.decorations, out);
    Ok(())
}

/// `x`, or `Symbol("x", decorations=...)` when the name alone won't do.
fn write_constructor(kind: &str, name: &str, decorations: &Decorations, out: &mut String) {
    if decorations.is_empty() && is_python_name(name) {
        out.push_str(name);
        return;
    }
    out.push_str(kind);
    out.push('(');
    write_string(name, out);
    if !decorations.is_empty() {
        out.push_str(", decorations=");
        write_decorations(decorations, out);
    }
    out.push(')');
}

pub(super) fn write_decorations(decorations: &Decorations, out: &mut String) {
    out.push_str("Decorations(");
    let mut first = true;
    let mut field = |out: &mut String, name: &str| {
        if !first {
            out.push_str(", ");
        }
        first = false;
        out.push_str(name);
        out.push('=');
    };
    for (name, marks) in [("over", &decorations.over), ("under", &decorations.under)] {
        match marks.as_slice() {
            [] => {}
            [only] => {
                field(out, name);
                write_string(mark_name(*only), out);
            }
            several => {
                field(out, name);
                out.push('(');
                for (index, mark) in several.iter().enumerate() {
                    if index > 0 {
                        out.push_str(", ");
                    }
                    write_string(mark_name(*mark), out);
                }
                out.push(')');
            }
        }
    }
    for (name, text) in [
        ("left_superscript", &decorations.left_superscript),
        ("left_subscript", &decorations.left_subscript),
    ] {
        if let Some(text) = text {
            field(out, name);
            write_string(text, out);
        }
    }
    if decorations.primes > 0 {
        field(out, "primes");
        write_unsigned(out, u64::from(decorations.primes));
    }
    out.push(')');
}

/// A double-quoted Python string literal.
pub(crate) fn write_string(text: &str, out: &mut String) {
    out.push('"');
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            c if c.is_control() => {
                out.push_str("\\u");
                let code = c as u32;
                for shift in [12, 8, 4, 0] {
                    let digit = (code >> shift) & 0xF;
                    out.push(char::from_digit(digit, 16).unwrap_or('0'));
                }
            }
            c => out.push(c),
        }
    }
    out.push('"');
}
