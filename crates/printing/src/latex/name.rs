//! Names in LaTeX: `\alpha`, `x_{1}`, `\hat{x}`, `{}^{14}_{6}C`, `\sin`.

use verin_kernel::{
    Ctx, Decorations, Error, ErrorKind, FunctionDescriptor, FunctionId, Mark, SymbolId,
};

use crate::names::greek_latex;
use crate::numbers::write_unsigned;

/// Functions LaTeX has operator commands for.
const OPERATOR_NAMES: [&str; 17] = [
    "sin", "cos", "tan", "cot", "sec", "csc", "arcsin", "arccos", "arctan", "sinh", "cosh", "tanh",
    "exp", "log", "ln", "det", "gcd",
];

pub(super) fn write_symbol(ctx: &Ctx<'_>, id: SymbolId, out: &mut String) -> Result<(), Error> {
    let definition = ctx.symbol_definition(id)?;
    if let Some(origin) = definition.fresh {
        out.push_str("\\_");
        write_unsigned(out, u64::from(origin.local_index));
        return Ok(());
    }
    write_name(definition.name, definition.decorations, false, out);
    Ok(())
}

pub(crate) fn descriptor<'w>(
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
    write_head(ctx, descriptor(ctx, id)?, out)
}

pub(super) fn write_head(
    ctx: &Ctx<'_>,
    descriptor: &FunctionDescriptor,
    out: &mut String,
) -> Result<(), Error> {
    if let Some(latex) = super::notation::head(&descriptor.name) {
        if descriptor.decorations.is_empty() {
            out.push_str(latex);
        } else {
            write_name(&descriptor.name, &descriptor.decorations, true, out);
        }
        return Ok(());
    }
    extension_head(ctx, descriptor, out)
}

#[cold]
fn extension_head(
    ctx: &Ctx<'_>,
    descriptor: &FunctionDescriptor,
    out: &mut String,
) -> Result<(), Error> {
    if ctx
        .registry()
        .property_key(super::REQUIRE_SPELLING)
        .is_some()
    {
        return Err(Error::new(
            ErrorKind::Internal,
            format!(
                "no LaTeX spelling for bundled head {:?}; please report this bug",
                descriptor.name
            ),
        ));
    }
    write_name(&descriptor.name, &descriptor.decorations, true, out);
    Ok(())
}

pub(super) fn write_name(name: &str, decorations: &Decorations, function: bool, out: &mut String) {
    if decorations.left_superscript.is_some() || decorations.left_subscript.is_some() {
        out.push_str("{}");
        if let Some(text) = &decorations.left_superscript {
            out.push_str("^{");
            write_text(text, out);
            out.push('}');
        }
        if let Some(text) = &decorations.left_subscript {
            out.push_str("_{");
            write_text(text, out);
            out.push('}');
        }
    }
    let (base, sub) = match name.split_once('_') {
        Some((base, sub)) if !base.is_empty() && !sub.is_empty() => (base, Some(sub)),
        _ => (name, None),
    };
    let opened = open_marks(decorations, out);
    write_base(base, function, out);
    (0..opened).for_each(|_| out.push('}'));
    for _ in 0..decorations.primes {
        out.push('\'');
    }
    if let Some(sub) = sub {
        out.push_str("_{");
        if let Some(command) = greek_latex(sub) {
            out.push_str(command);
        } else {
            write_text(sub, out);
        }
        out.push('}');
    }
}

/// Opens the accent commands, outermost first; returns how many to close.
fn open_marks(decorations: &Decorations, out: &mut String) -> usize {
    for &mark in decorations.under.iter().rev() {
        if mark == Mark::Line {
            out.push_str("\\underline{");
        } else {
            out.push_str("\\underset{");
            out.push_str(accent(mark));
            out.push_str("{}}{");
        }
    }
    for &mark in decorations.over.iter().rev() {
        out.push_str(accent(mark));
        out.push('{');
    }
    decorations.over.len() + decorations.under.len()
}

fn accent(mark: Mark) -> &'static str {
    match mark {
        Mark::Hat => "\\hat",
        Mark::Bar => "\\bar",
        Mark::Tilde => "\\tilde",
        Mark::Dot => "\\dot",
        Mark::DoubleDot => "\\ddot",
        Mark::Arrow => "\\vec",
        Mark::Check => "\\check",
        Mark::Breve => "\\breve",
        Mark::Ring => "\\mathring",
        Mark::Line => "\\overline",
    }
}

fn write_base(base: &str, function: bool, out: &mut String) {
    if let Some(command) = greek_latex(base) {
        out.push_str(command);
    } else if function && OPERATOR_NAMES.contains(&base) {
        out.push('\\');
        out.push_str(base);
    } else if base.chars().nth(1).is_none() {
        write_escaped(base, out);
    } else {
        out.push_str(if function {
            "\\operatorname{"
        } else {
            "\\mathit{"
        });
        write_escaped(base, out);
        out.push('}');
    }
}

/// Script text: digits as they are, anything longer in upright type.
fn write_text(text: &str, out: &mut String) {
    if text.chars().all(|c| c.is_ascii_digit()) || text.chars().nth(1).is_none() {
        write_escaped(text, out);
    } else {
        out.push_str("\\mathrm{");
        write_escaped(text, out);
        out.push('}');
    }
}

fn write_escaped(text: &str, out: &mut String) {
    for c in text.chars() {
        match c {
            '_' | '#' | '$' | '%' | '&' | '{' | '}' => {
                out.push('\\');
                out.push(c);
            }
            '<' => out.push_str(r"\lt{}"),
            '>' => out.push_str(r"\gt{}"),
            ' ' => out.push_str(r"\ "),
            '\n' => out.push_str(r"\mathtt{\backslash n}"),
            '\r' => out.push_str(r"\mathtt{\backslash r}"),
            '\t' => out.push_str(r"\mathtt{\backslash t}"),
            c if c.is_control() || matches!(c, '\u{2028}' | '\u{2029}') => {
                use std::fmt::Write;
                // Names are math text, not Markdown block boundaries or
                // literal HTML. Keep unusual whitespace visible in LaTeX.
                write!(out, r"\mathtt{{\backslash u{:04x}}}", u32::from(c))
                    .expect("writing to a String cannot fail");
            }
            '~' => out.push_str("\\textasciitilde{}"),
            '^' => out.push_str("\\textasciicircum{}"),
            '\\' => out.push_str("\\textbackslash{}"),
            c => out.push(c),
        }
    }
}
