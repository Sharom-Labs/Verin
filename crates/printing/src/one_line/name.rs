//! Names in the one-line form: Greek letters, subscripts, combining marks,
//! left scripts, and primes.

use verin_kernel::{BuiltinFunction, Ctx, Decorations, Error, ErrorKind, FunctionId, SymbolId};

use crate::names::{
    combining_above, combining_below, greek_letter, split_subscript, standard_character, subscript,
    superscript,
};
use crate::numbers::write_unsigned;

pub(super) fn write_symbol(
    ctx: &Ctx<'_>,
    id: SymbolId,
    scope: &crate::bound::Scope<'_>,
    out: &mut String,
) -> Result<(), Error> {
    let definition = ctx.symbol_definition(id)?;
    if let Some(origin) = definition.fresh {
        // Fresh symbols have no name: they print by the index their
        // operation asked for.
        out.push('_');
        write_unsigned(out, scope.fresh_number(ctx, id, origin.local_index)?);
        write_marks(definition.decorations, out);
        return Ok(());
    }
    write_name(definition.name, definition.decorations, out);
    Ok(())
}

#[inline(never)]
pub(crate) fn write_function(ctx: &Ctx<'_>, id: FunctionId, out: &mut String) -> Result<(), Error> {
    // `-∞` is one atom, printed as the negation it reads back as.
    if id == BuiltinFunction::NegativeInfinity.id() {
        out.push_str("-∞");
        return Ok(());
    }
    let descriptor = ctx.registry().function_descriptor(id).ok_or_else(|| {
        Error::new(
            ErrorKind::Internal,
            "a node names a function that is not registered; please report this bug",
        )
    })?;
    if descriptor.decorations.is_empty()
        && let Some((character, _)) = standard_character(&descriptor.name)
    {
        out.push(character);
        return Ok(());
    }
    if descriptor.decorations.is_empty() {
        write_function_name(&descriptor.name, out);
    } else {
        write_name(&descriptor.name, &descriptor.decorations, out);
    }
    Ok(())
}

/// An undecorated function's name: as a symbol's, except that a name of
/// words joined by an underscore (`real_part`) prints as written; `f_1`
/// still prints `f₁`. Out of line, so symbols' path stays as it was.
#[inline(never)]
fn write_function_name(name: &str, out: &mut String) {
    let (base, sub) = split_subscript(name);
    match sub {
        Some(sub) if sub.len() > 1 && sub.bytes().all(|byte| byte.is_ascii_alphabetic()) => {
            out.push_str(name);
        }
        _ => {
            write_base(base, out);
            if let Some(sub) = sub {
                write_mapped(sub, subscript, out);
            }
        }
    }
}

/// `¹⁴₆C`, `x̂₁`, `α′`.
pub(super) fn write_name(name: &str, decorations: &Decorations, out: &mut String) {
    if decorations.is_empty() {
        write_plain(name, out);
        return;
    }
    if let Some(text) = &decorations.left_superscript {
        write_mapped(text, superscript, out);
    }
    if let Some(text) = &decorations.left_subscript {
        write_mapped(text, subscript, out);
    }
    let (base, sub) = split_subscript(name);
    write_base(base, out);
    write_marks(decorations, out);
    if let Some(sub) = sub {
        write_mapped(sub, subscript, out);
    }
}

fn write_plain(name: &str, out: &mut String) {
    let (base, sub) = split_subscript(name);
    write_base(base, out);
    if let Some(sub) = sub {
        write_mapped(sub, subscript, out);
    }
}

fn write_base(base: &str, out: &mut String) {
    match greek_letter(base) {
        Some(letter) => out.push(letter),
        None => out.push_str(base),
    }
}

fn write_marks(decorations: &Decorations, out: &mut String) {
    for &mark in &decorations.over {
        out.push(combining_above(mark));
    }
    for &mark in &decorations.under {
        out.push(combining_below(mark));
    }
    match decorations.primes {
        0 => {}
        2 => out.push('″'),
        3 => out.push('‴'),
        4 => out.push('⁗'),
        n => (0..n).for_each(|_| out.push('′')),
    }
}

/// Maps every character, or writes the text unchanged if one has no form.
fn write_mapped(text: &str, map: fn(char) -> Option<char>, out: &mut String) {
    if text.chars().all(|c| map(c).is_some()) {
        out.extend(text.chars().filter_map(map));
    } else {
        out.push_str(text);
    }
}
