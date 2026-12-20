//! `rule.as_equation()`: what a rule would mean, as a condition.

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, SymbolOptions};

use super::parts;
use crate::functions::Functions;
use crate::substitute::{placeholders, replace_placeholders};
use crate::variable;

/// The conditional equation "for all placeholders, if `where` holds, then
/// pattern = replacement". It states what the rule would mean; it does not
/// assert that it is true.
///
/// Each placeholder becomes a fresh symbol in the placeholder's domain
/// (`Complexes` when it has none). A `matches=` restriction only narrows
/// where the rule fires, so the equation leaves it out: the statement is
/// for every value in the domain.
pub fn as_equation(ctx: &Ctx<'_>, rule: Expr) -> Result<Expr, Error> {
    let functions = Functions::of(ctx)?;
    let parts = parts(ctx, functions, rule)?;
    let mut symbols = vec![None; parts.arity as usize];
    for node in placeholders(ctx, functions, parts.pattern)? {
        let Some(placeholder) = variable::read(ctx, functions, node) else {
            continue;
        };
        if placeholder.minimum.is_some() {
            return Err(Error::new(
                verin_kernel::ErrorKind::InvalidArgument {
                    parameter: "rule".into(),
                },
                "a variable-length rule is not a single quantified equation",
            ));
        }
        let Some(index) = placeholder.slot(ctx) else {
            continue;
        };
        let Some(entry) = symbols.get_mut(index as usize) else {
            continue;
        };
        if entry.is_none() {
            // Fresh symbols are identified by their index, so the domain's
            // hash keeps placeholders with different domains apart.
            let domain_bits = placeholder
                .domain
                .map_or(0, |domain| ctx.content_hash(domain) as u32 & 0x00ff_ffff);
            let options = SymbolOptions {
                domain: placeholder.domain,
                ..SymbolOptions::default()
            };
            *entry = Some(ctx.fresh_symbol((domain_bits << 8) | index, options)?);
        }
    }
    let symbols: Vec<Expr> = symbols.into_iter().flatten().collect();
    let mut sides = [parts.pattern, parts.becomes, parts.condition];
    for side in &mut sides {
        *side = replace_placeholders(ctx, functions, *side, &mut |p| {
            Ok(variable::read(ctx, functions, p)
                .and_then(|p| p.slot(ctx))
                .and_then(|index| symbols.get(index as usize).copied()))
        })?;
    }
    let [pattern, becomes, condition] = sides;
    let mut statement = ctx.construct_builtin(BuiltinFunction::Equal, &[pattern, becomes])?;
    if condition != ctx.construct_builtin(BuiltinFunction::True, &[])? {
        statement = ctx.construct_builtin(BuiltinFunction::Implies, &[condition, statement])?;
    }
    if symbols.is_empty() {
        return Ok(statement);
    }
    let mut arguments = symbols;
    arguments.push(statement);
    ctx.construct_builtin(BuiltinFunction::ForAll, &arguments)
}
