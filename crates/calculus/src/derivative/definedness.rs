//! Definedness a derivative would lose. Differentiating drops every term
//! of a sum that does not mention the variable; where such a term is
//! undefined (`log(y)` at `y = 0`, `1/h` at `h = 0`), the input is too, so
//! the result keeps that requirement as a guard, as construction does when
//! it cancels (`x/x` is `1  (x ≠ 0)`).
//!
//! The requirements read off a term's syntax: `b ≠ 0` for a power with a
//! negative exponent, `u ≠ 0` for `log(u)` and `phase(u)`, `cos(u) ≠ 0` for `tan(u)`, and
//! the guards of guarded parts; omitted where the facts prove them. A power
//! whose exponent's sign is unknown adds nothing (`0^w` is defined for
//! some `w`), so such a result may be defined at a few points where the
//! input is not.
//!
//! A requirement the result states itself (it still contains `1/h`) is not
//! repeated as a guard.

use cedar_kernel::{BuiltinFunction, Ctx, Error, Expr, FactBits, Integer, NodeView};

use crate::handles::HandleMap;

/// Requirements collected over one call: each node is read once.
#[derive(Default)]
pub(crate) struct Definedness {
    /// Visited nodes (the value is unused).
    visited: HandleMap<Expr, ()>,
    /// The requirements found, in the order found, without repeats.
    requirements: Vec<Expr>,
    seen: HandleMap<Expr, ()>,
}

impl Definedness {
    /// Adds the requirements of `e` (a dropped term).
    pub(crate) fn add_term(&mut self, ctx: &Ctx<'_>, e: Expr) -> Result<(), Error> {
        let mut found = Vec::new();
        collect(ctx, e, &mut self.visited, &mut found)?;
        for requirement in found {
            if self.seen.insert(requirement, ()).is_none() {
                self.requirements.push(requirement);
            }
        }
        Ok(())
    }

    /// Adds `conditions` as they are (guards of the input).
    pub(crate) fn add_conditions(&mut self, conditions: &[Expr]) {
        for &condition in conditions {
            if self.seen.insert(condition, ()).is_none() {
                self.requirements.push(condition);
            }
        }
    }

    /// The requirements the results do not already state, to attach as
    /// guards.
    pub(crate) fn guards_for(self, ctx: &Ctx<'_>, results: &[Expr]) -> Result<Vec<Expr>, Error> {
        if self.requirements.is_empty() {
            return Ok(Vec::new());
        }
        let mut stated = Vec::new();
        let mut visited = HandleMap::default();
        for &result in results {
            collect(ctx, result, &mut visited, &mut stated)?;
        }
        let stated: HandleMap<Expr, ()> = stated.into_iter().map(|c| (c, ())).collect();
        Ok(self
            .requirements
            .into_iter()
            .filter(|requirement| !stated.contains_key(requirement))
            .collect())
    }
}

/// Appends the requirements of every node under `e` not yet visited.
fn collect(
    ctx: &Ctx<'_>,
    e: Expr,
    visited: &mut HandleMap<Expr, ()>,
    found: &mut Vec<Expr>,
) -> Result<(), Error> {
    let mut pending = vec![e];
    while let Some(node) = pending.pop() {
        let view = ctx.view(node)?;
        let arguments = match view {
            NodeView::Call { arguments, .. } if !arguments.is_empty() => arguments,
            NodeView::Guarded { value, conditions } => {
                if visited.insert(node, ()).is_none() {
                    found.extend_from_slice(conditions);
                    pending.push(value);
                }
                continue;
            }
            _ => continue,
        };
        if visited.insert(node, ()).is_some() {
            continue;
        }
        ctx.check()?;
        let NodeView::Call { function, .. } = view else {
            continue;
        };
        if function == BuiltinFunction::Power.id() {
            let exponent = ctx.facts(arguments[1])?.bits;
            if exponent.contains(FactBits::NEGATIVE) {
                require_nonzero(ctx, arguments[0], found)?;
            }
        } else if function == BuiltinFunction::Log.id()
            || super::complex_parts::Component::of(ctx, function)
                == Some(super::complex_parts::Component::Phase)
        {
            require_nonzero(ctx, arguments[0], found)?;
        } else if function == BuiltinFunction::Tan.id() {
            let cosine = ctx.construct_builtin(BuiltinFunction::Cos, arguments)?;
            require_nonzero(ctx, cosine, found)?;
        }
        pending.extend_from_slice(arguments);
    }
    Ok(())
}

/// `x ≠ 0`, unless the facts prove it.
fn require_nonzero(ctx: &Ctx<'_>, x: Expr, found: &mut Vec<Expr>) -> Result<(), Error> {
    let bits = ctx.facts(x)?.bits;
    let nonzero = FactBits::NONZERO | FactBits::POSITIVE | FactBits::NEGATIVE;
    if bits.0 & nonzero != 0 {
        return Ok(());
    }
    let zero = ctx.integer(Integer::ZERO)?;
    found.push(ctx.construct_builtin(BuiltinFunction::NotEqual, &[x, zero])?);
    Ok(())
}
