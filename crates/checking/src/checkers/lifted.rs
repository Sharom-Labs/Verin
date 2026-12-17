//! The `substitute_back` checker of `lift_repeated`: substituting the
//! definitions back into the reduced expression must give the input node
//! exactly. An exact, cheap check, written independently of the code that
//! lifts (one memoized rebuild through construction).

use std::collections::HashMap;

use cedar_kernel::{BuiltinFunction, Ctx, Error, EvidenceLevel, Expr, NodeView, Value};

use super::Checks;
use super::polynomial::refuted_exactly;
use crate::certificate::LIFTED_DEFINITIONS;

/// The checker's name, as the declarations spell it.
pub const SUBSTITUTE_BACK: &str = "substitute_back";

pub(crate) const CHECKS: Checks = Checks {
    operations: &[("lift_repeated", SUBSTITUTE_BACK, Some(check_lift_repeated))],
    certificates: &[(
        LIFTED_DEFINITIONS,
        Some(|ctx, c| check_lifted_payload(ctx, &c.payload)),
    )],
};

/// `lift_repeated(expression) = [reduced, s1, v1, ...]`.
pub(crate) fn check_lift_repeated(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    let ([Value::Expr(input)], Value::List(items)) = (inputs, output) else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let mut parts = Vec::with_capacity(items.len() + 1);
    parts.push(*input);
    for item in items {
        let Value::Expr(e) = item else {
            return Ok(EvidenceLevel::Unsupported);
        };
        parts.push(*e);
    }
    check_lifted_payload(ctx, &parts)
}

/// A `lifted_definitions` payload: `[input, reduced, s1, v1, s2, v2, ...]`.
pub(crate) fn check_lifted_payload(
    ctx: &Ctx<'_>,
    payload: &[Expr],
) -> Result<EvidenceLevel, Error> {
    let [input, reduced, definitions @ ..] = payload else {
        return Ok(EvidenceLevel::Failed);
    };
    if definitions.len() % 2 != 0 {
        return Ok(EvidenceLevel::Failed);
    }
    let mut values: HashMap<Expr, Expr> = HashMap::new();
    for &[symbol, value] in definitions.as_chunks::<2>().0 {
        let NodeView::Symbol(id) = ctx.view(symbol)? else {
            return Ok(EvidenceLevel::Failed);
        };
        if ctx.symbol_definition(id)?.fresh.is_none() || values.contains_key(&symbol) {
            return Ok(EvidenceLevel::Failed);
        }
        // Only earlier symbols are known here, so a value using a later
        // one keeps it and cannot give the input back.
        let expanded = Back::new(&values).run(ctx, value)?;
        values.insert(symbol, expanded);
    }
    if Back::new(&values).run(ctx, *reduced)? == *input {
        Ok(EvidenceLevel::CedarProved)
    } else {
        let claim = ctx.construct_builtin(BuiltinFunction::Tuple, payload)?;
        Err(refuted_exactly(claim, "lifted definitions"))
    }
}

struct Back<'v> {
    values: &'v HashMap<Expr, Expr>,
    memo: HashMap<Expr, Expr>,
}

impl<'v> Back<'v> {
    fn new(values: &'v HashMap<Expr, Expr>) -> Back<'v> {
        Back {
            values,
            memo: HashMap::new(),
        }
    }

    fn run(&mut self, ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
        if let Some(&value) = self.values.get(&e) {
            return Ok(value);
        }
        if let Some(&done) = self.memo.get(&e) {
            return Ok(done);
        }
        let result = match ctx.view(e)? {
            NodeView::Call {
                function,
                arguments,
            } => {
                let new = self.all(ctx, arguments)?;
                if new == arguments {
                    e
                } else {
                    ctx.construct(function, &new)?
                }
            }
            NodeView::Apply { head, arguments } => {
                let new_head = self.run(ctx, head)?;
                let new = self.all(ctx, arguments)?;
                if new_head == head && new == arguments {
                    e
                } else {
                    ctx.apply(new_head, &new)?
                }
            }
            NodeView::Guarded { value, conditions } => {
                let new_value = self.run(ctx, value)?;
                let new = self.all(ctx, conditions)?;
                if new_value == value && new == conditions {
                    e
                } else {
                    ctx.guarded(new_value, &new)?
                }
            }
            _ => e,
        };
        self.memo.insert(e, result);
        Ok(result)
    }

    fn all(&mut self, ctx: &Ctx<'_>, parts: &[Expr]) -> Result<Vec<Expr>, Error> {
        parts.iter().map(|&part| self.run(ctx, part)).collect()
    }
}
