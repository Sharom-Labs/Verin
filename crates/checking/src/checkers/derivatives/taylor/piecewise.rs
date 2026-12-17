//! Jets of piecewise values: the branch chosen at the point, when it is
//! chosen on a whole neighborhood. A condition that mentions the variable
//! must be decided away from its boundary: its sides differ at the point
//! (so, being continuous, they differ nearby), and along a complex
//! variable an order or membership that holds is a boundary (it holds on
//! the real line only). Otherwise the point is skipped: there the
//! derivative of the value need not be the chosen branch's.

use std::collections::HashSet;

use cedar_kernel::{BuiltinFunction, Error, Expr, NodeView, Truth};

use super::{Jet, Taylor};
use crate::checkers::compare::{Agreement, agreement};
use crate::checkers::evaluate::{Evaluation, Evaluator};
use crate::checkers::piecewise::Choice;

impl Taylor {
    pub(super) fn piecewise(
        &mut self,
        evaluator: &mut Evaluator<'_, '_>,
        arguments: &[Expr],
    ) -> Result<Jet, Error> {
        let position = match evaluator.choose(arguments)? {
            Choice::Branch(position) => position,
            Choice::Undefined => return Ok(self.filled(Evaluation::Undefined)),
            Choice::Blocked(blocked) => return Ok(self.filled(blocked)),
        };
        for pair in arguments[..=position + 1].as_chunks::<2>().0.iter() {
            if !self.stable(evaluator, pair[1])? {
                return Ok(self.filled(Evaluation::Unknown));
            }
        }
        self.jet(evaluator, arguments[position])
    }

    /// Whether `condition` keeps its truth on a neighborhood of the point
    /// along the variable (sufficient conditions only).
    fn stable(&self, evaluator: &mut Evaluator<'_, '_>, condition: Expr) -> Result<bool, Error> {
        if !mentions(evaluator, condition, self.variable)? {
            return Ok(true);
        }
        let NodeView::Call {
            function,
            arguments,
        } = evaluator.ctx.view(condition)?
        else {
            return Ok(false);
        };
        let is = |b: BuiltinFunction| function == b.id();
        if is(BuiltinFunction::And)
            || is(BuiltinFunction::Or)
            || is(BuiltinFunction::Not)
            || is(BuiltinFunction::Implies)
        {
            for &argument in arguments {
                if !self.stable(evaluator, argument)? {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        let relation = [
            BuiltinFunction::Equal,
            BuiltinFunction::NotEqual,
            BuiltinFunction::Less,
            BuiltinFunction::LessOrEqual,
            BuiltinFunction::Greater,
            BuiltinFunction::GreaterOrEqual,
        ]
        .iter()
        .any(|b| b.id() == function);
        if !relation || arguments.len() != 2 {
            return Ok(false);
        }
        let ordered = !is(BuiltinFunction::Equal) && !is(BuiltinFunction::NotEqual);
        if ordered && !self.real && evaluator.truth(condition)? == Truth::True {
            return Ok(false);
        }
        let (left, right) = (
            evaluator.value(arguments[0])?,
            evaluator.value(arguments[1])?,
        );
        if !left.is_value() || !right.is_value() {
            return Ok(false);
        }
        let (precision, run) = (evaluator.precision(), evaluator.ctx.run());
        Ok(agreement(&left, &right, precision, run)? == Agreement::Different)
    }
}

/// Whether the variable (a symbol, or a call taken as a variable) occurs
/// in `e`.
fn mentions(evaluator: &Evaluator<'_, '_>, e: Expr, variable: Expr) -> Result<bool, Error> {
    let mut pending = vec![e];
    let mut seen = HashSet::new();
    while let Some(node) = pending.pop() {
        if node == variable {
            return Ok(true);
        }
        if !seen.insert(node) {
            continue;
        }
        match evaluator.ctx.view(node)? {
            NodeView::Call { arguments, .. } => pending.extend_from_slice(arguments),
            NodeView::Apply { head, arguments } => {
                pending.push(head);
                pending.extend_from_slice(arguments);
            }
            NodeView::Guarded { value, conditions } => {
                pending.push(value);
                pending.extend_from_slice(conditions);
            }
            NodeView::Lambda { body, .. } => pending.push(body),
            NodeView::Pending(_) => return Ok(true),
            _ => {}
        }
    }
    Ok(false)
}
