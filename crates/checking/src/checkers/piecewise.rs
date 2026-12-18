//! Piecewise values at a point: the conditions are decided in order, and
//! the first that holds chooses its branch. A condition that cannot be
//! decided gives no value (never a guess); a condition with an undefined
//! side, or no condition holding, leaves the value undefined.

use verin_kernel::{BuiltinFunction, Error, Expr, NodeView, Truth};

use super::evaluate::{Evaluation, Evaluator};

/// What deciding the branches found.
pub(crate) enum Choice {
    /// The branch value at this position was chosen.
    Branch(usize),
    Undefined,
    /// A condition could not be decided (`Undecided` with boxes, which more
    /// precision may decide; `Unknown` exactly).
    Blocked(Evaluation),
}

impl Evaluator<'_, '_> {
    /// The branch chosen at this point.
    pub(crate) fn choose(&mut self, arguments: &[Expr]) -> Result<Choice, Error> {
        for (index, pair) in arguments.as_chunks::<2>().0.iter().enumerate() {
            if self.has_undefined_side(pair[1])? {
                return Ok(Choice::Undefined);
            }
            match self.truth(pair[1])? {
                Truth::True => return Ok(Choice::Branch(2 * index)),
                Truth::False => {}
                Truth::Unknown | Truth::UnknownWith(_) => {
                    return Ok(Choice::Blocked(match self.boxes_on() {
                        true => Evaluation::Undecided,
                        false => Evaluation::Unknown,
                    }));
                }
            }
        }
        Ok(Choice::Undefined)
    }

    /// The value of a piecewise value with these arguments.
    pub(crate) fn piecewise(&mut self, arguments: &[Expr]) -> Result<Evaluation, Error> {
        Ok(match self.choose(arguments)? {
            Choice::Branch(position) => self.value(arguments[position])?,
            Choice::Undefined => Evaluation::Undefined,
            Choice::Blocked(blocked) => blocked,
        })
    }

    /// Whether `condition` is undefined here: a relation with an undefined
    /// side, read through the connectives left to right (`c ∧ d` where `c`
    /// is false does not ask `d`; `c ∨ d` where `c` is true neither; nor
    /// `c ⇒ d` where `c` is false).
    fn has_undefined_side(&mut self, condition: Expr) -> Result<bool, Error> {
        let NodeView::Call {
            function,
            arguments,
        } = self.ctx.view(condition)?
        else {
            return Ok(false);
        };
        // The truth value of a part that ends the reading.
        let stops_at =
            if function == BuiltinFunction::And.id() || function == BuiltinFunction::Implies.id() {
                Some(Truth::False)
            } else if function == BuiltinFunction::Or.id() {
                Some(Truth::True)
            } else if function == BuiltinFunction::Not.id() {
                None
            } else {
                return self.relation_has_undefined_side(function, arguments);
            };
        let last = arguments.len().saturating_sub(1);
        for (index, &part) in arguments.iter().enumerate() {
            if self.has_undefined_side(part)? {
                return Ok(true);
            }
            let Some(stop) = stops_at else { continue };
            // `c ⇒ d` stops where `c` is false; only `c` is read for that.
            if index < last
                && (function != BuiltinFunction::Implies.id() || index == 0)
                && self.truth(part)? == stop
            {
                return Ok(false);
            }
        }
        Ok(false)
    }

    /// Whether a side of a relation (or other condition call) is undefined.
    fn relation_has_undefined_side(
        &mut self,
        function: verin_kernel::FunctionId,
        arguments: &[Expr],
    ) -> Result<bool, Error> {
        for &argument in arguments {
            if self.value(argument)? == Evaluation::Undefined {
                return Ok(true);
            }
            if function == BuiltinFunction::Element.id() {
                // The set is not a value.
                break;
            }
        }
        Ok(false)
    }
}
