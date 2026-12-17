//! Piecewise values at a point: the conditions are decided in order, and
//! the first that holds chooses its branch. A condition that cannot be
//! decided gives no value (never a guess); a condition with an undefined
//! side, or no condition holding, leaves the value undefined.

use cedar_kernel::{BuiltinFunction, Error, Expr, NodeView, Truth};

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
                Truth::Unknown => {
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

    /// Whether a side of a relation in `condition` (through the
    /// connectives) is undefined here: the condition is then undefined,
    /// not false.
    fn has_undefined_side(&mut self, condition: Expr) -> Result<bool, Error> {
        let NodeView::Call {
            function,
            arguments,
        } = self.ctx.view(condition)?
        else {
            return Ok(false);
        };
        let connective = [
            BuiltinFunction::And,
            BuiltinFunction::Or,
            BuiltinFunction::Not,
            BuiltinFunction::Implies,
        ]
        .iter()
        .any(|b| b.id() == function);
        for &argument in arguments {
            let undefined = if connective {
                self.has_undefined_side(argument)?
            } else {
                self.value(argument)? == Evaluation::Undefined
            };
            if undefined {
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
