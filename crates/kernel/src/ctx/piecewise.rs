//! Rebuild ordered piecewise branches without visiting dead values.

use crate::{BuiltinFunction as F, Ctx, Error, ErrorKind, Expr, Integer, NodeView};

impl Ctx<'_> {
    /// Shared by structural substitution and lambda application. A reached
    /// undefined condition ends the list. An undefined value excludes its
    /// branch's region from all later branches rather than falling through.
    #[doc(hidden)]
    pub fn rebuild_piecewise(
        &self,
        original: Expr,
        arguments: &[Expr],
        mut rebuild: impl FnMut(Expr) -> Result<Expr, Error>,
    ) -> Result<Expr, Error> {
        let zero = self.integer(Integer::ZERO)?;
        let one = self.integer(Integer::ONE)?;
        let truth = self.construct_builtin(F::True, &[])?;
        let mut branches = Vec::with_capacity(arguments.len());
        let mut excluded = Vec::new();
        for &[value, condition] in arguments.as_chunks::<2>().0 {
            let condition = match rebuild(condition) {
                Ok(condition) => condition,
                Err(error) if undefined(&error) => break,
                Err(error) => return Err(error),
            };
            // Ask the same constructor which branch it would choose, with
            // total stand-in values. Keep the original condition for any
            // definedness obligations the stand-in decision has found.
            let probe =
                |ctx: &Ctx<'_>| ctx.construct_builtin(F::Piecewise, &[zero, condition, one, truth]);
            // These stand-ins are not part of the result's derivation.
            let decision = if self.recording() {
                probe(&self.nested(self.settings().clone(), None, self.invocation))?
            } else {
                probe(self)?
            };
            let (decision, required) = match self.view(decision)? {
                NodeView::Guarded { value, conditions } => (value, conditions),
                _ => (decision, &[][..]),
            };
            if decision == one {
                // A condition can be false wherever defined without being
                // total. Only the tail reached through it needs its guards.
                if !required.is_empty() {
                    excluded.push(self.guarded(truth, required)?);
                }
                continue;
            }
            match rebuild(value) {
                Ok(value) => {
                    let reached = if excluded.is_empty() {
                        condition
                    } else {
                        let mut parts = excluded.clone();
                        if condition != truth {
                            parts.push(condition);
                        }
                        if let [only] = parts.as_slice() {
                            *only
                        } else {
                            self.construct_builtin(F::And, &parts)?
                        }
                    };
                    branches.extend([value, reached]);
                }
                Err(error) if undefined(&error) => {
                    excluded.push(self.construct_builtin(F::Not, &[condition])?);
                }
                Err(error) => return Err(error),
            }
            if decision == zero {
                break;
            }
        }
        if branches.is_empty() {
            return Err(Error::new(
                ErrorKind::Undefined { condition: None },
                "the piecewise value is undefined here: no defined branch can be chosen",
            ));
        }
        if branches == arguments {
            return Ok(original);
        }
        self.construct_builtin(F::Piecewise, &branches)
    }
}

fn undefined(error: &Error) -> bool {
    matches!(error.kind, ErrorKind::Undefined { .. })
}
