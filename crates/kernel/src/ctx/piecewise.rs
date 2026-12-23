//! Rebuild ordered piecewise branches without visiting dead values.

use crate::{
    BuiltinFunction as F, Ctx, Error, ErrorKind, Expr, Integer, NodeView, handles::Handles,
};

impl Ctx<'_> {
    /// Shared by structural substitution and lambda application. A reached
    /// undefined condition ends the list. An undefined value excludes its
    /// branch's region from all later branches rather than falling through.
    /// When the callback's second argument is true, look up only a direct
    /// replacement, without visiting children. `None` leaves the node alone.
    #[doc(hidden)]
    pub fn rebuild_piecewise(
        &self,
        original: Expr,
        arguments: &[Expr],
        mut rebuild: impl FnMut(Expr, bool) -> Result<Option<Expr>, Error>,
    ) -> Result<Expr, Error> {
        let branches = self.rebuild_ordered_branches(
            arguments
                .as_chunks::<2>()
                .0
                .iter()
                .map(|&[value, test]| (value, Some((test, false)))),
            false,
            &mut rebuild,
            |_| {},
        )?;
        if branches.as_slice() == arguments {
            return Ok(original);
        }
        self.construct_builtin(F::Piecewise, branches.as_slice())
    }

    fn rebuild_ordered_branches(
        &self,
        arguments: impl Iterator<Item = (Expr, Option<(Expr, bool)>)>,
        indicator: bool,
        rebuild: &mut dyn FnMut(Expr, bool) -> Result<Option<Expr>, Error>,
        mut observed: impl FnMut(Expr),
    ) -> Result<Handles, Error> {
        let zero = self.integer(Integer::ZERO)?;
        let one = self.integer(Integer::ONE)?;
        let truth = self.construct_builtin(F::True, &[])?;
        let mut branches = Handles::with_capacity(2 * arguments.size_hint().0);
        let mut excluded = Handles::with_capacity(0);
        for (value, test) in arguments {
            let selection = if let Some((condition, negate)) = test {
                self.rebuild_ordered_test(condition, rebuild)
                    .and_then(|test| {
                        observed(test);
                        if negate {
                            self.construct_builtin(F::Not, &[test])
                        } else {
                            Ok(test)
                        }
                    })
            } else {
                Ok(truth)
            };
            let condition = match selection {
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
            let decision = if condition == truth {
                zero
            } else if matches!(self.view(condition)?, NodeView::Call { function, arguments: [] } if function == F::False.id())
            {
                one
            } else if self.recording() {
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
            match if indicator {
                Ok(value)
            } else {
                rebuild(value, false).map(|e| e.unwrap_or(value))
            } {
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
                            self.construct_builtin(F::And, parts.as_slice())?
                        }
                    };
                    branches.extend_from_slice(&[value, reached]);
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
        Ok(branches)
    }

    /// A Boolean connective inside a piecewise test is not strict in all
    /// operands. Reuse ordered branching for its substitution: when a suffix
    /// hits a pole, the already rebuilt branches still describe exactly the
    /// cases that stop before it. Keep the original connective if unchanged.
    fn rebuild_ordered_test(
        &self,
        condition: Expr,
        rebuild: &mut dyn FnMut(Expr, bool) -> Result<Option<Expr>, Error>,
    ) -> Result<Expr, Error> {
        if let Some(direct) = rebuild(condition, true)? {
            return Ok(direct);
        }
        let (function, arguments) = match self.view(condition)? {
            NodeView::Call {
                function,
                arguments,
            } => (function, arguments),
            NodeView::Guarded { value, conditions } => {
                let mut guards = Handles::with_capacity(conditions.len());
                for &guard in conditions {
                    let updated = self.rebuild_ordered_test(guard, rebuild)?;
                    if updated != guard {
                        // A one-branch probe is undefined if the guard is false
                        // and the bare value if the guard is proved true.
                        let one = self.integer(Integer::ONE)?;
                        let probe =
                            |ctx: &Ctx<'_>| ctx.construct_builtin(F::Piecewise, &[one, updated]);
                        let decision = if self.recording() {
                            probe(&self.nested(self.settings().clone(), None, self.invocation))?
                        } else {
                            probe(self)?
                        };
                        if decision == one {
                            continue;
                        }
                    }
                    guards.push(updated);
                }
                let updated = self.rebuild_ordered_test(value, rebuild)?;
                return if updated == value && guards.as_slice() == conditions {
                    Ok(condition)
                } else {
                    self.guarded(updated, guards.as_slice())
                };
            }
            _ => return rebuild(condition, false).map(|e| e.unwrap_or(condition)),
        };
        let not = |test| self.construct_builtin(F::Not, &[test]);
        if function == F::Not.id()
            && let [test] = arguments
        {
            let rebuilt = self.rebuild_ordered_test(*test, rebuild)?;
            return if rebuilt == *test {
                Ok(condition)
            } else {
                not(rebuilt)
            };
        }
        if function != F::And.id() && function != F::Or.id() && function != F::Implies.id() {
            return rebuild(condition, false).map(|e| e.unwrap_or(condition));
        }
        let one = self.integer(Integer::ONE)?;
        let zero = self.integer(Integer::ZERO)?;
        let two = self.integer(Integer::from_i64(2))?;
        if function == F::Implies.id() && arguments.len() != 2 {
            return rebuild(condition, false).map(|e| e.unwrap_or(condition));
        }
        // Distinct adjacent stand-ins keep the terms separate. Stream
        // them: an unreachable suffix never needs to be built or visited.
        // A ⇒ B is ¬(A ∧ ¬B): it succeeds as soon as ¬A or B holds.
        let indicator = arguments
            .iter()
            .copied()
            .enumerate()
            .map(|(i, test)| {
                let stop = if i % 2 == 0 { zero } else { two };
                let negate = function == F::And.id() || (function == F::Implies.id() && i == 0);
                (stop, Some((test, negate)))
            })
            .chain(std::iter::once((one, None)));
        let mut observed = Handles::with_capacity(arguments.len());
        let branches = self.rebuild_ordered_branches(indicator, true, rebuild, |test| {
            observed.push(test);
        })?;
        let observed = observed.as_slice();
        if observed == arguments {
            return Ok(condition);
        }
        if observed.len() == arguments.len() {
            // Keep the original vocabulary when no suffix was skipped and
            // rebuilding did not add a guard that could float past a test.
            let mut guarded = false;
            for &operand in observed {
                guarded |= matches!(self.view(operand)?, NodeView::Guarded { .. });
            }
            if !guarded {
                return self.construct(function, observed);
            }
        }
        let selected = self.construct_builtin(F::Piecewise, branches.as_slice())?;
        let survived = self.construct_builtin(F::Equal, &[selected, one])?;
        if function == F::And.id() {
            Ok(survived)
        } else {
            not(survived)
        }
    }
}

fn undefined(error: &Error) -> bool {
    matches!(error.kind, ErrorKind::Undefined { .. })
}
