//! Substituting into a piecewise value: branch by branch, in order, so a
//! branch whose condition becomes false is never built (`1/x` for `x ≠ 0`
//! at `x = 0` is not evaluated) and a condition that becomes true selects
//! its branch.
//!
//! 1. Conditions are replaced in order. One that becomes undefined ends
//!    the list: inputs reaching it are undefined, which a value without
//!    an otherwise branch already is where no condition holds.
//! 2. Construction decides which branches remain, on stand-in values (the
//!    branch numbers, which never merge or carry guards).
//! 3. Only the remaining branches' values are replaced. A value that
//!    becomes undefined is undefined wherever its branch is chosen: its
//!    branch is removed and every later condition gets `¬c` (so those
//!    inputs choose no branch).
//! 4. The remaining branches are constructed again with their new values.

use cedar_kernel::{BuiltinFunction, Error, ErrorKind, Expr, Integer, NodeView};

use super::Rebuild;

fn is_undefined(error: &Error) -> bool {
    matches!(error.kind, ErrorKind::Undefined { .. })
}

impl Rebuild<'_, '_> {
    pub(super) fn piecewise(&mut self, e: Expr, arguments: &[Expr]) -> Result<Expr, Error> {
        let ctx = self.ctx;
        let mut conditions = Vec::with_capacity(arguments.len() / 2);
        for pair in arguments.as_chunks::<2>().0.iter() {
            match self.run(pair[1]) {
                Ok(condition) => conditions.push(condition),
                Err(error) if is_undefined(&error) => break,
                Err(error) => return Err(error),
            }
        }
        let remaining = self.remaining(&conditions)?;
        let mut branches: Vec<Expr> = Vec::with_capacity(2 * remaining.len());
        let mut excluded: Vec<Expr> = Vec::new();
        for index in remaining {
            let mut condition = conditions[index];
            if !excluded.is_empty() {
                let mut parts = excluded.clone();
                if !is_true(ctx, condition)? {
                    parts.push(condition);
                }
                condition = match parts.as_slice() {
                    [only] => *only,
                    _ => ctx.construct_builtin(BuiltinFunction::And, &parts)?,
                };
            }
            match self.run(arguments[2 * index]) {
                Ok(value) => branches.extend([value, condition]),
                Err(error) if is_undefined(&error) => {
                    excluded
                        .push(ctx.construct_builtin(BuiltinFunction::Not, &[conditions[index]])?);
                }
                Err(error) => return Err(error),
            }
        }
        if branches.is_empty() {
            return Err(Error::new(
                ErrorKind::Undefined { condition: None },
                "the piecewise value is undefined here: every branch that can be chosen is undefined",
            ));
        }
        if branches == arguments {
            return Ok(e);
        }
        ctx.construct(BuiltinFunction::Piecewise.id(), &branches)
    }

    /// The positions of the branches construction keeps for these
    /// conditions.
    fn remaining(&self, conditions: &[Expr]) -> Result<Vec<usize>, Error> {
        let ctx = self.ctx;
        if conditions.is_empty() {
            return Err(Error::new(
                ErrorKind::Undefined { condition: None },
                "the piecewise value is undefined here: its first condition is undefined",
            ));
        }
        let mut stand_in = Vec::with_capacity(2 * conditions.len());
        for (index, &condition) in conditions.iter().enumerate() {
            stand_in.push(ctx.integer(Integer::from_i64(index as i64))?);
            stand_in.push(condition);
        }
        let built = ctx.construct(BuiltinFunction::Piecewise.id(), &stand_in)?;
        let built = match ctx.view(built)? {
            NodeView::Guarded { value, .. } => value,
            _ => built,
        };
        let numbers: Vec<Expr> = match ctx.view(built)? {
            NodeView::Call {
                function,
                arguments,
            } if function == BuiltinFunction::Piecewise.id() => {
                arguments.iter().step_by(2).copied().collect()
            }
            _ => vec![built],
        };
        let mut remaining = Vec::with_capacity(numbers.len());
        for number in numbers {
            if let NodeView::Integer(value) = ctx.view(number)?
                && let Some(index) = value.to_i64()
            {
                remaining.push(index as usize);
            }
        }
        Ok(remaining)
    }
}

fn is_true(ctx: &cedar_kernel::Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(matches!(
        ctx.view(e)?,
        NodeView::Call { function, arguments }
            if function == BuiltinFunction::True.id() && arguments.is_empty()
    ))
}
