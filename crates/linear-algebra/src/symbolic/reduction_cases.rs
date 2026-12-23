//! Case-complete Gauss–Jordan elimination. The work stack follows the
//! nonzero (generic) branch first; a zero branch does not divide by its pivot.

use verin_kernel::{BuiltinFunction as F, Ctx, Error, ErrorKind, Expr, FactBits, NodeView, Value};

use super::elimination::SymbolicReduction;
use super::{cancel, divide, integer, subtract};
use crate::matrix::{Dense, split_guards};

pub(crate) fn conjunction(ctx: &Ctx<'_>, guards: &[Expr]) -> Result<Expr, Error> {
    match guards {
        [] => ctx.construct_builtin(F::True, &[]),
        [only] => Ok(*only),
        _ => ctx.construct_builtin(F::And, guards),
    }
}

pub(crate) fn boolean(ctx: &Ctx<'_>, e: Expr) -> Result<Option<bool>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments: [],
        } if function == F::True.id() => Some(true),
        NodeView::Call {
            function,
            arguments: [],
        } if function == F::False.id() => Some(false),
        _ => None,
    })
}

/// Try a scoped construction rewrite. A contradiction makes the branch
/// empty; lack of a rewrite never counts as proof.
pub(crate) fn under(ctx: &Ctx<'_>, e: Expr, premises: Expr) -> Result<Option<Expr>, Error> {
    if boolean(ctx, premises)? == Some(true) {
        return Ok(Some(e));
    }
    match ctx.call_named(
        "assume",
        &[Value::Expr(e), Value::Expr(premises), Value::Bool(true)],
    ) {
        Ok(Value::Expr(value)) => Ok(Some(split_guards(ctx, value)?.0)),
        Ok(_) => Err(Error::new(
            ErrorKind::Internal,
            "matrix case assumption returned a non-expression",
        )),
        Err(e) if matches!(e.kind, ErrorKind::Undefined { .. }) => Ok(None),
        Err(e) => Err(e),
    }
}

#[derive(Clone)]
struct Branch {
    column: usize,
    entries: Vec<Expr>,
    guards: Vec<Expr>,
    pivots: Vec<usize>,
}

impl Branch {
    fn reduction(self, rows: usize, columns: usize) -> SymbolicReduction {
        SymbolicReduction {
            rows,
            columns,
            reduced: self.entries,
            pivots: self.pivots,
            guards: self.guards,
        }
    }
}

/// `take` only limits traversal, not the represented domain. A caller
/// publishing a complete result requests all cases; `.generic` requests one.
pub(crate) fn reduce_cases(
    ctx: &Ctx<'_>,
    dense: &Dense,
    guards: &[Expr],
    take: usize,
) -> Result<Vec<SymbolicReduction>, Error> {
    let mut stream = ReductionCases::new(ctx, dense, guards)?;
    let mut all = Vec::new();
    while all.len() < take {
        let Some(case) = stream.next_case(ctx)? else {
            break;
        };
        all.push(case);
    }
    Ok(all)
}

/// A resumable, nonzero-first traversal of the elimination cases. Observers
/// combining several reductions can request only the cases they consume.
pub(crate) struct ReductionCases {
    rows: usize,
    columns: usize,
    zero: Expr,
    one: Expr,
    pending: Vec<Branch>,
}

impl ReductionCases {
    pub(crate) fn new(ctx: &Ctx<'_>, dense: &Dense, guards: &[Expr]) -> Result<Self, Error> {
        let mut first = Branch {
            column: 0,
            entries: Vec::with_capacity(dense.entries.len()),
            guards: guards.to_vec(),
            pivots: Vec::new(),
        };
        for &entry in &dense.entries {
            let (entry, more) = cancel(ctx, entry)?;
            first.entries.push(entry);
            first.guards.extend(more);
        }
        Ok(Self {
            rows: dense.rows,
            columns: dense.columns,
            zero: integer(ctx, 0)?,
            one: integer(ctx, 1)?,
            pending: vec![first],
        })
    }

    pub(crate) fn next_case(&mut self, ctx: &Ctx<'_>) -> Result<Option<SymbolicReduction>, Error> {
        let Self { zero, one, .. } = *self;
        'branches: while let Some(mut branch) = self.pending.pop() {
            let n = self.columns;
            while branch.column < n && branch.pivots.len() < self.rows {
                ctx.check()?;
                let col = branch.column;
                let at = branch.pivots.len();
                let given = conjunction(ctx, &branch.guards)?;
                let mut proved = None;
                let mut possible = None;
                for row in at..self.rows {
                    let index = row * n + col;
                    let entry = branch.entries[index];
                    let facts = ctx.facts(entry)?.bits;
                    if entry == zero || facts.contains(FactBits::ZERO) {
                        branch.entries[index] = zero;
                        continue;
                    }
                    if facts.contains(FactBits::NONZERO) {
                        proved = Some(row);
                        break;
                    }
                    let eq = ctx.construct_builtin(F::Equal, &[entry, zero])?;
                    let Some(observed) = under(ctx, eq, given)? else {
                        continue 'branches;
                    };
                    let decision = match boolean(ctx, observed)? {
                        known @ Some(_) => known,
                        None if !branch.guards.is_empty() => {
                            let neq = ctx.construct_builtin(F::Not, &[eq])?;
                            let including = conjunction(ctx, &[given, eq])?;
                            if under(ctx, zero, including)?.is_none() {
                                Some(false)
                            } else if under(ctx, zero, conjunction(ctx, &[given, neq])?)?.is_none()
                            {
                                Some(true)
                            } else {
                                None
                            }
                        }
                        None => None,
                    };
                    match decision {
                        Some(true) => branch.entries[index] = zero,
                        Some(false) => {
                            proved = Some(row);
                            break;
                        }
                        None if possible.is_none() => possible = Some((row, entry, eq)),
                        _ => {}
                    }
                }
                let found = if let Some(row) = proved {
                    row
                } else if let Some((row, pivot, eq)) = possible {
                    let mut alternative = branch.clone();
                    alternative.guards.push(eq);
                    // A zero branch can retry the same column with another row.
                    // Substitute every exact occurrence now, including above the pivot.
                    for entry in &mut alternative.entries {
                        if *entry == pivot {
                            *entry = zero;
                        }
                    }
                    self.pending.push(alternative);
                    branch
                        .guards
                        .push(ctx.construct_builtin(F::NotEqual, &[pivot, zero])?);
                    row
                } else {
                    branch.column += 1;
                    continue;
                };
                for j in 0..n {
                    branch.entries.swap(found * n + j, at * n + j);
                }
                let pivot = branch.entries[at * n + col];
                for j in col..n {
                    if j == col {
                        branch.entries[at * n + j] = one;
                        continue;
                    }
                    let (value, extra) =
                        cancel(ctx, divide(ctx, branch.entries[at * n + j], pivot)?)?;
                    branch.entries[at * n + j] = value;
                    branch.guards.extend(extra);
                }
                for i in 0..self.rows {
                    let factor = branch.entries[i * n + col];
                    if i == at || factor == zero {
                        continue;
                    }
                    branch.entries[i * n + col] = zero;
                    for j in col + 1..n {
                        let term = ctx.multiply(factor, branch.entries[at * n + j])?;
                        let (value, extra) =
                            cancel(ctx, subtract(ctx, branch.entries[i * n + j], term)?)?;
                        branch.entries[i * n + j] = value;
                        branch.guards.extend(extra);
                    }
                }
                branch.pivots.push(col);
                branch.column += 1;
            }
            if !branch.guards.is_empty()
                && under(ctx, zero, conjunction(ctx, &branch.guards)?)?.is_none()
            {
                continue;
            }
            return Ok(Some(branch.reduction(self.rows, self.columns)));
        }
        Ok(None)
    }
}
