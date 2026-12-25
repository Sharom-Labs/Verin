//! Case-complete Gauss–Jordan elimination. The work stack follows the
//! nonzero (generic) branch first; a zero branch does not divide by its pivot.

use verin_kernel::{
    BuiltinFunction as F, Ctx, Error, ErrorKind, Expr, FactBits, IdMap, NodeView, Rational, Value,
};

use super::elimination::SymbolicReduction;
use super::{cancel, divide, expand, integer, subtract};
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

/// Detect opposite zero tests, including a zero cofactor of a required
/// nonzero product. Keep the original conditions for display and for the
/// general assumptions engine.
pub(crate) fn consistent(ctx: &Ctx<'_>, zero: Expr, guards: &[Expr]) -> Result<bool, Error> {
    if guards.len() < 2 {
        return Ok(under(ctx, zero, conjunction(ctx, guards)?)?.is_some());
    }
    let mut relations = IdMap::default();
    let mut nonzero = Vec::new();
    for &guard in guards {
        ctx.check()?;
        let NodeView::Call {
            function,
            arguments: &[a, b],
        } = ctx.view(guard)?
        else {
            continue;
        };
        let equal = function == F::Equal.id();
        if !equal && function != F::NotEqual.id() {
            continue;
        }
        if ctx.may_be_infinite(a)? || ctx.may_be_infinite(b)? {
            continue;
        }
        let difference = if b == zero { a } else { subtract(ctx, a, b)? };
        let difference = expand(ctx, difference)?;
        if difference == zero {
            if !equal {
                return Ok(false);
            }
            continue;
        }
        let key = zero_test_key(ctx, difference)?;
        if relations.insert(key, equal) == Some(!equal) {
            return Ok(false);
        }
        if !equal {
            nonzero.push(difference);
        }
    }
    if relations.values().any(|&is_zero| is_zero) {
        for difference in nonzero {
            for required in nonzero_factors(ctx, difference)? {
                if relations.get(&zero_test_key(ctx, required)?) == Some(&true) {
                    return Ok(false);
                }
            }
        }
    }
    Ok(under(ctx, zero, conjunction(ctx, guards)?)?.is_some())
}

// A nonzero product requires each factor nonzero. Find common explicit
// factors in short expanded sums; no general factorization or assumption
// that a symbolic multiplier is invertible. The reverse implication
// (product = 0 => cofactor = 0) would not be valid.
fn nonzero_factors(ctx: &Ctx<'_>, e: Expr) -> Result<Vec<Expr>, Error> {
    fn operands<'a>(ctx: &Ctx<'a>, e: Expr, op: F) -> Result<Option<&'a [Expr]>, Error> {
        Ok(match ctx.view(e)? {
            NodeView::Call {
                function,
                arguments,
            } if function == op.id() => Some(arguments),
            _ => None,
        })
    }
    fn power(ctx: &Ctx<'_>, e: Expr) -> Result<Option<(Expr, i64)>, Error> {
        Ok(match operands(ctx, e, F::Power)? {
            Some([base, exponent]) => match ctx.view(*exponent)? {
                NodeView::Integer(n) => n.to_i64().filter(|&n| n > 1).map(|n| (*base, n)),
                _ => None,
            },
            _ => None,
        })
    }
    fn product(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Vec<Expr>>, Error> {
        let mut expanded = Vec::new();
        for &factor in operands(ctx, e, F::Multiply)?.unwrap_or(std::slice::from_ref(&e)) {
            let (base, count) = power(ctx, factor)?.unwrap_or((factor, 1));
            if count > (16 - expanded.len()) as i64 {
                return Ok(None);
            }
            expanded.extend(std::iter::repeat_n(base, count as usize));
        }
        Ok(Some(expanded))
    }
    let Some(terms) = operands(ctx, e, F::Add)?.filter(|terms| (2..=16).contains(&terms.len()))
    else {
        return Ok(product(ctx, e)?.unwrap_or_default());
    };
    let mut common = Vec::new();
    if let [a, b] = terms {
        // A difference of like powers is nonzero only if the bases differ.
        // Recognize the unit sign without expanding the cofactor.
        for (positive, negative) in [(*a, *b), (*b, *a)] {
            if let Some([sign, value]) = operands(ctx, negative, F::Multiply)?
                && rational(ctx, *sign)? == Some(Rational::ONE.negate())
                && let (Some((first, n)), Some((second, m))) =
                    (power(ctx, positive)?, power(ctx, *value)?)
                && n == m
            {
                common.push(subtract(ctx, first, second)?);
            }
        }
    }
    let mut rows = Vec::with_capacity(terms.len());
    for &term in terms {
        ctx.check()?;
        let Some(factors) = product(ctx, term)? else {
            return Ok(common);
        };
        rows.push(factors);
    }
    let mut extracted = false;
    for factor in rows[0].clone() {
        let positions: Option<Vec<_>> = rows
            .iter()
            .map(|row| row.iter().position(|&f| f == factor))
            .collect();
        if let Some(positions) = positions {
            extracted = true;
            common.push(factor);
            for (row, position) in rows.iter_mut().zip(positions) {
                row.remove(position);
            }
        }
    }
    if extracted {
        let terms = rows
            .iter()
            .map(|row| match row.as_slice() {
                [] => integer(ctx, 1),
                [value] => Ok(*value),
                _ => ctx.construct_builtin(F::Multiply, row),
            })
            .collect::<Result<Vec<_>, _>>()?;
        common.push(ctx.construct_builtin(F::Add, &terms)?);
    }
    Ok(common)
}

// Write a sum up to a nonzero rational multiple. Use the same anchor term
// for -f as for f. Opaque factors, including any reciprocals, stay intact.
fn zero_test_key(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    let split = |term| -> Result<(Expr, Rational), Error> {
        if let Some(q) = rational(ctx, term)? {
            return Ok((integer(ctx, 1)?, q));
        }
        let NodeView::Call {
            function,
            arguments,
        } = ctx.view(term)?
        else {
            return Ok((term, Rational::ONE));
        };
        if function != F::Multiply.id() {
            return Ok((term, Rational::ONE));
        }
        let mut scale = Rational::ONE;
        let mut factors = Vec::new();
        for &factor in arguments {
            if let Some(q) = rational(ctx, factor)? {
                scale = scale.multiply(&q, ctx.run())?;
            } else {
                factors.push(factor);
            }
        }
        let key = match factors.as_slice() {
            [] => integer(ctx, 1)?,
            [only] => *only,
            _ => ctx.construct_builtin(F::Multiply, &factors)?,
        };
        Ok((key, scale))
    };
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(e)?
    else {
        return split(e).map(|(key, _)| key);
    };
    if function != F::Add.id() {
        return split(e).map(|(key, _)| key);
    }
    let terms = arguments
        .iter()
        .copied()
        .map(split)
        .collect::<Result<Vec<_>, _>>()?;
    let Some((_, scale)) = terms.iter().min_by(|a, b| ctx.compare(a.0, b.0)) else {
        return Ok(e);
    };
    if scale.is_zero() {
        return Ok(e);
    }
    let scale = scale.reciprocal()?;
    let mut normalized = Vec::with_capacity(terms.len());
    for (key, coefficient) in terms {
        ctx.check()?;
        let q =
            crate::operations::rational_expression(ctx, &coefficient.multiply(&scale, ctx.run())?)?;
        normalized.push(ctx.multiply(key, q)?);
    }
    ctx.construct_builtin(F::Add, &normalized)
}

fn rational(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Rational>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Integer(n) => Some(Rational::from_integer(n.clone())),
        NodeView::Rational(q) => Some(q.clone()),
        _ => None,
    })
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
                    if entry == zero
                        || facts.contains(FactBits::ZERO)
                        || (!facts.contains(FactBits::NONZERO)
                            && crate::operations::inverse::determinant_is_zero(ctx, entry)?)
                    {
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
                            let neq = ctx.construct_builtin(F::NotEqual, &[entry, zero])?;
                            let mut tests = branch.guards.clone();
                            tests.push(eq);
                            if !consistent(ctx, zero, &tests)? {
                                Some(false)
                            } else if {
                                *tests.last_mut().expect("appended test") = neq;
                                !consistent(ctx, zero, &tests)?
                            } {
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
            if !branch.guards.is_empty() && !consistent(ctx, zero, &branch.guards)? {
                continue;
            }
            return Ok(Some(branch.reduction(self.rows, self.columns)));
        }
        Ok(None)
    }
}
