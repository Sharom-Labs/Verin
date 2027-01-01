//! Row and column spaces share elimination and the structured case protocol.

use verin_core_functions::border::{keeping, keeping_cases};
use verin_kernel::{BuiltinFunction as F, Ctx, Error, Expr, Value};

use super::parameter_cases::{construct, defer, join};
use super::reduction::{Reduced, reduce};
use super::{elimination_argument, expression, invalid, open_elimination, rational_matrix};
use crate::matrix::{Dense, read_dense, split_guards, with_guards};
use crate::symbolic::reduction_cases::{conjunction, reduce_cases};

pub(super) const ROW: &str = "row_subspace";
pub(super) const COLUMN: &str = "column_subspace";

pub(super) struct Fields {
    pub basis: Expr,
    pub source: Expr,
    pub head: &'static str,
    pub guards: Vec<Expr>,
}

#[derive(Clone, Copy)]
enum Space {
    Row,
    Column,
}

impl Space {
    fn name(self) -> &'static str {
        match self {
            Self::Row => "row_space",
            Self::Column => "column_space",
        }
    }

    fn result(
        self,
        ctx: &Ctx<'_>,
        source: Expr,
        vectors: &[Expr],
        guards: &[Expr],
    ) -> Result<Expr, Error> {
        let basis = ctx.construct_builtin(F::Tuple, vectors)?;
        let head = match self {
            Self::Row => ROW,
            Self::Column => COLUMN,
        };
        with_guards(ctx, construct(ctx, head, &[basis, source])?, guards)
    }

    fn basis(self, ctx: &Ctx<'_>, original: &Dense, reduced: &Reduced) -> Result<Vec<Expr>, Error> {
        match self {
            Self::Row => {
                let form = read_dense(ctx, self.name(), reduced.reduced(ctx)?)?;
                (0..reduced.pivots().len())
                    .map(|i| {
                        let n = form.columns;
                        crate::geometry::vector(ctx, &form.entries[i * n..(i + 1) * n])
                    })
                    .collect()
            }
            Self::Column => reduced
                .pivots()
                .iter()
                .map(|&j| {
                    let column: Vec<_> = (0..original.rows).map(|i| original.entry(i, j)).collect();
                    crate::geometry::vector(ctx, &column)
                })
                .collect(),
        }
    }

    fn operation(self, ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
        let name = self.name();
        let source = expression(name, args, 0)?;
        if let Some(Value::List(vectors)) = crate::matrix::strict::dispatch(ctx, name, args)? {
            let (_, mut guards) = split_guards(ctx, ctx.force(source)?)?;
            let basis = vectors
                .iter()
                .map(|value| {
                    let (vector, more) =
                        split_guards(ctx, expression(name, std::slice::from_ref(value), 0)?)?;
                    guards.extend(more);
                    Ok(vector)
                })
                .collect::<Result<Vec<_>, Error>>()?;
            return self.result(ctx, source, &basis, &guards).map(Value::Expr);
        }
        let (dense, guards) = elimination_argument(ctx, name, args, 0)?;
        let exact_rational = rational_matrix(ctx, &dense)?.is_some();
        let fraction_free = if exact_rational && matches!(self, Self::Row) {
            crate::domain::echelon::echelon(ctx, &dense)?
        } else {
            None
        };
        let vectors = if let Some(form) = fraction_free {
            (0..form.pivots.len())
                .map(|i| {
                    let n = dense.columns;
                    crate::geometry::vector(ctx, &form.entries[i * n..(i + 1) * n])
                })
                .collect::<Result<Vec<_>, _>>()?
        } else {
            let reduced = if exact_rational {
                reduce(ctx, &dense, false)?
            } else if let Some(reduction) =
                crate::domain::compute::gaussian_row_reduce(ctx, &dense)?
            {
                Reduced::Symbolic(reduction)
            } else {
                return defer(ctx, name, args).map(Value::Expr);
            };
            self.basis(ctx, &dense, &reduced)?
        };
        let output = Value::Expr(self.result(ctx, source, &vectors, &guards)?);
        crate::certificates::record(ctx, name, args, &output, name, || {
            let mut payload = vec![source];
            for &vector in &vectors {
                payload.push(with_guards(ctx, vector, &guards)?);
            }
            Ok(payload)
        })?;
        Ok(output)
    }

    fn cases(self, ctx: &Ctx<'_>, args: &[Value], take: usize) -> Result<Expr, Error> {
        let source = expression(self.name(), args, 0)?;
        // Each case's vectors can lack an entry that a pivot cancelled.
        let values = keeping_cases(ctx, args, |ctx, mut input| {
            let dense = open_elimination(ctx, self.name(), &mut input, 0)?;
            let mut cases = input.into_cases(ctx)?;
            for case in reduce_cases(ctx, &dense, cases.conditions(), take)? {
                let reduced = Reduced::Symbolic(case);
                let vectors = self.basis(ctx, &dense, &reduced)?;
                let value = self.result(ctx, source, &vectors, &[])?;
                cases.add(ctx, value, reduced.guards())?;
            }
            Ok(cases)
        })?;
        join(ctx, &values)
    }
}

pub(crate) fn row_space(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    Space::Row.operation(ctx, args)
}

pub(crate) fn column_space(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    Space::Column.operation(ctx, args)
}

pub(crate) fn row_cases(ctx: &Ctx<'_>, args: &[Value], take: usize) -> Result<Expr, Error> {
    Space::Row.cases(ctx, args, take)
}

pub(crate) fn column_cases(ctx: &Ctx<'_>, args: &[Value], take: usize) -> Result<Expr, Error> {
    Space::Column.cases(ctx, args, take)
}

/// A vector is in the span exactly when adding it as the last column does
/// not increase rank. Follow all undecided pivots to return a condition,
/// rather than treating generic membership as unconditional.
pub(super) fn contains(
    ctx: &Ctx<'_>,
    basis: &[Expr],
    source: &Dense,
    vector: &Dense,
    rows: bool,
    domain: Option<Expr>,
    guards: &[Expr],
) -> Result<Expr, Error> {
    let dimension = if rows { source.columns } else { source.rows };
    if (vector.rows, vector.columns) != (dimension, 1)
        && (!rows || (vector.rows, vector.columns) != (1, dimension))
    {
        return Err(invalid(
            "vector",
            "expected a vector with the subspace's ambient dimension",
        ));
    }
    let mut columns = Vec::with_capacity(basis.len());
    for &item in basis {
        if let Some((entries, _)) = crate::geometry::vector_entries(ctx, item)? {
            if entries.len() != dimension || domain.is_some() {
                return Err(invalid(
                    "space",
                    "the basis does not match the ambient space",
                ));
            }
            columns.push(entries.into_owned());
            continue;
        }
        let (stored_domain, body) = crate::matrix::strict::explicit(ctx, item)?;
        if stored_domain != domain {
            return Err(invalid(
                "space",
                "the basis and source use different entry domains",
            ));
        }
        let stored = read_dense(ctx, "contains", body)?;
        let expected = if rows { (1, dimension) } else { (dimension, 1) };
        if (stored.rows, stored.columns) != expected {
            return Err(invalid(
                "space",
                "the basis does not match the ambient dimension",
            ));
        }
        columns.push(stored.entries);
    }
    let augmented = Dense {
        rows: dimension,
        columns: basis.len() + 1,
        entries: (0..dimension)
            .flat_map(|i| {
                columns
                    .iter()
                    .map(move |column| column[i])
                    .chain([vector.entries[i]])
            })
            .collect(),
    };
    if let Some(domain) = domain {
        let condition = crate::matrix::strict::span_condition(ctx, domain, augmented)?;
        return with_guards(ctx, condition, guards);
    }
    // The condition compares entries; where one is undefined, so is it.
    let list = |entries: &[Expr]| Value::List(entries.iter().map(|&e| Value::Expr(e)).collect());
    let compared = [list(&augmented.entries), list(&source.entries)];
    let value = keeping(ctx, &compared, |ctx, mut input| {
        input.require(guards.iter().copied());
        let known = input.conditions_beyond(ctx, &[])?;
        let compatible = reduce_cases(ctx, &augmented, &known, usize::MAX)?
            .iter()
            .filter(|case| !case.pivots.contains(&basis.len()))
            .map(|case| conjunction(ctx, &case.guards))
            .collect::<Result<Vec<_>, _>>()?;
        input.require(known);
        input.attach(ctx, ctx.construct_builtin(F::Or, &compatible)?)
    })?;
    expression("contains", &[value], 0)
}
