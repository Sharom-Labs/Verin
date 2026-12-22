//! Case observations shared by structured linear algebra answers.

use verin_kernel::{
    BuiltinFunction as F, Ctx, Error, ErrorKind, Expr, NodeView, RegistryBuilder,
    StaticNotation as N, StaticNotations, Value,
};

use super::{expression, invalid};
use crate::matrix::{split_guards, with_guards};

pub(crate) const SUBSPACE: &str = "subspace";
const CASES: &str = "subspace_cases";
const EIGENSPACE_CASES: &str = "eigenspace_cases";
const ROW_CASES: &str = "row_reduction_cases";
const ROW: &str = "row_reduction";

pub(crate) fn register(
    builder: &mut RegistryBuilder,
) -> Result<(), verin_kernel::RegistrationError> {
    static ROWS: [N; 41] = [
        N::head("cholesky_decomposition_cases", 1),
        N::head("cholesky_decomposition_deferred", 1),
        N::operation("column_space", super::spaces::column_space, 1),
        N::head(super::spaces::COLUMN, 2),
        N::head("eigen_decomposition_cases", 1),
        N::head("eigen_decomposition_deferred", 1),
        N::head(EIGENSPACE_CASES, 1),
        N::head("hermite_decomposition_cases", 1),
        N::head("hermite_decomposition_deferred", 1),
        N::head("hessenberg_decomposition_cases", 1),
        N::head("hessenberg_decomposition_deferred", 1),
        N::head("jordan_decomposition_cases", 1),
        N::head("jordan_decomposition_deferred", 1),
        N::head("ldl_decomposition_cases", 1),
        N::head("ldl_decomposition_deferred", 1),
        N::head("lu_decomposition_cases", 1),
        N::head("lu_decomposition_deferred", 1),
        N::operation("matrix_cases", cases_operation, 1),
        N::operation("matrix_condition", condition_operation, 1),
        N::operation("matrix_generic", generic_operation, 1),
        N::operation("matrix_when", when_operation, 1),
        N::head("polar_decomposition_cases", 1),
        N::head("polar_decomposition_deferred", 1),
        N::head("qr_decomposition_cases", 1),
        N::head("qr_decomposition_deferred", 1),
        N::head("rank_decomposition_cases", 1),
        N::head("rank_decomposition_deferred", 1),
        N::head(ROW, 2),
        N::operation("row_reduction.matrix", reduced_matrix, 1),
        N::operation("row_reduction.pivot_columns", reduced_pivots, 1),
        N::head(ROW_CASES, 1),
        N::operation("row_space", super::spaces::row_space, 1),
        N::head(super::spaces::ROW, 2),
        N::head("schur_decomposition_cases", 1),
        N::head("schur_decomposition_deferred", 1),
        N::head("smith_decomposition_cases", 1),
        N::head("smith_decomposition_deferred", 1),
        N::head(SUBSPACE, 2),
        N::head(CASES, 1),
        N::head("svd_decomposition_cases", 1),
        N::head("svd_decomposition_deferred", 1),
    ];
    builder.static_notations(StaticNotations::new(&ROWS))
}

/// Keep parameter elimination unevaluated until a result is observed. The
/// generic branch only walks the nonzero-first path, not every zero branch.
pub(crate) fn defer(ctx: &Ctx<'_>, name: &str, arguments: &[Value]) -> Result<Expr, Error> {
    let operation = ctx.operation(name).ok_or_else(|| {
        Error::new(
            ErrorKind::Internal,
            "missing parameter-dependent matrix operation",
        )
    })?;
    ctx.unbounded_pending(
        verin_kernel::PendingSpec {
            operation,
            arguments: arguments.to_vec(),
            settings: ctx.settings().clone(),
            facts: verin_kernel::Facts::default(),
        },
        "matrix case selection",
    )
}

#[derive(Default)]
struct Memo {
    generic: std::sync::OnceLock<Expr>,
    complete: std::sync::OnceLock<Expr>,
}

fn observe(
    ctx: &Ctx<'_>,
    e: Expr,
    take: usize,
    premise: Option<Expr>,
) -> Result<Option<Expr>, Error> {
    let wrapped = match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments: [pending],
        } if ctx
            .registry()
            .function_descriptor(function)
            .is_some_and(|d| {
                d.name.ends_with("_deferred")
                    && super::decomposition::symbolic::KINDS
                        .iter()
                        .any(|row| d.name == row.2)
            }) =>
        {
            Some(*pending)
        }
        NodeView::Pending(_) => None,
        _ => return Ok(None),
    };
    let e = wrapped.unwrap_or(e);
    let Some(operation) = ctx.pending_operation(e)? else {
        return Ok(None);
    };
    let compute = match ctx.registry().operation_name(operation) {
        "null_space" => super::reduction::null_space_cases,
        "row_space" => super::spaces::row_cases,
        "column_space" => super::spaces::column_cases,
        "row_reduce" => super::reduction::row_reduction_cases,
        "eigenvectors" => super::spectral::parameters::cases,
        "decomposition" if wrapped.is_some() => super::decomposition::symbolic::cases,
        _ => return Ok(None),
    };
    ctx.with_unbounded::<Memo, _>(e, operation, |ctx, spec, state| {
        if let Some(condition) = premise {
            let assume = |value| match ctx.call_named(
                "assume",
                &[
                    Value::Expr(value),
                    Value::Expr(condition),
                    Value::Bool(true),
                ],
            )? {
                Value::Expr(value) => Ok(value),
                _ => Err(Error::new(
                    ErrorKind::Internal,
                    "matrix assumption returned a non-expression",
                )),
            };
            let source = expression("matrix_when", &spec.arguments, 0)?;
            let narrowed = assume(source)?;
            let (body, mut guards) = split_guards(ctx, narrowed)?;
            // Matrix storage is atomic to the generic assumption rewriter.
            // Refine scalar cells separately, retaining both their domain
            // restrictions and the premise that justifies the refinement.
            let mut dense = crate::matrix::read_dense(ctx, "matrix_when", body)?;
            for entry in &mut dense.entries {
                let (value, more) = split_guards(ctx, assume(*entry)?)?;
                *entry = value;
                guards.extend(more);
            }
            let narrowed = with_guards(
                ctx,
                crate::matrix::build(ctx, dense.rows, dense.columns, &dense.entries)?,
                &guards,
            )?;
            let mut arguments = spec.arguments.clone();
            arguments[0] = Value::Expr(narrowed);
            return compute(ctx, &arguments, take);
        }
        let slot = if take == 1 {
            &state.generic
        } else {
            &state.complete
        };
        if !ctx.recording()
            && let Some(&answer) = slot.get()
        {
            return Ok(answer);
        }
        let answer = compute(ctx, &spec.arguments, take)?;
        if !ctx.recording() {
            let _ = slot.set(answer);
        }
        Ok(answer)
    })
}

fn complete(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    match observe(ctx, e, usize::MAX, None)? {
        Some(answer) => Ok(answer),
        None => ctx.force(e),
    }
}

pub(crate) fn construct(ctx: &Ctx<'_>, name: &str, args: &[Expr]) -> Result<Expr, Error> {
    let f = ctx
        .registry()
        .function(name)
        .ok_or_else(|| Error::new(ErrorKind::Internal, "missing matrix answer head"))?;
    ctx.construct(f, args)
}

fn args_of<'a>(ctx: &Ctx<'a>, name: &str, e: Expr) -> Result<Option<&'a [Expr]>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if Some(function) == ctx.registry().function(name) => Some(arguments),
        _ => None,
    })
}

pub(crate) fn subspace(
    ctx: &Ctx<'_>,
    matrix: Expr,
    basis: &[Expr],
    guards: &[Expr],
) -> Result<Expr, Error> {
    let vectors = ctx.construct_builtin(F::Tuple, basis)?;
    let result = construct(ctx, SUBSPACE, &[vectors, matrix])?;
    with_guards(ctx, result, guards)
}

pub(crate) fn row_reduction(
    ctx: &Ctx<'_>,
    matrix: Expr,
    pivots: &[usize],
    guards: &[Expr],
) -> Result<Expr, Error> {
    let columns = pivots
        .iter()
        .map(|&i| crate::symbolic::integer(ctx, i as i64))
        .collect::<Result<Vec<_>, _>>()?;
    let columns = ctx.construct_builtin(F::Tuple, &columns)?;
    with_guards(ctx, construct(ctx, ROW, &[matrix, columns])?, guards)
}

fn reduced_matrix(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let e = expression("row_reduction.matrix", args, 0)?;
    let (body, guards) = single(ctx, e)?;
    let Some([matrix, _]) = args_of(ctx, ROW, body)? else {
        return Err(invalid("result", "expected a row reduction"));
    };
    with_guards(ctx, *matrix, &guards).map(Value::Expr)
}

fn reduced_pivots(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let e = expression("row_reduction.pivot_columns", args, 0)?;
    let (body, _) = single(ctx, e)?;
    let Some([_, columns]) = args_of(ctx, ROW, body)? else {
        return Err(invalid("result", "expected a row reduction"));
    };
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(*columns)?
    else {
        return Err(invalid("result", "expected a tuple of pivot columns"));
    };
    if function != F::Tuple.id() {
        return Err(invalid("result", "expected a tuple of pivot columns"));
    }
    arguments
        .iter()
        .map(|&arg| match ctx.view(arg)? {
            NodeView::Integer(value) => Ok(Value::Integer(value.clone())),
            _ => Err(invalid("result", "invalid pivot column")),
        })
        .collect::<Result<Vec<_>, _>>()
        .map(Value::List)
}

pub(crate) fn join(ctx: &Ctx<'_>, values: &[Expr]) -> Result<Expr, Error> {
    join_as(ctx, CASES, values)
}

pub(crate) fn join_as(ctx: &Ctx<'_>, head: &str, values: &[Expr]) -> Result<Expr, Error> {
    match values {
        [] => Err(Error::new(
            ErrorKind::Undefined { condition: None },
            "no matrix case is compatible with the conditions",
        )),
        [only] => Ok(*only),
        _ => {
            let mut pairs = Vec::with_capacity(values.len() * 2);
            for &value in values {
                let (value, guards) = split_guards(ctx, value)?;
                let condition = crate::symbolic::reduction_cases::conjunction(ctx, &guards)?;
                pairs.extend([value, condition]);
            }
            construct(ctx, head, &[ctx.construct_builtin(F::Piecewise, &pairs)?])
        }
    }
}

fn case_head(ctx: &Ctx<'_>, body: Expr) -> Result<Option<&'static str>, Error> {
    let NodeView::Call {
        function,
        arguments: [_],
    } = ctx.view(body)?
    else {
        return Ok(None);
    };
    let Some(descriptor) = ctx.registry().function_descriptor(function) else {
        return Ok(None);
    };
    if !descriptor.name.ends_with("_cases") {
        return Ok(None);
    }
    Ok([CASES, ROW_CASES, EIGENSPACE_CASES]
        .into_iter()
        .chain(
            super::decomposition::symbolic::KINDS
                .iter()
                .map(|row| row.1),
        )
        .find(|&head| descriptor.name == head))
}

pub(super) fn cases(ctx: &Ctx<'_>, e: Expr) -> Result<Vec<Expr>, Error> {
    if ctx
        .pending_operation(e)?
        .is_some_and(|operation| ctx.registry().operation_name(operation) == "eigenvalues")
    {
        return Ok(vec![e]);
    }
    let forced = complete(ctx, e)?;
    let (body, guards) = split_guards(ctx, forced)?;
    let items = if let Some(head) = case_head(ctx, body)? {
        match args_of(ctx, head, body)? {
            Some([items]) => *items,
            _ => return Ok(vec![forced]),
        }
    } else {
        body
    };
    if let NodeView::Call {
        function,
        arguments,
    } = ctx.view(items)?
        && function == F::Piecewise.id()
    {
        let mut result = Vec::new();
        let mut previous = Vec::new();
        for &[value, condition] in arguments.as_chunks::<2>().0 {
            let condition_for_later = ctx.construct_builtin(F::Not, &[condition])?;
            previous.push(condition);
            let selected = crate::symbolic::reduction_cases::conjunction(ctx, &previous)?;
            let branch = with_guards(ctx, value, &[selected])?;
            result.push(with_guards(ctx, branch, &guards)?);
            *previous
                .last_mut()
                .expect("the current condition was pushed") = condition_for_later;
        }
        return Ok(result);
    }
    if items != body {
        return with_guards(ctx, items, &guards).map(|only| vec![only]);
    }
    Ok(vec![forced])
}

fn cases_operation(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    Ok(Value::List(
        cases(ctx, expression("matrix_cases", args, 0)?)?
            .into_iter()
            .map(Value::Expr)
            .collect(),
    ))
}

fn condition_operation(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let value = expression("matrix_condition", args, 0)?;
    let (_, guards) = split_guards(ctx, complete(ctx, value)?)?;
    crate::symbolic::reduction_cases::conjunction(ctx, &guards).map(Value::Expr)
}

fn generic_operation(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let value = expression("matrix_generic", args, 0)?;
    if let Some(answer) = observe(ctx, value, 1, None)? {
        return Ok(Value::Expr(answer));
    }
    cases(ctx, value)?
        .first()
        .copied()
        .map(Value::Expr)
        .ok_or_else(|| invalid("result", "the matrix answer has no cases"))
}

fn when_operation(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let condition = expression("matrix_when", args, 1)?;
    let e = expression("matrix_when", args, 0)?;
    if let Some(answer) = observe(ctx, e, usize::MAX, Some(condition))? {
        return Ok(Value::Expr(answer));
    }
    let (body, _) = split_guards(ctx, complete(ctx, e)?)?;
    let head = case_head(ctx, body)?;
    let piecewise =
        matches!(ctx.view(body)?, NodeView::Call { function, .. } if function == F::Piecewise.id());
    let mut selected = Vec::new();
    for value in cases(ctx, e)? {
        match ctx.call_named(
            "assume",
            &[
                Value::Expr(value),
                Value::Expr(condition),
                Value::Bool(true),
            ],
        ) {
            Ok(Value::Expr(value)) => selected.push(value),
            Err(error) if matches!(error.kind, ErrorKind::Undefined { .. }) => {}
            Err(error) => return Err(error),
            _ => {
                return Err(Error::new(
                    ErrorKind::Internal,
                    "assume returned a non-expression",
                ));
            }
        }
    }
    if piecewise && selected.len() > 1 {
        let mut pairs = Vec::with_capacity(selected.len() * 2);
        for value in selected {
            let (value, guards) = split_guards(ctx, value)?;
            pairs.extend([
                value,
                crate::symbolic::reduction_cases::conjunction(ctx, &guards)?,
            ]);
        }
        return ctx.construct_builtin(F::Piecewise, &pairs).map(Value::Expr);
    }
    join_as(ctx, head.unwrap_or(CASES), &selected).map(Value::Expr)
}

pub(crate) fn single(ctx: &Ctx<'_>, e: Expr) -> Result<(Expr, Vec<Expr>), Error> {
    let (body, guards) = split_guards(ctx, complete(ctx, e)?)?;
    if case_head(ctx, body)?.is_some() {
        return Err(Error::new(
            ErrorKind::ShapeMismatch,
            "the matrix answer has several cases; inspect .cases or select one with .when(condition) or .generic",
        ));
    }
    Ok((body, guards))
}

/// The basis, source matrix, kind and guards for non-spectral subspaces.
pub(crate) fn subspace_fields(
    ctx: &Ctx<'_>,
    e: Expr,
) -> Result<Option<super::spaces::Fields>, Error> {
    let (body, guards) = single(ctx, e)?;
    for head in [SUBSPACE, super::spaces::ROW, super::spaces::COLUMN] {
        if let Some([basis, source]) = args_of(ctx, head, body)? {
            return Ok(Some(super::spaces::Fields {
                basis: *basis,
                source: *source,
                head,
                guards,
            }));
        }
    }
    Ok(None)
}
