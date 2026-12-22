//! Dispatch for rational matrix spectra and decompositions.

mod core;
mod order;

use std::sync::Mutex;

use verin_kernel::{
    BuiltinFunction, Ctx, Error, ErrorKind, Expr, Facts, Integer, NodeView, PendingSpec, Truth,
    Value,
};

use self::core::{Spectrum, SpectrumMemo, evaluate};
use self::order::{Key, Order};
use crate::matrix::{self, split_guards, with_guards};
use crate::operations::{invalid, not_square, rational_matrix};

const SPECTRUM: &str = "eigenvalues";

fn operation(ctx: &Ctx<'_>, name: &str) -> Result<verin_kernel::OperationId, Error> {
    ctx.operation(name)
        .ok_or_else(|| internal("missing spectral dispatch"))
}

fn internal(message: &str) -> Error {
    Error::new(ErrorKind::Internal, message)
}

fn source(ctx: &Ctx<'_>, name: &str, args: &[Value]) -> Result<(Expr, Vec<Expr>), Error> {
    let Some(Value::Expr(matrix)) = args.first() else {
        return Err(invalid("matrix", "expected a matrix"));
    };
    let (value, guards) = split_guards(ctx, ctx.force(*matrix)?)?;
    let rows = matrix::explicit_rows(ctx, name, value)?;
    let width = rows
        .first()
        .map(|&row| matrix::row_entries(ctx, row))
        .transpose()?
        .flatten()
        .map_or(0, <[_]>::len);
    if rows.len() != width {
        return Err(not_square(
            name,
            &matrix::Dense {
                rows: rows.len(),
                columns: width,
                entries: Vec::new(),
            },
        ));
    }
    Ok((value, guards))
}

fn pending(
    ctx: &Ctx<'_>,
    operation_name: &str,
    args: Vec<Value>,
    stop: &'static str,
) -> Result<Expr, Error> {
    ctx.unbounded_pending(
        PendingSpec {
            operation: operation(ctx, operation_name)?,
            arguments: args,
            settings: ctx.settings().clone(),
            facts: Facts::default(),
        },
        stop,
    )
}

fn with_spectrum<T>(
    ctx: &Ctx<'_>,
    source: Expr,
    name: &str,
    body: impl FnOnce(&Ctx<'_>, &Spectrum) -> Result<T, Error>,
) -> Result<T, Error> {
    let memo = pending(
        ctx,
        SPECTRUM,
        vec![Value::Expr(source)],
        "matrix spectrum memo",
    )?;
    ctx.with_unbounded::<SpectrumMemo, _>(memo, operation(ctx, SPECTRUM)?, |ctx, _, state| {
        let spectrum = state.get(ctx, || {
            let dense = matrix::read_dense(ctx, name, source)?;
            rational_matrix(ctx, &dense)?.ok_or_else(|| {
                invalid(
                    "matrix",
                    "this spectral operation currently needs exact rational entries",
                )
            })
        })?;
        body(ctx, &spectrum)
    })?
    .ok_or_else(|| internal("missing matrix spectrum memo"))
}

pub(crate) fn eigenvalues(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    source(ctx, SPECTRUM, args)?;
    Order::parse(ctx, &args[1..])?;
    Ok(Value::Expr(pending(
        ctx,
        SPECTRUM,
        args.to_vec(),
        "sequence indexing",
    )?))
}

#[derive(Default)]
struct ViewMemo {
    prefix: Mutex<Option<(usize, Vec<Expr>)>>,
}

fn prefix(ctx: &Ctx<'_>, view: Expr, take: usize) -> Result<Vec<Expr>, Error> {
    ctx.with_unbounded::<ViewMemo, _>(view, operation(ctx, SPECTRUM)?, |ctx, spec, state| {
        if !ctx.recording() {
            let cache = state.prefix.lock().unwrap_or_else(|e| e.into_inner());
            if let Some((previous, values)) = cache.as_ref()
                && (*previous >= take || *previous > values.len())
            {
                return Ok(values.iter().take(take).copied().collect());
            }
        }
        let (matrix, guards) = source(ctx, SPECTRUM, &spec.arguments)?;
        let order = Order::parse(ctx, &spec.arguments[1..])?;
        if take == 0 {
            return Ok(Vec::new());
        }
        // A score order already compares every distinct candidate. Keep
        // that complete ordering instead of sorting it again on each index.
        let computed = if order.key == Key::Value {
            take
        } else {
            usize::MAX
        };
        let values = with_spectrum(ctx, matrix, SPECTRUM, |ctx, spectrum| {
            order.prefix(ctx, spectrum, computed)
        })?;
        let mut values: Vec<_> = values
            .into_iter()
            .map(|e| with_guards(ctx, e, &guards))
            .collect::<Result<_, _>>()?;
        if !ctx.recording() {
            let mut cache = state.prefix.lock().unwrap_or_else(|e| e.into_inner());
            if cache
                .as_ref()
                .is_none_or(|(previous, _)| *previous < computed)
            {
                *cache = Some((computed, values.clone()));
            }
        }
        values.truncate(take);
        Ok(values)
    })?
    .ok_or_else(|| invalid("sequence", "expected an eigenvalue sequence"))
}

fn length(ctx: &Ctx<'_>, sequence: Expr) -> Result<usize, Error> {
    if let Some(length) =
        ctx.with_unbounded::<ViewMemo, _>(sequence, operation(ctx, SPECTRUM)?, |ctx, spec, _| {
            let (matrix, _) = source(ctx, SPECTRUM, &spec.arguments)?;
            let order = Order::parse(ctx, &spec.arguments[1..])?;
            with_spectrum(ctx, matrix, SPECTRUM, |ctx, spectrum| {
                order.length(ctx, spectrum)
            })
        })?
    {
        return Ok(length);
    }
    let (parts, _) = fields(ctx, sequence, "math_sequence")?;
    Ok(tuple(ctx, parts[0])?.len())
}

pub(crate) fn is_diagonalizable(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let name = "is_diagonalizable";
    let (matrix, guards) = source(ctx, name, args)?;
    let dense = matrix::read_dense(ctx, name, matrix)?;
    if !guards.is_empty() || rational_matrix(ctx, &dense)?.is_none() {
        return Ok(Value::Truth(Truth::Unknown));
    }
    with_spectrum(ctx, matrix, name, |ctx, spectrum| {
        for factor in &spectrum.factors {
            if factor.multiplicity > 1
                && factor.chains(ctx, &spectrum.matrix, false)?.len() != factor.multiplicity
            {
                return Ok(Value::Truth(Truth::False));
            }
        }
        Ok(Value::Truth(Truth::True))
    })
}

pub(crate) fn eigenvectors(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let name = "eigenvectors";
    let (matrix, guards) = source(ctx, name, args)?;
    with_spectrum(ctx, matrix, name, |ctx, spectrum| {
        let mut results = Vec::new();
        for factor in &spectrum.factors {
            let chains = factor.chains(ctx, &spectrum.matrix, false)?;
            for index in 0..factor.degree() {
                let lambda = factor.eigenvalue(ctx, index)?;
                let basis: Vec<_> = chains
                    .iter()
                    .map(|chain| {
                        let entries = chain[0]
                            .iter()
                            .map(|e| evaluate(ctx, e, lambda))
                            .collect::<Result<Vec<_>, _>>()?;
                        matrix::build(ctx, entries.len(), 1, &entries)
                    })
                    .collect::<Result<_, Error>>()?;
                let multiplicity = ctx.integer(Integer::from_u64(factor.multiplicity as u64))?;
                let basis = ctx.construct_builtin(BuiltinFunction::Tuple, &basis)?;
                let space = ctx.construct(
                    result_head(ctx, "eigenspace")?,
                    &[lambda, multiplicity, basis, matrix],
                )?;
                results.push(Value::Expr(with_guards(ctx, space, &guards)?));
            }
        }
        Ok(Value::List(results))
    })
}

pub(crate) fn diagonalize(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    decompose(ctx, args, false)
}

pub(crate) fn jordan_form(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    decompose(ctx, args, true)
}

fn decomposition(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let [matrix, Value::Text(kind), over] = args else {
        return Err(invalid("kind", "use eigen or jordan"));
    };
    let jordan = match kind.as_str() {
        "eigen" => false,
        "jordan" => true,
        _ => return Err(invalid("kind", "use eigen or jordan")),
    };
    decompose(ctx, &[matrix.clone(), over.clone()], jordan)
}

fn decompose(ctx: &Ctx<'_>, args: &[Value], jordan: bool) -> Result<Value, Error> {
    let name = if jordan { "jordan_form" } else { "diagonalize" };
    let (matrix, guards) = source(ctx, name, args)?;
    let over = args.get(1).cloned().unwrap_or(Value::Nothing);
    let order = Order::parse(
        ctx,
        &[
            over,
            Value::Nothing,
            Value::Nothing,
            Value::Nothing,
            Value::Nothing,
        ],
    )?;
    with_spectrum(ctx, matrix, name, |ctx, spectrum| {
        let n = spectrum.matrix.rows;
        let zero = ctx.integer(Integer::ZERO)?;
        let one = ctx.integer(Integer::ONE)?;
        let mut change_of_basis = vec![zero; n * n];
        let mut normal = vec![zero; n * n];
        let mut column = 0;
        for factor in &spectrum.factors {
            if order.real_only
                && verin_algebraic_numbers::real_embedding_count(ctx, &factor.polynomial)?
                    != factor.degree()
            {
                let kind = if jordan {
                    ErrorKind::Undefined { condition: None }
                } else {
                    ErrorKind::NotDiagonalizable
                };
                return Err(Error::new(
                    kind,
                    "the matrix has non-real eigenvalues; use over=Complexes",
                ));
            }
            let chains = factor.chains(ctx, &spectrum.matrix, jordan)?;
            if !jordan && chains.len() != factor.multiplicity {
                return Err(Error::new(
                    ErrorKind::NotDiagonalizable,
                    "the matrix has fewer independent eigenvectors than its dimension; use jordan_form",
                ));
            }
            for index in 0..factor.degree() {
                let lambda = factor.eigenvalue(ctx, index)?;
                for chain in &chains {
                    for (offset, vector) in chain.iter().enumerate() {
                        ctx.run().check()?;
                        if column >= n {
                            return Err(internal("too many spectral basis columns"));
                        }
                        normal[column * n + column] = lambda;
                        if offset > 0 {
                            normal[(column - 1) * n + column] = one;
                        }
                        for (row, entry) in vector.iter().enumerate() {
                            change_of_basis[row * n + column] = evaluate(ctx, entry, lambda)?;
                        }
                        column += 1;
                    }
                }
            }
        }
        if column != n {
            return Err(internal("incomplete spectral basis"));
        }
        let basis = matrix::build(ctx, n, n, &change_of_basis)?;
        let normal = matrix::build(ctx, n, n, &normal)?;
        let head = result_head(
            ctx,
            if jordan {
                "jordan_decomposition"
            } else {
                "eigen_decomposition"
            },
        )?;
        let result = ctx.construct(head, &[basis, normal])?;
        Ok(Value::Expr(with_guards(ctx, result, &guards)?))
    })
}

fn result_head(ctx: &Ctx<'_>, name: &str) -> Result<verin_kernel::FunctionId, Error> {
    ctx.registry()
        .function(name)
        .ok_or_else(|| internal("missing spectral result function"))
}

fn fields<'a>(ctx: &Ctx<'a>, object: Expr, head: &str) -> Result<(&'a [Expr], Vec<Expr>), Error> {
    let (object, guards) = split_guards(ctx, object)?;
    if let NodeView::Call {
        function,
        arguments,
    } = ctx.view(object)?
        && function == result_head(ctx, head)?
    {
        return Ok((arguments, guards));
    }
    Err(invalid(
        "result",
        "expected the matching spectral result type",
    ))
}

pub(crate) fn register(
    builder: &mut verin_kernel::RegistryBuilder,
) -> Result<(), verin_kernel::RegistrationError> {
    use verin_kernel::{Decorations, FunctionDescriptor, FunctionProperties};
    for (name, arity) in [
        ("math_sequence", 1),
        ("eigenspace", 4),
        ("eigen_decomposition", 2),
        ("jordan_decomposition", 2),
    ] {
        builder.function(FunctionDescriptor {
            name: name.into(),
            decorations: Decorations::default(),
            arity: Some(arity),
            properties: FunctionProperties::default(),
            construct: None,
            facts: None,
        })?;
    }
    builder.operation("eigenvalues", eigenvalues)?;
    builder.operation("eigenvectors", eigenvectors)?;
    builder.operation("diagonalize", diagonalize)?;
    builder.operation("jordan_form", jordan_form)?;
    builder.operation("decomposition", decomposition)?;
    builder.operation("is_diagonalizable", is_diagonalizable)?;
    builder.operation_with_structural_query("math_sequence_prefix", |ctx, args| {
        let count = crate::operations::size(args, 1, "count")?;
        values(ctx, receiver(args)?, count)
            .map(|list| Value::List(list.into_iter().map(Value::Expr).collect()))
    })?;
    builder.operation_with_structural_query("math_sequence_length", |ctx, args| {
        let length = length(ctx, receiver(args)?)?;
        Ok(crate::operations::integer_value(length))
    })?;
    builder.operation_with_structural_query("minimum", |ctx, args| extreme(ctx, args, false))?;
    builder.operation_with_structural_query("maximum", |ctx, args| extreme(ctx, args, true))?;
    builder.operation("contains", contains_vector)?;
    builder.operation("decomposition.solve", solve)?;
    builder.operation("eigenvalue", |ctx, args| {
        factor_value(ctx, args, "eigenspace", 0)
    })?;
    builder.operation("algebraic_multiplicity", |ctx, args| {
        factor_value(ctx, args, "eigenspace", 1)
    })?;
    builder.operation("basis", |ctx, args| {
        let (parts, guards) = fields(ctx, receiver(args)?, "eigenspace")?;
        let basis = tuple(ctx, parts[2])?
            .iter()
            .map(|&e| with_guards(ctx, e, &guards).map(Value::Expr))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Value::List(basis))
    })?;
    builder.operation("dimension", |ctx, args| {
        let (parts, guards) = fields(ctx, receiver(args)?, "eigenspace")?;
        let dimension = ctx.integer(Integer::from_u64(tuple(ctx, parts[2])?.len() as u64))?;
        Ok(Value::Expr(with_guards(ctx, dimension, &guards)?))
    })?;
    builder.operation("eigenvector_matrix", |ctx, args| {
        factor_value(ctx, args, "eigen_decomposition", 0)
    })?;
    builder.operation("diagonal_matrix", |ctx, args| {
        factor_value(ctx, args, "eigen_decomposition", 1)
    })?;
    builder.operation("jordan_p", |ctx, args| {
        factor_value(ctx, args, "jordan_decomposition", 0)
    })?;
    builder.operation("jordan_j", |ctx, args| {
        factor_value(ctx, args, "jordan_decomposition", 1)
    })?;
    Ok(())
}

fn receiver(args: &[Value]) -> Result<Expr, Error> {
    if let Some(Value::Expr(e)) = args.first() {
        return Ok(*e);
    }
    Err(invalid("receiver", "expected an expression receiver"))
}

fn tuple<'a>(ctx: &Ctx<'a>, e: Expr) -> Result<&'a [Expr], Error> {
    if let NodeView::Call {
        function,
        arguments,
    } = ctx.view(e)?
        && function == BuiltinFunction::Tuple.id()
    {
        return Ok(arguments);
    }
    Err(invalid("entries", "expected a tuple of spectral entries"))
}

fn factor_value(ctx: &Ctx<'_>, args: &[Value], head: &str, index: usize) -> Result<Value, Error> {
    let (parts, guards) = fields(ctx, receiver(args)?, head)?;
    Ok(Value::Expr(with_guards(ctx, parts[index], &guards)?))
}

fn values(ctx: &Ctx<'_>, sequence: Expr, take: usize) -> Result<Vec<Expr>, Error> {
    if matches!(ctx.view(sequence)?, NodeView::Pending(_)) {
        return prefix(ctx, sequence, take);
    }
    let (parts, guards) = fields(ctx, sequence, "math_sequence")?;
    tuple(ctx, parts[0])?
        .iter()
        .take(take)
        .map(|&e| with_guards(ctx, e, &guards))
        .collect()
}

fn extreme(ctx: &Ctx<'_>, args: &[Value], descending: bool) -> Result<Value, Error> {
    let sequence = receiver(args)?;
    let Some(by) = args.get(1) else {
        return Err(internal("missing sequence extremum order"));
    };
    let value =
        ctx.with_unbounded::<ViewMemo, _>(sequence, operation(ctx, SPECTRUM)?, |ctx, spec, _| {
            let (matrix, guards) = source(ctx, SPECTRUM, &spec.arguments)?;
            let mut options = spec.arguments[1..].to_vec();
            options[1] = by.clone();
            options[2] = Value::Text(
                if descending {
                    "descending"
                } else {
                    "ascending"
                }
                .into(),
            );
            options[3] = Value::Nothing;
            let order = Order::parse(ctx, &options)?;
            with_spectrum(ctx, matrix, SPECTRUM, |ctx, spectrum| {
                let values = order.prefix(ctx, spectrum, 1)?;
                values
                    .first()
                    .map(|&value| with_guards(ctx, value, &guards))
                    .transpose()
            })
        })?;
    let value = if let Some(value) = value {
        value
    } else {
        let (parts, guards) = fields(ctx, sequence, "math_sequence")?;
        let order = Order::parse(
            ctx,
            &[
                Value::Nothing,
                by.clone(),
                Value::Text(
                    if descending {
                        "descending"
                    } else {
                        "ascending"
                    }
                    .into(),
                ),
                Value::Nothing,
                Value::Nothing,
            ],
        )?;
        let mut best = None;
        for &item in tuple(ctx, parts[0])? {
            let score = order.score_value(ctx, item)?;
            if match best {
                Some((_, previous)) => order.compare(ctx, score, previous)?.is_lt(),
                None => true,
            } {
                best = Some((item, score));
            }
        }
        best.map(|(item, _)| with_guards(ctx, item, &guards))
            .transpose()?
    };
    value.map(Value::Expr).ok_or_else(|| {
        Error::new(
            ErrorKind::Undefined { condition: None },
            "an empty sequence has no extremum",
        )
    })
}

fn contains_vector(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let (space, guards) = fields(ctx, receiver(args)?, "eigenspace")?;
    let Some(Value::Expr(vector)) = args.get(1) else {
        return Err(invalid("vector", "expected a column vector"));
    };
    let (column, mut vector_guards) = split_guards(ctx, ctx.force(*vector)?)?;
    let dense = matrix::read_dense(ctx, "contains", column)?;
    let matrix = matrix::read_dense(ctx, "contains", space[3])?;
    if dense.columns != 1 || dense.rows != matrix.rows {
        return Err(invalid(
            "vector",
            "expected a column vector with the eigenspace's ambient dimension",
        ));
    }
    let multiply = operation(ctx, "matrix_multiply")?;
    let Value::Expr(left) = ctx.call(multiply, &[Value::Expr(space[3]), Value::Expr(column)])?
    else {
        return Err(internal(
            "matrix-vector product did not return an expression",
        ));
    };
    let Value::Expr(right) = ctx.call(multiply, &[Value::Expr(space[0]), Value::Expr(column)])?
    else {
        return Err(internal(
            "scalar-vector product did not return an expression",
        ));
    };
    let left = matrix::read_dense(ctx, "contains", left)?;
    let right = matrix::read_dense(ctx, "contains", right)?;
    let equalities = left
        .entries
        .into_iter()
        .zip(right.entries)
        .map(|(a, b)| ctx.construct_builtin(BuiltinFunction::Equal, &[a, b]))
        .collect::<Result<Vec<_>, _>>()?;
    let condition = ctx.construct_builtin(BuiltinFunction::And, &equalities)?;
    vector_guards.extend(guards);
    Ok(Value::Expr(with_guards(ctx, condition, &vector_guards)?))
}

fn solve(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let (value, guards) = split_guards(ctx, receiver(args)?)?;
    let NodeView::Call {
        function,
        arguments: [basis, normal],
    } = ctx.view(value)?
    else {
        return Err(invalid(
            "decomposition",
            "expected an eigen or Jordan decomposition",
        ));
    };
    if function != result_head(ctx, "eigen_decomposition")?
        && function != result_head(ctx, "jordan_decomposition")?
    {
        return Err(invalid(
            "decomposition",
            "expected an eigen or Jordan decomposition",
        ));
    }
    let Some(Value::Expr(right)) = args.get(1) else {
        return Err(invalid("right_side", "expected a right-side matrix"));
    };
    let solve = operation(ctx, "linear_solve")?;
    let transformed = ctx.call(solve, &[Value::Expr(*basis), Value::Expr(*right)])?;
    let solution = ctx.call(solve, &[Value::Expr(*normal), transformed])?;
    let multiply = operation(ctx, "matrix_multiply")?;
    let Value::Expr(result) = ctx.call(multiply, &[Value::Expr(*basis), solution])? else {
        return Err(internal("decomposition solve did not return a matrix"));
    };
    Ok(Value::Expr(with_guards(ctx, result, &guards)?))
}
