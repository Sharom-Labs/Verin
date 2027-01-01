//! Checkers for the linear-algebra operations (`matrix_at_points`): each
//! evaluates the input and the result at sample points, exactly in complex
//! rationals, and confirms the result's defining relation there with an
//! independent elimination:
//!
//! | Operation | At each point where the result's guards hold |
//! |---|---|
//! | `determinant` | equals the determinant by Gauss-Jordan |
//! | `inverse` | `matrix · result = I` |
//! | `linear_solve` | `matrix · result = right_side` (parameters sampled too) |
//! | `row_reduce` | equals the reduced row echelon form at the point |
//! | `rank` | equals the rank at the point |
//! | `pivot_columns` | agree at the point (special rank drops are skipped) |
//! | `null_space` | `matrix · v = 0` for each vector, and the vectors are independent |
//! | `characteristic_polynomial` | equals `det(t·I − matrix)`; exact on the small formal rational fragment |
//! | `matrix_power` | equals the input multiplied out (inverted for a negative exponent) |
//! | `echelon_form`, `row_space`, `column_space` | see `spaces` |
//! | `cofactor`, `cofactor_matrix`, `adjugate` | each cofactor is its minor's signed determinant |
//! | `is_nilpotent` | the condition holds exactly where the `n`-th power is zero |
//!
//! `domain` also visits points where the input is undefined, and refutes a
//! result that has a value there. `pivot_columns` can't be checked this way:
//! its answer is a bare list.
//!
//! A numbers-only matrix has no symbols, so one exact point decides the
//! claim: `VerinProved`. With symbols, agreeing points give
//! `NumericallyChecked`. A box can never supply an exact matrix entry.

pub(crate) mod arithmetic;
mod characteristic;
mod cofactors;
mod domain;
mod nilpotent;
mod power;
mod spaces;

use verin_kernel::{
    BuiltinFunction, Certificate, Ctx, Error, EvidenceLevel, Expr, NodeView, Truth, Value,
};

use super::Checks;
use super::evaluate::{Evaluation, Evaluator};
use super::gaussian::Gaussian;
use super::sampling::{Verdict, check_at_points};
use arithmetic::{PointMatrix, row_reduce};

/// The checker's name, as the declarations spell it.
pub const MATRIX_AT_POINTS: &str = "matrix_at_points";

/// The linear-algebra operations, and the certificate kinds this module
/// checks by name: their payloads are listed in `verin-linear-algebra`'s
/// `certificates` module.
pub(crate) const ADJUGATE: Checks = Checks {
    verified: true,
    operations: &[(
        "adjugate",
        MATRIX_AT_POINTS,
        Some(cofactors::check_adjugate),
    )],
    certificates: &[("adjugate", Some(check_certificate))],
};

// Keep registration order (including certificate kind IDs). General expression
// results still require sampling the indeterminate.
pub(crate) const CHARACTERISTIC: Checks = Checks {
    verified: false,
    operations: &[(
        "characteristic_polynomial",
        MATRIX_AT_POINTS,
        Some(check_characteristic_polynomial),
    )],
    certificates: &[("characteristic_polynomial", Some(check_certificate))],
};

pub(crate) const EXACT: Checks = Checks {
    verified: true,
    operations: &[
        (
            "cofactor",
            MATRIX_AT_POINTS,
            Some(cofactors::check_cofactor),
        ),
        (
            "cofactor_matrix",
            MATRIX_AT_POINTS,
            Some(cofactors::check_cofactor_matrix),
        ),
        (
            "column_space",
            MATRIX_AT_POINTS,
            Some(spaces::check_column_space),
        ),
        ("determinant", MATRIX_AT_POINTS, Some(check_determinant)),
        (
            "echelon_form",
            MATRIX_AT_POINTS,
            Some(spaces::check_echelon_form),
        ),
        ("inverse", MATRIX_AT_POINTS, Some(check_inverse)),
        (
            "is_nilpotent",
            MATRIX_AT_POINTS,
            Some(nilpotent::check_is_nilpotent),
        ),
        ("linear_solve", MATRIX_AT_POINTS, Some(check_linear_solve)),
        (
            "matrix_power",
            MATRIX_AT_POINTS,
            Some(power::check_matrix_power),
        ),
        ("null_space", MATRIX_AT_POINTS, Some(check_null_space)),
        ("pivot_columns", MATRIX_AT_POINTS, Some(check_pivot_columns)),
        ("rank", MATRIX_AT_POINTS, Some(check_rank)),
        ("row_reduce", MATRIX_AT_POINTS, Some(check_row_reduce)),
        ("row_space", MATRIX_AT_POINTS, Some(spaces::check_row_space)),
    ],
    certificates: &[
        ("cofactor", Some(check_certificate)),
        ("cofactor_matrix", Some(check_certificate)),
        ("column_space", Some(check_certificate)),
        ("determinant", Some(check_certificate)),
        ("echelon_form", Some(check_certificate)),
        ("inverse", Some(check_certificate)),
        ("is_nilpotent", Some(check_certificate)),
        ("kernel_vectors", Some(check_certificate)),
        ("linear_solution", Some(check_certificate)),
        ("matrix_power", Some(check_certificate)),
        ("row_reduction", Some(check_certificate)),
        ("row_space", Some(check_certificate)),
    ],
};

/// The rows of an explicit matrix (guards split off first by the caller).
pub(crate) fn rows<'w>(ctx: &Ctx<'w>, e: Expr) -> Result<Option<Vec<&'w [Expr]>>, Error> {
    let Some(function) = ctx.registry().function("matrix") else {
        return Ok(None);
    };
    let NodeView::Call {
        function: head,
        arguments,
    } = ctx.view(e)?
    else {
        return Ok(None);
    };
    if head != function && Some(head) != ctx.registry().function("symmetric_matrix") {
        return Ok(None);
    }
    let packed = head != function;
    let mut rows = Vec::with_capacity(arguments.len());
    for &row in arguments {
        match ctx.view(row)? {
            NodeView::Call {
                function,
                arguments,
            } if function == BuiltinFunction::Tuple.id() => {
                rows.push(arguments);
            }
            _ => return Ok(None),
        }
    }
    if packed {
        if rows.iter().enumerate().any(|(i, row)| row.len() != i + 1) {
            return Ok(None);
        }
        let n = rows.len();
        let mut dense = Vec::with_capacity(n);
        let mut entries = Vec::with_capacity(n);
        for i in 0..n {
            ctx.check()?;
            entries.extend((0..n).map(|j| rows[i.max(j)][i.min(j)]));
            let row = ctx.construct_builtin(BuiltinFunction::Tuple, &entries)?;
            let NodeView::Call { arguments, .. } = ctx.view(row)? else {
                return Ok(None);
            };
            dense.push(arguments);
            entries.clear();
        }
        return Ok(Some(dense));
    }
    Ok(Some(rows))
}

/// What a matrix is at a point.
enum AtPoint {
    Matrix(PointMatrix),
    /// Its guards fail or are unknown here, or an entry is undefined.
    Excluded,
    /// An entry is not an exact complex rational here.
    NotExact,
    /// Not an explicit matrix.
    Unsupported,
}

fn matrix_at(evaluator: &mut Evaluator<'_, '_>, e: Expr) -> Result<AtPoint, Error> {
    let ctx = evaluator.ctx;
    let (value, guards): (Expr, &[Expr]) = match ctx.view(e)? {
        NodeView::Guarded { value, conditions } => (value, conditions),
        _ => (e, &[]),
    };
    if evaluator.all(guards)? != Truth::True {
        return Ok(AtPoint::Excluded);
    }
    let Some(rows) = rows(ctx, value)? else {
        return Ok(AtPoint::Unsupported);
    };
    let columns = rows.first().map_or(0, |row| row.len());
    if rows.iter().any(|row| row.len() != columns) {
        return Ok(AtPoint::Unsupported);
    }
    let mut entries = Vec::with_capacity(rows.len() * columns);
    for row in &rows {
        for &entry in row.iter() {
            match evaluator.value(entry)? {
                Evaluation::Value(value) => entries.push(value),
                Evaluation::Undefined => return Ok(AtPoint::Excluded),
                _ => return Ok(AtPoint::NotExact),
            }
        }
    }
    Ok(AtPoint::Matrix(PointMatrix {
        rows: rows.len(),
        columns,
        entries,
    }))
}

/// The input matrix at a point, or the verdict when there is none.
fn input_at(
    evaluator: &mut Evaluator<'_, '_>,
    e: Expr,
) -> Result<Result<PointMatrix, Verdict>, Error> {
    Ok(match matrix_at(evaluator, e)? {
        AtPoint::Matrix(matrix) => Ok(matrix),
        _ => Err(Verdict::Skip),
    })
}

/// A result at a point where the input is defined: excluded by its own
/// guards skips; anything else unevaluable skips too.
fn output_at(
    evaluator: &mut Evaluator<'_, '_>,
    e: Expr,
) -> Result<Result<PointMatrix, Verdict>, Error> {
    Ok(match matrix_at(evaluator, e)? {
        AtPoint::Matrix(matrix) => Ok(matrix),
        AtPoint::Excluded | AtPoint::NotExact | AtPoint::Unsupported => Err(Verdict::Skip),
    })
}

/// Interpret a standard-frame vector in the orientation required by the
/// checker. Older certificates can still carry an explicit matrix.
fn basis_vector_at(
    evaluator: &mut Evaluator<'_, '_>,
    vector: Expr,
    row: bool,
) -> Result<Result<PointMatrix, Verdict>, Error> {
    let ctx = evaluator.ctx;
    let (body, guards): (Expr, &[Expr]) = match ctx.view(vector)? {
        NodeView::Guarded { value, conditions } => (value, conditions),
        _ => (vector, &[]),
    };
    if let NodeView::Call {
        function,
        arguments,
    } = ctx.view(body)?
        && Some(function) == ctx.registry().function("Vector")
    {
        if evaluator.all(guards)? != Truth::True {
            return Ok(Err(Verdict::Skip));
        }
        let mut entries = Vec::with_capacity(arguments.len());
        for &entry in arguments {
            match scalar_at(evaluator, entry)? {
                Ok(value) => entries.push(value),
                Err(verdict) => return Ok(Err(verdict)),
            }
        }
        let (rows, columns) = if row {
            (1, entries.len())
        } else {
            (entries.len(), 1)
        };
        return Ok(Ok(PointMatrix {
            rows,
            columns,
            entries,
        }));
    }
    output_at(evaluator, vector)
}

/// A scalar result at a point, where its guards hold.
fn scalar_at(
    evaluator: &mut Evaluator<'_, '_>,
    e: Expr,
) -> Result<Result<Gaussian, Verdict>, Error> {
    let ctx = evaluator.ctx;
    let (value, guards): (Expr, &[Expr]) = match ctx.view(e)? {
        NodeView::Guarded { value, conditions } => (value, conditions),
        _ => (e, &[]),
    };
    if evaluator.all(guards)? != Truth::True {
        return Ok(Err(Verdict::Skip));
    }
    Ok(match evaluator.value(value)? {
        Evaluation::Value(value) => Ok(value),
        Evaluation::Undefined => Err(Verdict::Fails),
        _ => Err(Verdict::Skip),
    })
}

fn holds(condition: bool) -> Verdict {
    if condition {
        Verdict::Holds
    } else {
        Verdict::Fails
    }
}

macro_rules! take {
    ($value:expr) => {
        match $value? {
            Ok(value) => value,
            Err(verdict) => return Ok(verdict),
        }
    };
}

/// Runs `property` at points for the roots, and finishes with the
/// operation's claim on refutation.
fn run_check(
    ctx: &Ctx<'_>,
    operation: &str,
    inputs: &[Value],
    output: &Value,
    roots: &[Expr],
    property: impl FnMut(&mut Evaluator<'_, '_>) -> Result<Verdict, Error>,
) -> Result<EvidenceLevel, Error> {
    if let Some((found, result)) = expressions(inputs, output) {
        domain::check(ctx, &found, result, "a matrix result")?;
    }
    let outcome = check_at_points(ctx, roots, property)?;
    super::finish(
        ctx,
        outcome,
        roots,
        || matrix_claim(ctx, operation, inputs, output),
        "a matrix result",
    )
}

/// The claim of a matrix result, as its certificates state it:
/// `tuple(inputs..., output)`.
fn matrix_claim(
    ctx: &Ctx<'_>,
    operation: &str,
    inputs: &[Value],
    output: &Value,
) -> Result<Expr, Error> {
    let Some((mut items, result)) = expressions(inputs, output) else {
        return Err(Error::new(
            verin_kernel::ErrorKind::InvalidArgument {
                parameter: "operation".into(),
            },
            format!("there is no claim for a call of '{operation}' with these values"),
        ));
    };
    items.push(result);
    ctx.claim_call(BuiltinFunction::Tuple, &items)
}

fn expressions(inputs: &[Value], output: &Value) -> Option<(Vec<Expr>, Expr)> {
    let mut found = Vec::with_capacity(inputs.len());
    for input in inputs {
        let Value::Expr(e) = input else {
            return None;
        };
        found.push(*e);
    }
    let Value::Expr(result) = output else {
        return None;
    };
    Some((found, *result))
}

fn check_determinant(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    let Some((found, result)) = expressions(inputs, output) else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let &[matrix] = found.as_slice() else {
        return Ok(EvidenceLevel::Unsupported);
    };
    run_check(
        ctx,
        "determinant",
        inputs,
        output,
        &[matrix, result],
        |evaluator| {
            let run = evaluator.ctx.run();
            let a = take!(input_at(evaluator, matrix));
            // Only square matrices have determinants; `row_reduce` gives
            // 0 for others (B10 in docs/design/checker-extraction.md).
            if a.rows != a.columns {
                return Ok(Verdict::Fails);
            }
            let value = take!(scalar_at(evaluator, result));
            Ok(holds(row_reduce(&a, run)?.determinant == value))
        },
    )
}

fn check_inverse(ctx: &Ctx<'_>, inputs: &[Value], output: &Value) -> Result<EvidenceLevel, Error> {
    let Some((found, result)) = expressions(inputs, output) else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let &[matrix] = found.as_slice() else {
        return Ok(EvidenceLevel::Unsupported);
    };
    run_check(
        ctx,
        "inverse",
        inputs,
        output,
        &[matrix, result],
        |evaluator| {
            let run = evaluator.ctx.run();
            let a = take!(input_at(evaluator, matrix));
            let r = take!(output_at(evaluator, result));
            if a.rows != a.columns || (r.rows, r.columns) != (a.rows, a.columns) {
                return Ok(Verdict::Fails);
            }
            Ok(holds(r.inverse_of(&a, run)?))
        },
    )
}

fn check_linear_solve(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    let Some((found, result)) = expressions(inputs, output) else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let &[matrix, right] = found.as_slice() else {
        return Ok(EvidenceLevel::Unsupported);
    };
    run_check(
        ctx,
        "linear_solve",
        inputs,
        output,
        &[matrix, right, result],
        |evaluator| {
            let run = evaluator.ctx.run();
            let a = take!(input_at(evaluator, matrix));
            let b = take!(input_at(evaluator, right));
            let x = take!(output_at(evaluator, result));
            if a.columns != x.rows || (x.columns, a.rows) != (b.columns, b.rows) {
                return Ok(Verdict::Fails);
            }
            Ok(holds(a.solves(&x, &b, run)?))
        },
    )
}

fn check_row_reduce(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    let (Some(Value::Expr(matrix)), Value::Expr(answer)) = (inputs.first(), output) else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let Some((result, pivots)) = checked_row_reduction_fields(ctx, *answer)? else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let matrix = *matrix;
    run_check(
        ctx,
        "row_reduce",
        inputs,
        output,
        &[matrix, result],
        |evaluator| {
            let run = evaluator.ctx.run();
            let a = take!(input_at(evaluator, matrix));
            let r = take!(output_at(evaluator, result));
            let observed = row_reduce(&a, run)?;
            Ok(holds(observed.reduced == r && observed.pivots == pivots))
        },
    )
}

fn checked_row_reduction_fields(
    ctx: &Ctx<'_>,
    answer: Expr,
) -> Result<Option<(Expr, Vec<usize>)>, Error> {
    let (answer, guards): (Expr, &[Expr]) = match ctx.view(answer)? {
        NodeView::Guarded { value, conditions } => (value, conditions),
        _ => (answer, &[]),
    };
    let NodeView::Call {
        function,
        arguments: [result, pivots],
    } = ctx.view(answer)?
    else {
        return Ok(None);
    };
    if Some(function) != ctx.registry().function("row_reduction") {
        return Ok(None);
    }
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(*pivots)?
    else {
        return Ok(None);
    };
    if function != BuiltinFunction::Tuple.id() {
        return Ok(None);
    }
    let mut claimed = Vec::with_capacity(arguments.len());
    for &p in arguments {
        let NodeView::Integer(p) = ctx.view(p)? else {
            return Ok(None);
        };
        let Some(p) = p.to_i64().and_then(|p| usize::try_from(p).ok()) else {
            return Ok(None);
        };
        claimed.push(p);
    }
    Ok(Some((ctx.guarded(*result, guards)?, claimed)))
}

/// An integer answer must hold at every point where both sides are defined.
/// Piecewise evaluation is not covered by this checker; fail closed.
fn check_rank(ctx: &Ctx<'_>, inputs: &[Value], output: &Value) -> Result<EvidenceLevel, Error> {
    let (Some(Value::Expr(matrix)), Value::Expr(rank)) = (inputs.first(), output) else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let (matrix, rank) = (*matrix, *rank);
    domain::check(ctx, &[matrix], rank, "a rank")?;
    let rank_claim = || ctx.claim_call(BuiltinFunction::Tuple, &[matrix, rank]);
    let outcome = check_at_points(ctx, &[matrix, rank], |evaluator| {
        let run = evaluator.ctx.run();
        let a = take!(input_at(evaluator, matrix));
        let value = take!(scalar_at(evaluator, rank));
        let actual = Gaussian::from_i64(row_reduce(&a, run)?.pivots.len() as i64);
        Ok(holds(value == actual))
    })?;
    super::finish(ctx, outcome, &[matrix, rank], rank_claim, "a rank")
}

fn check_pivot_columns(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    let (Some(Value::Expr(matrix)), Value::List(items)) = (inputs.first(), output) else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let mut claimed = Vec::with_capacity(items.len());
    for item in items {
        let Value::Integer(value) = item else {
            return Ok(EvidenceLevel::Unsupported);
        };
        claimed.push(value.to_i64().unwrap_or(-1));
    }
    let matrix = *matrix;
    let outcome = check_at_points(ctx, &[matrix], |evaluator| {
        let run = evaluator.ctx.run();
        let a = take!(input_at(evaluator, matrix));
        let pivots: Vec<i64> = row_reduce(&a, run)?
            .pivots
            .iter()
            .map(|&p| p as i64)
            .collect();
        Ok(if pivots == claimed {
            Verdict::Holds
        } else if pivots.len() > claimed.len() {
            Verdict::Fails
        } else {
            Verdict::Skip
        })
    })?;
    super::finish(ctx, outcome, &[matrix], || Ok(matrix), "pivot columns")
}

fn check_null_space(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    let (Some(Value::Expr(matrix)), Value::Expr(space)) = (inputs.first(), output) else {
        return Ok(EvidenceLevel::Unsupported);
    };
    domain::check(ctx, &[*matrix], *space, "a null space")?;
    let (space, guards): (Expr, &[Expr]) = match ctx.view(*space)? {
        NodeView::Guarded { value, conditions } => (value, conditions),
        _ => (*space, &[]),
    };
    let NodeView::Call {
        function,
        arguments: [basis, source],
    } = ctx.view(space)?
    else {
        return Ok(EvidenceLevel::Unsupported);
    };
    if Some(function) != ctx.registry().function("subspace") {
        return Ok(EvidenceLevel::Unsupported);
    }
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(*basis)?
    else {
        return Ok(EvidenceLevel::Unsupported);
    };
    if function != BuiltinFunction::Tuple.id() {
        return Ok(EvidenceLevel::Unsupported);
    }
    check_kernel_basis(ctx, *matrix, Some(*source), arguments, guards)
}

fn check_kernel_basis(
    ctx: &Ctx<'_>,
    matrix: Expr,
    source: Option<Expr>,
    vectors: &[Expr],
    guards: &[Expr],
) -> Result<EvidenceLevel, Error> {
    let mut roots = vec![matrix];
    roots.extend(source.filter(|&source| source != matrix));
    roots.extend_from_slice(vectors);
    roots.extend_from_slice(guards);
    let null_claim = || ctx.claim_call(BuiltinFunction::Tuple, &roots);
    let outcome = check_at_points(ctx, &roots, |evaluator| {
        let run = evaluator.ctx.run();
        if evaluator.all(guards)? != Truth::True {
            return Ok(Verdict::Skip);
        }
        let a = take!(input_at(evaluator, matrix));
        // Membership in the space is decided by its source matrix, so that
        // matrix must have the same kernel: here, the same row space.
        if let Some(source) = source.filter(|&source| source != matrix) {
            let space = take!(output_at(evaluator, source));
            if space.columns != a.columns || !same_row_space(&a, &space, run)? {
                return Ok(Verdict::Fails);
            }
        }
        let mut columns = Vec::with_capacity(vectors.len());
        for &vector in vectors {
            let v = take!(basis_vector_at(evaluator, vector, false));
            if v.columns != 1 || v.rows != a.columns {
                return Ok(Verdict::Fails);
            }
            if !a.multiply(&v, run)?.is_zero() {
                return Ok(Verdict::Fails);
            }
            columns.push(v);
        }
        // The claimed basis spans at every tested point satisfying its guards.
        let stacked = PointMatrix {
            rows: columns.len(),
            columns: a.columns,
            entries: columns.into_iter().flat_map(|v| v.entries).collect(),
        };
        Ok(if crate::core::matrix::kernel_size(a, stacked, run)? {
            Verdict::Holds
        } else {
            Verdict::Fails
        })
    })?;
    super::finish(ctx, outcome, &roots, null_claim, "a null space basis")
}

/// Whether two matrices with equally many columns have the same row space
/// (so the same kernel): equal nonzero rows in reduced form.
fn same_row_space(
    a: &PointMatrix,
    b: &PointMatrix,
    run: &verin_execution::Run,
) -> Result<bool, Error> {
    let (a, b) = (row_reduce(a, run)?, row_reduce(b, run)?);
    let used = a.pivots.len() * a.reduced.columns;
    Ok(a.pivots == b.pivots && a.reduced.entries[..used] == b.reduced.entries[..used])
}

fn check_characteristic_polynomial(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    let Some((found, result)) = expressions(inputs, output) else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let &[matrix, variable] = found.as_slice() else {
        return Ok(EvidenceLevel::Unsupported);
    };
    if !matches!(ctx.view(variable)?, NodeView::Symbol(_)) {
        return Ok(EvidenceLevel::Unsupported);
    }
    if matches!(ctx.view(matrix)?, NodeView::Call { function, .. }
        if Some(function) == ctx.registry().function("matrix_in_ring"))
    {
        return characteristic::check_formal(ctx, inputs, output, matrix, variable, result);
    }
    run_check(
        ctx,
        "characteristic_polynomial",
        inputs,
        output,
        &[matrix, variable, result],
        |evaluator| {
            let a = take!(input_at(evaluator, matrix));
            if a.rows != a.columns {
                return Ok(Verdict::Fails);
            }
            let Evaluation::Value(t) = evaluator.value(variable)? else {
                return Ok(Verdict::Skip);
            };
            let value = take!(scalar_at(evaluator, result));
            Ok(holds(
                characteristic::shifted_determinant(evaluator.ctx, &a, &t)? == value,
            ))
        },
    )
}

/// Checks a linear-algebra certificate by its kind's name and its payload.
fn check_certificate(ctx: &Ctx<'_>, certificate: &Certificate) -> Result<EvidenceLevel, Error> {
    let Some(descriptor) = ctx.registry().certificate_kind_descriptor(certificate.kind) else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let payload = certificate.payload.as_slice();
    let values = |items: &[Expr]| items.iter().map(|&e| Value::Expr(e)).collect::<Vec<_>>();
    match (descriptor.name.as_str(), payload) {
        ("determinant", [matrix, value]) => {
            check_determinant(ctx, &values(&[*matrix]), &Value::Expr(*value))
        }
        ("inverse", [matrix, inverse]) => {
            check_inverse(ctx, &values(&[*matrix]), &Value::Expr(*inverse))
        }
        ("linear_solution", [matrix, right, solution]) => {
            check_linear_solve(ctx, &values(&[*matrix, *right]), &Value::Expr(*solution))
        }
        ("row_reduction", [matrix, reduced]) => {
            check_row_reduce(ctx, &values(&[*matrix]), &Value::Expr(*reduced))
        }
        ("row_reduction", [matrix, reduced, transform]) => {
            check_transform(ctx, *matrix, *reduced, *transform)
        }
        ("kernel_vectors", [matrix, vectors @ ..]) => {
            check_kernel_basis(ctx, *matrix, None, vectors, &[])
        }
        ("characteristic_polynomial", [matrix, variable, polynomial]) => {
            check_characteristic_polynomial(
                ctx,
                &values(&[*matrix, *variable]),
                &Value::Expr(*polynomial),
            )
        }
        ("matrix_power", _) => power::check_payload(ctx, payload),
        ("echelon_form", [matrix, result]) => spaces::check_echelon(ctx, *matrix, *result),
        ("row_space", [matrix, vectors @ ..]) => spaces::check_basis(ctx, *matrix, vectors, true),
        ("column_space", [matrix, vectors @ ..]) => {
            spaces::check_basis(ctx, *matrix, vectors, false)
        }
        ("cofactor", _) => cofactors::check_cofactor_payload(ctx, payload),
        ("cofactor_matrix", [matrix, result]) => {
            cofactors::check_cofactors(ctx, *matrix, *result, true)
        }
        ("adjugate", [matrix, result]) => cofactors::check_cofactors(ctx, *matrix, *result, false),
        ("is_nilpotent", [matrix, condition]) => nilpotent::check(ctx, *matrix, *condition),
        _ => Ok(EvidenceLevel::Failed),
    }
}

/// `transform · matrix = reduced` with `transform` invertible, and
/// `reduced` the reduced row echelon form.
fn check_transform(
    ctx: &Ctx<'_>,
    matrix: Expr,
    reduced: Expr,
    transform: Expr,
) -> Result<EvidenceLevel, Error> {
    let roots = [matrix, reduced, transform];
    let (reduced, pivots) = match checked_row_reduction_fields(ctx, reduced)? {
        Some((entries, pivots)) => (entries, Some(pivots)),
        // Older certificates prove only the reduced matrix, not a pivot list.
        None => (reduced, None),
    };
    let evaluation_roots = [matrix, reduced, transform];
    let transform_claim = || ctx.claim_call(BuiltinFunction::Tuple, &roots);
    let outcome = check_at_points(ctx, &evaluation_roots, |evaluator| {
        let run = evaluator.ctx.run();
        let a = take!(input_at(evaluator, matrix));
        let r = take!(output_at(evaluator, reduced));
        let t = take!(output_at(evaluator, transform));
        if t.columns != a.rows || t.rows != t.columns {
            return Ok(Verdict::Fails);
        }
        let invertible = !row_reduce(&t, run)?.determinant.is_zero();
        let observed = row_reduce(&r, run)?;
        let correct = observed.reduced == r
            && pivots
                .as_ref()
                .is_none_or(|claimed| *claimed == observed.pivots);
        Ok(holds(invertible && correct && t.solves(&a, &r, run)?))
    })?;
    super::finish(ctx, outcome, &roots, transform_claim, "a row reduction")
}
