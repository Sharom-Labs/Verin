//! Exact invertible affine maps. Covectors use the inverse transpose.

use super::*;
use crate::matrix;
use crate::operations::{arithmetic, determinant, inverse};

const AFFINE: &str = "affine_transform";
const MIRROR: &str = "reflection_normal";

static ROWS: [N; 15] = [
    N::new(AFFINE, 2, affine, metadata),
    N::operation("affine_transform.inverse", inverse_operation, 0),
    N::operation("affine_transform.linear", linear_operation, 0),
    N::operation(
        "affine_transform.to_homogeneous_matrix",
        homogeneous_operation,
        0,
    ),
    N::operation("affine_transform.translation", translation_operation, 0),
    N::operation("affine_transform_apply", apply_operation, 0),
    N::operation("transform_apply_collection", apply_collection, 0),
    N::operation("reflection", reflection, 0),
    N::head(MIRROR, 1).with_metadata(mirror_metadata),
    N::operation("rigid_transform.linear", linear_operation, 0),
    N::operation(
        "rigid_transform.to_homogeneous_matrix",
        homogeneous_operation,
        0,
    ),
    N::operation("rotation.to_homogeneous_matrix", homogeneous_operation, 0),
    N::operation("rotation.translation", translation_operation, 0),
    N::operation("scaling", scaling, 0),
    N::operation("scaling.along", along, 0),
];
pub(crate) const NOTATIONS: StaticNotations = StaticNotations::new(&ROWS);

fn metadata(_: &str) -> NotationMetadata {
    NotationMetadata {
        construct: Some(validate),
        facts: Some(frames::rigid_facts),
        properties: &[],
    }
}

fn validate(c: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let [linear, shift] = *c.arguments() else {
        unreachable!()
    };
    let ctx = c.ctx();
    let dense = matrix::read_dense(ctx, "linear", linear)?;
    let (t, mut guards) = entries(ctx, shift, VECTOR)?;
    if !dense.is_square() || dense.rows == 0 || dense.rows != t.len() {
        return Err(invalid(
            "linear",
            "give a nonempty square matrix matching the translation",
        ));
    }
    let real = make(ctx, "Reals", &[])?;
    for &x in dense.entries.iter().chain(t.iter()) {
        operations::require(
            ctx,
            ctx.construct_builtin(F::Element, &[x, real])?,
            &mut guards,
            "transform",
            "give real affine coefficients",
        )?;
    }
    let det = determinant::determinant_of(ctx, &dense)?;
    operations::require(
        ctx,
        ctx.construct_builtin(F::NotEqual, &[det, ctx.integer(Integer::ZERO)?])?,
        &mut guards,
        "linear",
        "give an invertible linear part",
    )?;
    for condition in guards {
        c.require(condition);
    }
    Ok(RuleOutcome::Keep)
}

pub(super) fn is_affine(ctx: &Ctx<'_>, value: Expr) -> Result<bool, Error> {
    Ok(frames::node_args(ctx, value, AFFINE)?.is_some()
        || frames::node_args(ctx, value, MIRROR)?.is_some())
}

fn affine(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    Ok(Value::Expr(make(
        ctx,
        AFFINE,
        &[
            expression("linear", args, 0)?,
            expression("translation", args, 1)?,
        ],
    )?))
}

fn zeros(ctx: &Ctx<'_>, n: usize) -> Result<Expr, Error> {
    let zero = ctx.integer(Integer::ZERO)?;
    let mut values = Vec::new();
    for _ in 0..n {
        ctx.check()?;
        values.push(zero);
    }
    make(ctx, VECTOR, &values)
}

fn parts(ctx: &Ctx<'_>, transform: Expr) -> Result<(Expr, Expr, Vec<Expr>), Error> {
    let (value, guards) = split_guards(ctx, ctx.force(transform)?)?;
    if let Some(&[normal]) = frames::node_args(ctx, value, MIRROR)? {
        let (m, extra) = rank_one(ctx, normal, ctx.integer(Integer::from_i64(-1))?)?;
        let n = matrix::read_dense(ctx, "linear", m)?.rows;
        let mut guards = guards;
        guards.extend(extra);
        return Ok((m, zeros(ctx, n)?, guards));
    }
    if let Some(&[m, t]) = frames::node_args(ctx, value, AFFINE)? {
        return Ok((m, t, guards));
    }
    if let Some(&[r, t]) = frames::node_args(ctx, value, frames::RIGID)? {
        return Ok((rotations::matrix_of(ctx, r)?, t, guards));
    }
    Ok((
        rotations::matrix_of(ctx, value)?,
        zeros(ctx, rotations::dimension(ctx, value)?)?,
        guards,
    ))
}

fn linear_operation(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let (m, _, guards) = parts(ctx, expression("transform", args, 0)?)?;
    Ok(Value::Expr(ctx.guarded(m, &guards)?))
}

fn translation_operation(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let (_, t, guards) = parts(ctx, expression("transform", args, 0)?)?;
    Ok(Value::Expr(ctx.guarded(t, &guards)?))
}

fn homogeneous_operation(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let (m, t, mut guards) = parts(ctx, expression("transform", args, 0)?)?;
    let (m, extra) = split_guards(ctx, m)?;
    guards.extend(extra);
    let dense = matrix::read_dense(ctx, "linear", m)?;
    let (shift, extra) = entries(ctx, t, VECTOR)?;
    guards.extend(extra);
    let n = dense.rows;
    let zero = ctx.integer(Integer::ZERO)?;
    let one = ctx.integer(Integer::ONE)?;
    let mut values = Vec::new();
    for (i, &item) in shift.iter().enumerate() {
        ctx.check()?;
        values.extend((0..n).map(|j| dense.entry(i, j)));
        values.push(item);
    }
    values.extend(std::iter::repeat_n(zero, n));
    values.push(one);
    Ok(Value::Expr(ctx.guarded(
        matrix::build(ctx, n + 1, n + 1, &values)?,
        &guards,
    )?))
}

fn transpose(ctx: &Ctx<'_>, m: Expr) -> Result<Expr, Error> {
    let Value::Expr(out) =
        crate::operations::construction::transpose_operation(ctx, &[Value::Expr(m)])?
    else {
        unreachable!()
    };
    Ok(out)
}

fn matrix_apply(ctx: &Ctx<'_>, m: Expr, value: Expr) -> Result<Expr, Error> {
    let (plain, _) = split_guards(ctx, ctx.force(value)?)?;
    let kind = geometry_kind(ctx, plain)?.ok_or_else(|| {
        invalid(
            "value",
            "apply the transform to a point, vector or covector",
        )
    })?;
    let (values, mut guards) = entries(ctx, value, kind)?;
    let (m, extra) = split_guards(ctx, m)?;
    guards.extend(extra);
    let mut dense = matrix::read_dense(ctx, "linear", m)?;
    if kind == COVECTOR {
        let (inv, extra) = inverse::inverse_of(ctx, &dense)?;
        guards.extend(extra);
        dense = matrix::read_dense(ctx, "linear", transpose(ctx, inv)?)?;
    }
    ctx.guarded(
        make(ctx, kind, &rotations::apply_dense(ctx, &dense, &values)?)?,
        &guards,
    )
}

pub(super) fn apply(ctx: &Ctx<'_>, transform: Expr, value: Expr) -> Result<Expr, Error> {
    let (m, t, guards) = parts(ctx, transform)?;
    let out = matrix_apply(ctx, m, value)?;
    let (plain, _) = split_guards(ctx, out)?;
    let out = if geometry_kind(ctx, plain)? == Some(POINT) {
        frames::add_shift(ctx, out, t, false)?
    } else {
        out
    };
    ctx.guarded(out, &guards)
}

fn apply_operation(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    Ok(Value::Expr(apply(
        ctx,
        expression("transform", args, 0)?,
        expression("value", args, 1)?,
    )?))
}

type ApplicationRows = Vec<Vec<(usize, Expr)>>;

// Discard proven zero coefficients once. Translations, diagonal scales,
// permutations and axis rotations then touch only their nonzero entries.
fn application_rows(ctx: &Ctx<'_>, matrix: &matrix::Dense) -> Result<ApplicationRows, Error> {
    let mut rows = Vec::with_capacity(matrix.rows);
    for i in 0..matrix.rows {
        ctx.check()?;
        let mut row = Vec::new();
        for j in 0..matrix.columns {
            let value = matrix.entry(i, j);
            if !matches!(ctx.view(value)?, NodeView::Integer(n) if n.is_zero()) {
                row.push((j, value));
            }
        }
        rows.push(row);
    }
    Ok(rows)
}

// Prepare the matrix once, and materialize its inverse transpose only if
// the collection actually contains a covector and the map is not orthogonal.
fn apply_collection(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let transform = expression("transform", args, 0)?;
    let Some(Value::List(items)) = args.get(1) else {
        return Err(invalid(
            "values",
            "give a collection of points, vectors or covectors",
        ));
    };
    if items.is_empty() {
        return Ok(Value::List(Vec::new()));
    }
    let (plain, _) = split_guards(ctx, ctx.force(transform)?)?;
    let orthogonal = !is_affine(ctx, plain)? || frames::node_args(ctx, plain, MIRROR)?.is_some();
    let (linear, shift, mut common) = parts(ctx, transform)?;
    let (linear, guards) = split_guards(ctx, linear)?;
    common.extend(guards);
    let dense = matrix::read_dense(ctx, "linear", linear)?;
    let plan = application_rows(ctx, &dense)?;
    let (translation, translation_guards) = entries(ctx, shift, VECTOR)?;
    let mut dual = None;
    let mut result = Vec::with_capacity(items.len());
    for i in 0..items.len() {
        ctx.check()?;
        let value = expression("values", items, i)?;
        let (value, mut guards) = split_guards(ctx, ctx.force(value)?)?;
        let kind = geometry_kind(ctx, value)?.ok_or_else(|| {
            invalid(
                "values",
                "use Point(1, 2, 3) for coordinates, or give a vector or covector",
            )
        })?;
        let (values, extra) = entries(ctx, value, kind)?;
        guards.extend(extra);
        if values.len() != dense.columns {
            return Err(invalid(
                "values",
                "give geometric values of the transform's dimension",
            ));
        }
        let rows = if kind == COVECTOR && !orthogonal {
            if dual.is_none() {
                let (inv, extra) = inverse::inverse_of(ctx, &dense)?;
                let inverse_transpose = matrix::read_dense(ctx, "linear", transpose(ctx, inv)?)?;
                dual = Some((application_rows(ctx, &inverse_transpose)?, extra));
            }
            let (inverse_transpose, extra) = dual.as_ref().expect("initialized above");
            guards.extend(extra.iter().copied());
            inverse_transpose
        } else {
            &plan
        };
        if kind == POINT {
            guards.extend(translation_guards.iter().copied());
        }
        let mut output = Vec::with_capacity(rows.len());
        for (i, row) in rows.iter().enumerate() {
            let coordinate = rotations::sum_products(
                ctx,
                row.iter().map(|&(_, m)| m),
                row.iter().map(|&(j, _)| values[j]),
            )?;
            output.push(if kind == POINT {
                ctx.add(coordinate, translation[i])?
            } else {
                coordinate
            });
        }
        let output = make(ctx, kind, &output)?;
        guards.extend(common.iter().copied());
        result.push(Value::Expr(ctx.guarded(output, &guards)?));
    }
    Ok(Value::List(result))
}

fn classify(ctx: &Ctx<'_>, m: Expr, t: Expr) -> Result<Expr, Error> {
    let (m, mut guards) = split_guards(ctx, m)?;
    let candidate = make(ctx, "rotation_matrix", &[m]);
    match candidate {
        Ok(r) => {
            let (_, required) = split_guards(ctx, r)?;
            if required.iter().all(|condition| guards.contains(condition)) {
                let (values, extra) = entries(ctx, t, VECTOR)?;
                guards.extend(extra);
                let zero = ctx.integer(Integer::ZERO)?;
                let is_zero = values.iter().try_fold(true, |all, &x| {
                    Ok::<_, Error>(
                        all && verin_core_functions::decide(
                            ctx,
                            ctx.construct_builtin(F::Equal, &[x, zero])?,
                        )? == Truth::True,
                    )
                })?;
                let out = if is_zero {
                    r
                } else {
                    make(ctx, frames::RIGID, &[r, t])?
                };
                return ctx.guarded(out, &guards);
            }
        }
        Err(error) if matches!(error.kind, ErrorKind::InvalidArgument { .. }) => (),
        Err(error) => return Err(error),
    }
    ctx.guarded(make(ctx, AFFINE, &[m, t])?, &guards)
}

pub(super) fn compose(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Result<Expr, Error> {
    if let (Some(second), Some(first)) = (mirror_normal(ctx, a)?, mirror_normal(ctx, b)?)
        && entries(ctx, first, VECTOR)?.0.len() == 3
        && entries(ctx, second, VECTOR)?.0.len() == 3
    {
        return rotations::from_mirrors(ctx, first, second);
    }
    let (m, t, mut guards) = parts(ctx, a)?;
    let (n, u, extra) = parts(ctx, b)?;
    guards.extend(extra);
    let Value::Expr(linear) =
        arithmetic::matrix_multiply_operation(ctx, &[Value::Expr(m), Value::Expr(n)])?
    else {
        unreachable!()
    };
    let t = frames::add_shift(ctx, matrix_apply(ctx, m, u)?, t, false)?;
    ctx.guarded(classify(ctx, linear, t)?, &guards)
}

fn inverse_operation(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let (m, t, mut guards) = parts(ctx, expression("transform", args, 0)?)?;
    let (m, extra) = split_guards(ctx, m)?;
    guards.extend(extra);
    let (m, extra) = inverse::inverse_of(ctx, &matrix::read_dense(ctx, "linear", m)?)?;
    guards.extend(extra);
    let t = matrix_apply(ctx, m, t)?;
    let (t, extra) = entries(ctx, t, VECTOR)?;
    guards.extend(extra);
    let values = t
        .iter()
        .map(|&v| negate(ctx, v))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(Value::Expr(ctx.guarded(
        classify(ctx, m, make(ctx, VECTOR, &values)?)?,
        &guards,
    )?))
}

fn center(ctx: &Ctx<'_>, m: Expr, about: Option<&Value>) -> Result<Expr, Error> {
    let (plain, _) = split_guards(ctx, m)?;
    let n = matrix::read_dense(ctx, "linear", plain)?.rows;
    if let Some(Value::Expr(p)) = about {
        let (values, guards) = entries(ctx, *p, POINT)?;
        let p = ctx.guarded(make(ctx, VECTOR, &values)?, &guards)?;
        frames::add_shift(ctx, p, matrix_apply(ctx, m, p)?, true)
    } else {
        zeros(ctx, n)
    }
}

fn real_direction<'w>(
    ctx: &Ctx<'w>,
    direction: Expr,
) -> Result<(Cow<'w, [Expr]>, Vec<Expr>), Error> {
    let (v, mut guards) = entries(ctx, direction, VECTOR)?;
    let zero = ctx.integer(Integer::ZERO)?;
    let real = make(ctx, "Reals", &[])?;
    let norm = rotations::sum_products(ctx, v.iter().copied(), v.iter().copied())?;
    for &x in v.iter() {
        operations::require(
            ctx,
            ctx.construct_builtin(F::Element, &[x, real])?,
            &mut guards,
            "direction",
            "give a real direction",
        )?;
    }
    operations::require(
        ctx,
        ctx.construct_builtin(F::NotEqual, &[norm, zero])?,
        &mut guards,
        "direction",
        "give a nonzero direction",
    )?;
    Ok((v, guards))
}

fn rank_one(ctx: &Ctx<'_>, direction: Expr, k: Expr) -> Result<(Expr, Vec<Expr>), Error> {
    let (v, guards) = real_direction(ctx, direction)?;
    let zero = ctx.integer(Integer::ZERO)?;
    let one = ctx.integer(Integer::ONE)?;
    let norm = rotations::sum_products(ctx, v.iter().copied(), v.iter().copied())?;
    let coefficient = ctx.multiply(
        subtract(ctx, k, one)?,
        ctx.power(norm, ctx.integer(Integer::from_i64(-1))?)?,
    )?;
    let n = v.len();
    let mut items = Vec::new();
    for (i, &x) in v.iter().enumerate() {
        for (j, &y) in v.iter().enumerate() {
            ctx.check()?;
            items.push(ctx.add(
                if i == j { one } else { zero },
                ctx.multiply(coefficient, ctx.multiply(x, y)?)?,
            )?);
        }
    }
    Ok((matrix::build(ctx, n, n, &items)?, guards))
}

fn mirror_metadata(_: &str) -> NotationMetadata {
    NotationMetadata {
        construct: Some(validate_mirror),
        facts: Some(mirror_facts),
        properties: &[],
    }
}

fn mirror_facts(ctx: &Ctx<'_>, _: FunctionId, args: &[Expr]) -> Facts {
    let mut facts = Facts::default();
    if let Some(n) = ctx.facts(args[0]).ok().and_then(|f| {
        f.domain
            .shape
            .as_ref()
            .and_then(|shape| shape.0.first().copied())
    }) {
        facts.domain.shape = Some(Shape(vec![n, n]));
    }
    facts
}

fn validate_mirror(c: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let (_, guards) = real_direction(c.ctx(), c.arguments()[0])?;
    for condition in guards {
        c.require(condition);
    }
    Ok(RuleOutcome::Keep)
}

pub(super) fn mirror(ctx: &Ctx<'_>, normal: Expr) -> Result<Expr, Error> {
    make(ctx, MIRROR, &[normal])
}

pub(super) fn mirror_normal(ctx: &Ctx<'_>, reflection: Expr) -> Result<Option<Expr>, Error> {
    let (plain, guards) = split_guards(ctx, ctx.force(reflection)?)?;
    frames::node_args(ctx, plain, MIRROR)?
        .map(|args| ctx.guarded(args[0], &guards))
        .transpose()
}

fn reflection(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    Ok(Value::Expr(mirror(ctx, expression("normal", args, 0)?)?))
}

fn factor(ctx: &Ctx<'_>, x: Expr, guards: &mut Vec<Expr>) -> Result<(), Error> {
    let zero = ctx.integer(Integer::ZERO)?;
    let real = make(ctx, "Reals", &[])?;
    operations::require(
        ctx,
        ctx.construct_builtin(F::Element, &[x, real])?,
        guards,
        "factors",
        "give real scale factors",
    )?;
    operations::require(
        ctx,
        ctx.construct_builtin(F::NotEqual, &[x, zero])?,
        guards,
        "factors",
        "give nonzero scale factors",
    )
}

fn along(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let k = expression("k", args, 1)?;
    let mut guards = Vec::new();
    factor(ctx, k, &mut guards)?;
    let (m, extra) = rank_one(ctx, expression("direction", args, 0)?, k)?;
    guards.extend(extra);
    let translation = center(ctx, m, args.get(2))?;
    let (_, extra) = split_guards(ctx, translation)?;
    guards.extend(extra);
    let out = if verin_core_functions::decide(
        ctx,
        ctx.construct_builtin(F::Equal, &[k, ctx.integer(Integer::ONE)?])?,
    )? == Truth::True
    {
        let n = matrix::read_dense(ctx, "linear", m)?.rows;
        make(
            ctx,
            "rotation_identity",
            &[ctx.integer(Integer::from_u64(n as u64))?],
        )?
    } else {
        make(ctx, AFFINE, &[m, translation])?
    };
    Ok(Value::Expr(ctx.guarded(out, &guards)?))
}

fn scaling(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let (frame, mut guards) = split_guards(ctx, frames::argument(ctx, args.get(1))?)?;
    let child_frame = !head(ctx, frame, WORLD)?;
    let center_dimension = if let Some(Value::Expr(point)) = args.get(2) {
        let (coordinates, extra) = entries(ctx, *point, POINT)?;
        guards.extend(extra);
        Some(coordinates.len())
    } else {
        None
    };
    let factors = match args.first() {
        Some(Value::List(values)) => (0..values.len())
            .map(|i| expression("factors", values, i))
            .collect::<Result<Vec<_>, _>>()?,
        Some(Value::Expr(x)) => match ctx.view(*x)? {
            NodeView::Call {
                function,
                arguments,
            } if function == F::Tuple.id() => arguments.to_vec(),
            _ => vec![
                *x;
                if child_frame {
                    3
                } else {
                    center_dimension.unwrap_or(3)
                }
            ],
        },
        _ => {
            return Err(invalid(
                "factors",
                "give one factor or an ordered tuple of factors",
            ));
        }
    };
    let n = factors.len();
    if child_frame && n != 3 {
        return Err(invalid(
            "factors",
            "give three factors for a three-dimensional frame",
        ));
    }
    if center_dimension.is_some_and(|dimension| dimension != n) {
        return Err(invalid(
            "about",
            "give a fixed point matching the scale factors' dimension",
        ));
    }
    if n == 0 {
        return Err(invalid("factors", "give at least one scale factor"));
    }
    let zero = ctx.integer(Integer::ZERO)?;
    let one = ctx.integer(Integer::ONE)?;
    let mut unit = true;
    for &x in &factors {
        factor(ctx, x, &mut guards)?;
        unit &= verin_core_functions::decide(ctx, ctx.construct_builtin(F::Equal, &[x, one])?)?
            == Truth::True;
    }
    if unit {
        return Ok(Value::Expr(ctx.guarded(
            make(
                ctx,
                "rotation_identity",
                &[ctx.integer(Integer::from_u64(n as u64))?],
            )?,
            &guards,
        )?));
    }
    let mut items = Vec::new();
    for (i, &x) in factors.iter().enumerate() {
        for j in 0..n {
            ctx.check()?;
            items.push(if i == j { x } else { zero });
        }
    }
    let mut m = matrix::build(ctx, n, n, &items)?;
    if child_frame {
        let pose = frames::pose_in(ctx, &[Value::Expr(frame), Value::Nothing])?;
        let Value::Expr(pose) = pose else {
            unreachable!()
        };
        let (r, _, extra) = parts(ctx, pose)?;
        guards.extend(extra);
        let Value::Expr(product) =
            arithmetic::matrix_multiply_operation(ctx, &[Value::Expr(r), Value::Expr(m)])?
        else {
            unreachable!()
        };
        let Value::Expr(product) = arithmetic::matrix_multiply_operation(
            ctx,
            &[Value::Expr(product), Value::Expr(transpose(ctx, r)?)],
        )?
        else {
            unreachable!()
        };
        m = product;
    }
    Ok(Value::Expr(ctx.guarded(
        make(ctx, AFFINE, &[m, center(ctx, m, args.get(2))?])?,
        &guards,
    )?))
}
