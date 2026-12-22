//! Exact rotations, stored by their validated construction. A product or
//! inverse retains its operands instead of requiring a fresh symbolic proof
//! that the resulting matrix is orthogonal.

use super::*;
use crate::matrix::{self, Dense};

mod conversions;
pub(super) use conversions::{from_mirrors, vector_slerp};

const AXIS_ANGLE: &str = "rotation_axis_angle";
const IDENTITY: &str = "rotation_identity";
const INVERSE: &str = "rotation_inverse";
const MATRIX: &str = "rotation_matrix";
const PLANAR: &str = "rotation_planar";
const PRODUCT: &str = "rotation_product";
const QUATERNION: &str = "rotation_quaternion";

static ROWS: [N; 26] = [
    N::operation("rotation.angle", conversions::angle, 0),
    N::operation("rotation.axis", conversions::axis, 0),
    N::operation("rotation.axis_angle", axis_angle, 0),
    N::operation("rotation.euler", euler, 0),
    N::operation(
        "rotation.from_reflections",
        conversions::from_reflections,
        0,
    ),
    N::operation("rotation.from_to", from_to, 0),
    N::operation(
        "rotation.identity",
        |ctx, args| unary(ctx, args, IDENTITY),
        0,
    ),
    N::operation("rotation.inverse", |ctx, args| unary(ctx, args, INVERSE), 0),
    N::operation("rotation.linear", to_matrix, 0),
    N::operation("rotation.matrix", |ctx, args| unary(ctx, args, MATRIX), 0),
    N::operation("rotation.planar", |ctx, args| unary(ctx, args, PLANAR), 0),
    N::operation("rotation.quaternion", quaternion, 0),
    N::operation("rotation.slerp", conversions::slerp, 0),
    N::operation("rotation.to_axis_angle", conversions::to_axis_angle, 0),
    N::operation("rotation.to_euler", conversions::to_euler, 0),
    N::operation("rotation.to_matrix", to_matrix, 0),
    N::operation("rotation.to_quaternion", conversions::to_quaternion, 0),
    N::operation("rotation.to_reflections", conversions::to_reflections, 0),
    N::operation("rotation_apply", apply_operation, 0),
    N::head(AXIS_ANGLE, 2).with_metadata(metadata),
    N::head(IDENTITY, 1).with_metadata(metadata),
    N::head(INVERSE, 1).with_metadata(metadata),
    N::head(MATRIX, 1).with_metadata(metadata),
    N::head(PLANAR, 1).with_metadata(metadata),
    N::head(PRODUCT, 2).with_metadata(metadata),
    N::head(QUATERNION, 4).with_metadata(metadata),
];
pub(crate) const NOTATIONS: StaticNotations = StaticNotations::new(&ROWS);

fn metadata(_: &str) -> NotationMetadata {
    NotationMetadata {
        construct: Some(validate),
        facts: Some(transform_facts),
        properties: &[],
    }
}

fn transform_facts(ctx: &Ctx<'_>, head: FunctionId, args: &[Expr]) -> Facts {
    let n = match ctx
        .registry()
        .function_descriptor(head)
        .map(|d| d.name.as_str())
    {
        Some(PLANAR) => ctx.integer(Integer::from_i64(2)).ok(),
        Some(AXIS_ANGLE | QUATERNION) => ctx.integer(Integer::from_i64(3)).ok(),
        Some(IDENTITY) => args.first().copied(),
        _ => args
            .first()
            .and_then(|&a| ctx.facts(a).ok())
            .and_then(|f| f.domain.shape.as_ref().and_then(|s| s.0.first().copied())),
    };
    let mut facts = Facts::default();
    if let Some(n) = n {
        facts.domain.shape = Some(Shape(vec![n, n]));
    }
    facts
}

pub(super) fn parts<'w>(
    ctx: &Ctx<'w>,
    value: Expr,
) -> Result<Option<(&'static str, &'w [Expr])>, Error> {
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(value)?
    else {
        return Ok(None);
    };
    for name in [
        AXIS_ANGLE, IDENTITY, INVERSE, MATRIX, PLANAR, PRODUCT, QUATERNION,
    ] {
        if Some(function) == ctx.registry().function(name) {
            return Ok(Some((name, arguments)));
        }
    }
    Ok(None)
}

fn require(c: &mut Construction<'_, '_>, condition: Expr, message: &str) -> Result<(), Error> {
    match verin_core_functions::decide(c.ctx(), condition)? {
        Truth::True => Ok(()),
        Truth::False => Err(invalid("rotation", message)),
        Truth::Unknown | Truth::UnknownWith(_) => {
            c.require(condition);
            Ok(())
        }
    }
}

pub(super) fn require_real(c: &mut Construction<'_, '_>, item: Expr) -> Result<(), Error> {
    let ctx = c.ctx();
    let condition = ctx.construct_builtin(F::Element, &[item, make(ctx, "Reals", &[])?])?;
    require(c, condition, "give real rotation parameters")
}

pub(super) fn sum_products(
    ctx: &Ctx<'_>,
    a: impl Iterator<Item = Expr>,
    b: impl Iterator<Item = Expr>,
) -> Result<Expr, Error> {
    let terms = a
        .zip(b)
        .map(|(a, b)| ctx.multiply(a, b))
        .collect::<Result<Vec<_>, _>>()?;
    ctx.construct_builtin(F::Add, &terms)
}

fn integer_dimension(ctx: &Ctx<'_>, value: Expr) -> Result<usize, Error> {
    if let NodeView::Integer(n) = ctx.view(value)?
        && let Some(n) = n.to_i64().and_then(|n| u32::try_from(n).ok())
        && n != 0
    {
        return Ok(n as usize);
    }
    Err(invalid("dimension", "give a positive integer dimension"))
}

fn validate(c: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let args = c.arguments().to_vec();
    let ctx = c.ctx();
    let name = ctx
        .registry()
        .function_descriptor(c.function())
        .map_or("", |d| d.name.as_str());
    match name {
        IDENTITY => {
            integer_dimension(ctx, args[0])?;
        }
        PLANAR => require_real(c, args[0])?,
        AXIS_ANGLE => {
            let (axis, guards) = entries(ctx, args[0], VECTOR)?;
            if axis.len() != 3 {
                return Err(invalid("axis", "give a three-dimensional axis"));
            }
            for guard in guards {
                c.require(guard);
            }
            require_real(c, args[1])?;
            for &x in axis.iter() {
                require_real(c, x)?;
            }
            let squared = sum_products(ctx, axis.iter().copied(), axis.iter().copied())?;
            let condition =
                ctx.construct_builtin(F::NotEqual, &[squared, ctx.integer(Integer::ZERO)?])?;
            require(c, condition, "give a nonzero rotation axis")?;
        }
        QUATERNION => {
            for &x in &args {
                require_real(c, x)?;
            }
            let squared = sum_products(ctx, args.iter().copied(), args.iter().copied())?;
            let condition =
                ctx.construct_builtin(F::NotEqual, &[squared, ctx.integer(Integer::ZERO)?])?;
            require(c, condition, "give a nonzero quaternion")?;
        }
        MATRIX => {
            let dense = matrix::read_dense(ctx, "Rotation.matrix", args[0])?;
            if !dense.is_square() || dense.rows == 0 {
                return Err(invalid("matrix", "give a nonempty square rotation matrix"));
            }
            for &x in &dense.entries {
                require_real(c, x)?;
            }
            for i in 0..dense.rows {
                for j in i..dense.rows {
                    ctx.check()?;
                    let dot = sum_products(
                        ctx,
                        (0..dense.rows).map(|k| dense.entry(k, i)),
                        (0..dense.rows).map(|k| dense.entry(k, j)),
                    )?;
                    let target = ctx.integer(if i == j { Integer::ONE } else { Integer::ZERO })?;
                    let condition = ctx.construct_builtin(F::Equal, &[dot, target])?;
                    require(
                        c,
                        condition,
                        "give a rotation matrix with orthonormal columns",
                    )?;
                }
            }
            let determinant = crate::operations::determinant::determinant_of(ctx, &dense)?;
            let condition =
                ctx.construct_builtin(F::Equal, &[determinant, ctx.integer(Integer::ONE)?])?;
            require(c, condition, "give a rotation matrix with determinant +1")?;
        }
        INVERSE => {
            dimension(ctx, args[0])?;
        }
        PRODUCT => {
            if dimension(ctx, args[0])? != dimension(ctx, args[1])? {
                return Err(invalid(
                    "rotation",
                    "compose rotations of the same dimension",
                ));
            }
        }
        _ => unreachable!("rotation metadata belongs to rotation constructors"),
    }
    Ok(RuleOutcome::Keep)
}

pub(super) fn dimension(ctx: &Ctx<'_>, value: Expr) -> Result<usize, Error> {
    let (value, _) = split_guards(ctx, ctx.force(value)?)?;
    let Some((kind, args)) = parts(ctx, value)? else {
        return Err(invalid("rotation", "give a Rotation"));
    };
    match kind {
        PLANAR => Ok(2),
        AXIS_ANGLE | QUATERNION => Ok(3),
        IDENTITY => integer_dimension(ctx, args[0]),
        MATRIX => Ok(matrix::read_dense(ctx, "rotation", args[0])?.rows),
        PRODUCT | INVERSE => dimension(ctx, args[0]),
        _ => unreachable!(),
    }
}

fn unary(ctx: &Ctx<'_>, args: &[Value], kind: &'static str) -> Result<Value, Error> {
    let e = match args.first() {
        Some(Value::Integer(n)) if kind == IDENTITY => ctx.integer(n.clone())?,
        _ => expression(kind, args, 0)?,
    };
    Ok(Value::Expr(make(ctx, kind, &[e])?))
}

fn axis_angle(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    Ok(Value::Expr(make(
        ctx,
        AXIS_ANGLE,
        &[
            expression(AXIS_ANGLE, args, 0)?,
            expression(AXIS_ANGLE, args, 1)?,
        ],
    )?))
}

fn quaternion(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let items = [0, 1, 2, 3].map(|i| expression(QUATERNION, args, i));
    let [w, x, y, z] = items;
    Ok(Value::Expr(make(ctx, QUATERNION, &[w?, x?, y?, z?])?))
}

fn euler(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let (Some(Value::Text(sequence)), Some(Value::List(angles)), Some(Value::Text(axes))) =
        (args.first(), args.get(1), args.get(2))
    else {
        return Err(invalid(
            "sequence",
            "give a sequence of x, y, z with one angle per axis",
        ));
    };
    if sequence.is_empty() || sequence.len() != angles.len() {
        return Err(invalid(
            "angles",
            "give one angle per axis in a nonempty sequence",
        ));
    }
    let zero = ctx.integer(Integer::ZERO)?;
    let one = ctx.integer(Integer::ONE)?;
    let mut result = None;
    for (i, letter) in sequence.bytes().enumerate() {
        ctx.check()?;
        let mut axis = [zero; 3];
        let index = match letter {
            b'x' => 0,
            b'y' => 1,
            b'z' => 2,
            _ => return Err(invalid("sequence", "use the axis letters x, y, z")),
        };
        axis[index] = one;
        let step = make(
            ctx,
            AXIS_ANGLE,
            &[make(ctx, VECTOR, &axis)?, expression("angle", angles, i)?],
        )?;
        result = Some(match result {
            None => step,
            Some(previous) if axes == "moving" => compose(ctx, previous, step)?,
            Some(previous) => compose(ctx, step, previous)?,
        });
    }
    Ok(Value::Expr(result.expect("nonempty sequence")))
}

fn from_to(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let (u, mut guards) = entries(ctx, expression("from_to", args, 0)?, VECTOR)?;
    let (v, extra) = entries(ctx, expression("from_to", args, 1)?, VECTOR)?;
    guards.extend(extra);
    let ([a, b, c], [d, e, f]) = (u.as_ref(), v.as_ref()) else {
        return Err(invalid("vectors", "give two 3D vectors"));
    };
    let reals = make(ctx, "Reals", &[])?;
    for &x in u.iter().chain(v.iter()) {
        let condition = ctx.construct_builtin(F::Element, &[x, reals])?;
        match verin_core_functions::decide(ctx, condition)? {
            Truth::True => (),
            Truth::False => return Err(invalid("vectors", "give real vectors")),
            _ => guards.push(condition),
        }
    }
    let dot = |a: &[Expr], b: &[Expr]| sum_products(ctx, a.iter().copied(), b.iter().copied());
    let scale = ctx.construct_builtin(F::Sqrt, &[ctx.multiply(dot(&u, &u)?, dot(&v, &v)?)?])?;
    let cross = |a, b, c, d| subtract(ctx, ctx.multiply(a, b)?, ctx.multiply(c, d)?);
    let q = make(
        ctx,
        QUATERNION,
        &[
            ctx.add(scale, dot(&u, &v)?)?,
            cross(*b, *f, *c, *e)?,
            cross(*c, *d, *a, *f)?,
            cross(*a, *e, *b, *d)?,
        ],
    )?;
    Ok(Value::Expr(ctx.guarded(q, &guards)?))
}

fn trig(ctx: &Ctx<'_>, name: &str, angle: Expr) -> Result<Expr, Error> {
    make(ctx, name, &[angle])
}

pub(super) fn matrix_of(ctx: &Ctx<'_>, value: Expr) -> Result<Expr, Error> {
    ctx.check()?;
    let (plain, mut guards) = split_guards(ctx, ctx.force(value)?)?;
    let Some((kind, args)) = parts(ctx, plain)? else {
        return Err(invalid("rotation", "give a Rotation"));
    };
    let output = match kind {
        MATRIX => args[0],
        IDENTITY => {
            let n = integer_dimension(ctx, args[0])?;
            let zero = ctx.integer(Integer::ZERO)?;
            let one = ctx.integer(Integer::ONE)?;
            let mut entries = Vec::new();
            for i in 0..n {
                for j in 0..n {
                    ctx.check()?;
                    entries.push(if i == j { one } else { zero });
                }
            }
            matrix::build(ctx, n, n, &entries)?
        }
        PLANAR => {
            let s = trig(ctx, "sin", args[0])?;
            let c = trig(ctx, "cos", args[0])?;
            matrix::build(ctx, 2, 2, &[c, negate(ctx, s)?, s, c])?
        }
        QUATERNION => quaternion_matrix(ctx, args)?,
        AXIS_ANGLE => {
            let (axis, extra) = entries(ctx, args[0], VECTOR)?;
            guards.extend(extra);
            let squared = sum_products(ctx, axis.iter().copied(), axis.iter().copied())?;
            let length = ctx.construct_builtin(F::Sqrt, &[squared])?;
            let inverse = ctx.power(length, ctx.integer(Integer::from_i64(-1))?)?;
            let half_angle = ctx.multiply(
                args[1],
                ctx.power(
                    ctx.integer(Integer::from_i64(2))?,
                    ctx.integer(Integer::from_i64(-1))?,
                )?,
            )?;
            let factor = ctx.multiply(trig(ctx, "sin", half_angle)?, inverse)?;
            let w = trig(ctx, "cos", half_angle)?;
            quaternion_matrix(
                ctx,
                &[
                    w,
                    ctx.multiply(factor, axis[0])?,
                    ctx.multiply(factor, axis[1])?,
                    ctx.multiply(factor, axis[2])?,
                ],
            )?
        }
        INVERSE => {
            let m = matrix_of(ctx, args[0])?;
            let Value::Expr(result) =
                crate::operations::construction::transpose_operation(ctx, &[Value::Expr(m)])?
            else {
                unreachable!()
            };
            result
        }
        PRODUCT => {
            let a = matrix_of(ctx, args[0])?;
            let b = matrix_of(ctx, args[1])?;
            let Value::Expr(result) = crate::operations::arithmetic::matrix_multiply_operation(
                ctx,
                &[Value::Expr(a), Value::Expr(b)],
            )?
            else {
                unreachable!()
            };
            result
        }
        _ => unreachable!(),
    };
    ctx.guarded(output, &guards)
}

fn quaternion_matrix(ctx: &Ctx<'_>, q: &[Expr]) -> Result<Expr, Error> {
    let &[w, x, y, z] = q else { unreachable!() };
    let norm = sum_products(ctx, q.iter().copied(), q.iter().copied())?;
    let two_over_norm = ctx.multiply(
        ctx.integer(Integer::from_i64(2))?,
        ctx.power(norm, ctx.integer(Integer::from_i64(-1))?)?,
    )?;
    let one = ctx.integer(Integer::ONE)?;
    let mul = |a, b| ctx.multiply(a, b);
    let scale = |x| mul(two_over_norm, x);
    let diagonal = |a, b| subtract(ctx, one, scale(ctx.add(mul(a, a)?, mul(b, b)?)?)?);
    let plus = |a, b, c, d| scale(ctx.add(mul(a, b)?, mul(c, d)?)?);
    let minus = |a, b, c, d| scale(subtract(ctx, mul(a, b)?, mul(c, d)?)?);
    matrix::build(
        ctx,
        3,
        3,
        &[
            diagonal(y, z)?,
            minus(x, y, w, z)?,
            plus(x, z, w, y)?,
            plus(x, y, w, z)?,
            diagonal(x, z)?,
            minus(y, z, w, x)?,
            minus(x, z, w, y)?,
            plus(y, z, w, x)?,
            diagonal(x, y)?,
        ],
    )
}

fn to_matrix(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    Ok(Value::Expr(matrix_of(
        ctx,
        expression("rotation.to_matrix", args, 0)?,
    )?))
}

pub(super) fn apply_dense(
    ctx: &Ctx<'_>,
    matrix: &Dense,
    values: &[Expr],
) -> Result<Vec<Expr>, Error> {
    if matrix.columns != values.len() {
        return Err(invalid(
            "value",
            "use a geometric value of the rotation's dimension",
        ));
    }
    (0..matrix.rows)
        .map(|row| {
            ctx.check()?;
            sum_products(
                ctx,
                (0..matrix.columns).map(|column| matrix.entry(row, column)),
                values.iter().copied(),
            )
        })
        .collect()
}

pub(super) fn apply(ctx: &Ctx<'_>, rotation: Expr, value: Expr) -> Result<Expr, Error> {
    let (plain, _) = split_guards(ctx, ctx.force(value)?)?;
    let Some(kind) = geometry_kind(ctx, plain)? else {
        return Err(invalid(
            "value",
            "apply a rotation to a vector, covector or point",
        ));
    };
    let (values, mut guards) = entries(ctx, value, kind)?;
    let (matrix, extra) = split_guards(ctx, matrix_of(ctx, rotation)?)?;
    guards.extend(extra);
    let dense = matrix::read_dense(ctx, "rotation", matrix)?;
    ctx.guarded(
        make(ctx, kind, &apply_dense(ctx, &dense, &values)?)?,
        &guards,
    )
}

fn apply_operation(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    Ok(Value::Expr(apply(
        ctx,
        expression("rotation", args, 0)?,
        expression("rotation", args, 1)?,
    )?))
}

pub(super) fn compose(ctx: &Ctx<'_>, left: Expr, right: Expr) -> Result<Expr, Error> {
    make(ctx, PRODUCT, &[left, right])
}
