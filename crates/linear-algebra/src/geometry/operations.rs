//! Standard-frame operations derived from scalar calculations.

use super::*;

type ComponentPair<'w> = (Cow<'w, [Expr]>, Cow<'w, [Expr]>, Vec<Expr>);

fn pair<'w>(
    ctx: &Ctx<'w>,
    args: &[Value],
    op: &str,
    kind: &str,
) -> Result<ComponentPair<'w>, Error> {
    let (a, mut guards) = entries(ctx, expression(op, args, 0)?, kind)?;
    let (b, other) = entries(ctx, expression(op, args, 1)?, kind)?;
    guards.extend(other);
    Ok((a, b, guards))
}

fn common_kind(ctx: &Ctx<'_>, name: &str, args: &[Value]) -> Result<&'static str, Error> {
    let a = expression(name, args, 0)?;
    let (a, _) = split_guards(ctx, ctx.force(a)?)?;
    geometry_kind(ctx, a)?.ok_or_else(|| invalid("value", "use a vector or a point"))
}

pub(super) fn scalar_product(
    ctx: &Ctx<'_>,
    a: &[Expr],
    b: &[Expr],
    hermitian: bool,
) -> Result<Expr, Error> {
    matching(a, b)?;
    let terms = a
        .iter()
        .zip(b)
        .map(|(&a, &b)| {
            let a = if hermitian {
                make(ctx, "conjugate", &[a])?
            } else {
                a
            };
            ctx.multiply(a, b)
        })
        .collect::<Result<Vec<_>, _>>()?;
    ctx.construct_builtin(F::Add, &terms)
}

pub(super) fn inner(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let (left, mut guards) = split_guards(ctx, ctx.force(expression("inner", args, 0)?)?)?;
    let (right, extra) = split_guards(ctx, ctx.force(expression("inner", args, 1)?)?)?;
    guards.extend(extra);
    if left == right && unit_vector(ctx, left)? {
        return Ok(Value::Expr(
            ctx.guarded(ctx.integer(Integer::ONE)?, &guards)?,
        ));
    }
    let (a, b, guards) = pair(ctx, args, "inner", VECTOR)?;
    Ok(Value::Expr(
        ctx.guarded(scalar_product(ctx, &a, &b, true)?, &guards)?,
    ))
}

pub(super) fn filled(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let size = crate::operations::size(args, 1, "dimension")?;
    let frame = frames::argument(ctx, args.get(2))?;
    let value = expression("filled", args, 0)?;
    let mut entries = Vec::new();
    for _ in 0..size {
        ctx.check()?;
        entries.push(value);
    }
    Ok(Value::Expr(frames::in_world(
        ctx,
        frame,
        make(ctx, VECTOR, &entries)?,
    )?))
}

pub(super) fn normalize(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let u = expression("normalize", args, 0)?;
    let Value::Expr(length) = norm(ctx, args)? else {
        unreachable!()
    };
    let Some(value) = geometry_binary(ctx, GeometryArithmetic::Divide, u, length)? else {
        unreachable!()
    };
    Ok(Value::Expr(value))
}

pub(super) fn outer(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let (a, b, guards) = pair(ctx, args, "outer", VECTOR)?;
    let mut cells = Vec::new();
    for &x in a.iter() {
        for &y in b.iter() {
            ctx.check()?;
            cells.push(ctx.multiply(x, y)?);
        }
    }
    Ok(Value::Expr(ctx.guarded(
        crate::matrix::build(ctx, a.len(), b.len(), &cells)?,
        &guards,
    )?))
}

fn difference(ctx: &Ctx<'_>, a: &[Expr], b: &[Expr]) -> Result<Vec<Expr>, Error> {
    matching(a, b)?;
    a.iter()
        .zip(b)
        .map(|(&x, &y)| subtract(ctx, x, y))
        .collect()
}

pub(super) fn distance(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let (a, b, guards) = pair(ctx, args, "distance", POINT)?;
    let delta = make(ctx, VECTOR, &difference(ctx, &a, &b)?)?;
    norm(ctx, &[Value::Expr(ctx.guarded(delta, &guards)?)])
}

fn interpolate(ctx: &Ctx<'_>, a: &[Expr], b: &[Expr], t: Expr) -> Result<Vec<Expr>, Error> {
    matching(a, b)?;
    let one = ctx.integer(Integer::ONE)?;
    let s = subtract(ctx, one, t)?;
    a.iter()
        .zip(b)
        .map(|(&x, &y)| ctx.add(ctx.multiply(s, x)?, ctx.multiply(t, y)?))
        .collect()
}

pub(super) fn midpoint(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let (a, b, guards) = pair(ctx, args, "midpoint", POINT)?;
    let half = ctx.power(
        ctx.integer(Integer::from_i64(2))?,
        ctx.integer(Integer::from_i64(-1))?,
    )?;
    Ok(Value::Expr(ctx.guarded(
        make(ctx, POINT, &interpolate(ctx, &a, &b, half)?)?,
        &guards,
    )?))
}

pub(super) fn lerp(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let kind = common_kind(ctx, "lerp", args)?;
    let (a, b, mut guards) = pair(ctx, args, "lerp", kind)?;
    let (t, extra) = split_guards(ctx, ctx.force(expression("lerp", args, 2)?)?)?;
    guards.extend(extra);
    if !is_scalar(ctx, t)? {
        return Err(invalid("t", "give a finite scalar interpolation parameter"));
    }
    Ok(Value::Expr(ctx.guarded(
        make(ctx, kind, &interpolate(ctx, &a, &b, t)?)?,
        &guards,
    )?))
}

pub(super) fn apply_each(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let kind = common_kind(ctx, "apply_each", args)?;
    let frame = frames::argument(ctx, args.get(2))?;
    let source = frames::from_world(ctx, frame, expression("apply_each", args, 0)?)?;
    let (entries, guards) = entries(ctx, source, kind)?;
    let f = ctx.force(expression("apply_each", args, 1)?)?;
    let with_index = matches!(args.get(3), Some(Value::Bool(true)));
    let output = entries
        .iter()
        .enumerate()
        .map(|(i, &value)| {
            ctx.check()?;
            let index = ctx.integer(Integer::from_u64(i as u64))?;
            let arguments = [value, index];
            ctx.apply(f, &arguments[..1 + usize::from(with_index)])
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok(Value::Expr(frames::in_world(
        ctx,
        frame,
        ctx.guarded(make(ctx, kind, &output)?, &guards)?,
    )?))
}

pub(super) fn require(
    ctx: &Ctx<'_>,
    condition: Expr,
    guards: &mut Vec<Expr>,
    parameter: &str,
    message: &str,
) -> Result<(), Error> {
    match verin_core_functions::decide(ctx, condition)? {
        Truth::True => Ok(()),
        Truth::False => Err(invalid(parameter, message)),
        Truth::Unknown | Truth::UnknownWith(_) => {
            guards.push(condition);
            Ok(())
        }
    }
}

pub(super) fn angle(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let kind = common_kind(ctx, "angle_to", args)?;
    let (a, b, mut guards) = pair(ctx, args, "angle_to", kind)?;
    matching(&a, &b)?;
    let (a, b) = match (kind, args.get(2)) {
        (POINT, Some(Value::Expr(origin))) => {
            let (origin, extra) = entries(ctx, *origin, POINT)?;
            guards.extend(extra);
            (
                Cow::Owned(difference(ctx, &a, &origin)?),
                Cow::Owned(difference(ctx, &b, &origin)?),
            )
        }
        (POINT, _) => {
            return Err(invalid(
                "at",
                "give the vertex point as at= for a point angle",
            ));
        }
        (_, Some(Value::Expr(_))) => return Err(invalid("at", "omit at= for a vector angle")),
        _ => (a, b),
    };
    let signed = matches!(args.get(3), Some(Value::Bool(true)));
    let axis = match args.get(4) {
        Some(Value::Expr(axis)) => Some(*axis),
        _ => None,
    };
    if !signed && axis.is_some() {
        return Err(invalid("axis", "give an axis only for a signed 3D angle"));
    }
    if signed {
        match (a.len(), axis) {
            (2, None) | (3, Some(_)) => {}
            (3, None) => return Err(invalid("axis", "give axis= for a signed 3D angle")),
            _ => {
                return Err(invalid(
                    "signed",
                    "give two 2D vectors, or two 3D vectors with an axis",
                ));
            }
        }
    }
    let zero = ctx.integer(Integer::ZERO)?;
    let two = ctx.integer(Integer::from_i64(2))?;
    let real = make(ctx, "Reals", &[])?;
    for group in [&a[..], &b[..]] {
        for &component in group {
            require(
                ctx,
                ctx.construct_builtin(F::Element, &[component, real])?,
                &mut guards,
                "value",
                "give real directions",
            )?;
        }
        require(
            ctx,
            ctx.construct_builtin(
                F::NotEqual,
                &[scalar_product(ctx, group, group, false)?, zero],
            )?,
            &mut guards,
            "value",
            "give nonzero directions",
        )?;
    }
    let mut minors = Vec::new();
    let minor =
        |i: usize, j: usize| subtract(ctx, ctx.multiply(a[i], b[j])?, ctx.multiply(a[j], b[i])?);
    for i in 0..a.len() {
        for j in i + 1..a.len() {
            ctx.check()?;
            minors.push(minor(i, j)?);
        }
    }
    let x = scalar_product(ctx, &a, &b, false)?;
    let y = if signed && a.len() == 2 {
        minors[0]
    } else {
        let squares = minors
            .iter()
            .map(|&v| ctx.power(v, two))
            .collect::<Result<Vec<_>, _>>()?;
        let magnitude =
            ctx.construct_builtin(F::Sqrt, &[ctx.construct_builtin(F::Add, &squares)?])?;
        if let Some(axis) = axis {
            let (axis, extra) = entries(ctx, axis, VECTOR)?;
            guards.extend(extra);
            if axis.len() != 3 {
                return Err(invalid("axis", "give a nonzero 3D axis"));
            }
            for &component in axis.iter() {
                require(
                    ctx,
                    ctx.construct_builtin(F::Element, &[component, real])?,
                    &mut guards,
                    "axis",
                    "give a real axis",
                )?;
            }
            require(
                ctx,
                ctx.construct_builtin(
                    F::NotEqual,
                    &[scalar_product(ctx, &axis, &axis, false)?, zero],
                )?,
                &mut guards,
                "axis",
                "give a nonzero axis",
            )?;
            let oriented = scalar_product(
                ctx,
                &[minors[2], negate(ctx, minors[1])?, minors[0]],
                &axis,
                false,
            )?;
            let orientation = ctx.construct_builtin(F::NotEqual, &[oriented, zero])?;
            let collinear = ctx.construct_builtin(F::Equal, &[magnitude, zero])?;
            require(
                ctx,
                ctx.construct_builtin(F::Or, &[orientation, collinear])?,
                &mut guards,
                "axis",
                "choose an axis that determines the sign of the angle",
            )?;
            ctx.multiply(make(ctx, "sign", &[oriented])?, magnitude)?
        } else {
            magnitude
        }
    };
    Ok(Value::Expr(
        ctx.guarded(make(ctx, "arctan_xy", &[x, y])?, &guards)?,
    ))
}
