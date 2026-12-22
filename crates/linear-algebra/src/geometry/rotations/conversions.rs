//! Principal rotation coordinates and interpolation paths.

use super::*;

fn square(ctx: &Ctx<'_>, x: Expr) -> Result<Expr, Error> {
    ctx.multiply(x, x)
}

fn sqrt(ctx: &Ctx<'_>, x: Expr) -> Result<Expr, Error> {
    ctx.construct_builtin(F::Sqrt, &[x])
}

fn divide(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Result<Expr, Error> {
    ctx.multiply(a, ctx.power(b, ctx.integer(Integer::from_i64(-1))?)?)
}

fn relation(ctx: &Ctx<'_>, head: F, a: Expr, b: Expr) -> Result<Expr, Error> {
    ctx.construct_builtin(head, &[a, b])
}

fn guarded_values(ctx: &Ctx<'_>, values: &[Expr], guards: &[Expr]) -> Result<Value, Error> {
    Ok(Value::List(
        values
            .iter()
            .map(|&v| ctx.guarded(v, guards).map(Value::Expr))
            .collect::<Result<_, _>>()?,
    ))
}

fn canonical(ctx: &Ctx<'_>, mut q: [Expr; 4]) -> Result<[Expr; 4], Error> {
    let zero = ctx.integer(Integer::ZERO)?;
    let condition = relation(ctx, F::Less, q[0], zero)?;
    let truth = ctx.construct_builtin(F::True, &[])?;
    match verin_core_functions::decide(ctx, condition)? {
        Truth::True => {
            for x in &mut q {
                *x = negate(ctx, *x)?;
            }
        }
        Truth::False => (),
        Truth::Unknown | Truth::UnknownWith(_) => {
            for x in &mut q {
                *x =
                    ctx.construct_builtin(F::Piecewise, &[negate(ctx, *x)?, condition, *x, truth])?;
            }
        }
    }
    Ok(q)
}

fn normalize(ctx: &Ctx<'_>, q: [Expr; 4]) -> Result<[Expr; 4], Error> {
    let length = sqrt(ctx, sum_products(ctx, q.into_iter(), q.into_iter())?)?;
    let [w, x, y, z] = q;
    Ok([
        divide(ctx, w, length)?,
        divide(ctx, x, length)?,
        divide(ctx, y, length)?,
        divide(ctx, z, length)?,
    ])
}

fn quaternion_parts(ctx: &Ctx<'_>, value: Expr) -> Result<([Expr; 4], Vec<Expr>), Error> {
    let (plain, mut guards) = split_guards(ctx, ctx.force(value)?)?;
    if dimension(ctx, plain)? != 3 {
        return Err(invalid("rotation", "give a three-dimensional rotation"));
    }
    let (kind, args) = parts(ctx, plain)?.expect("dimension checked the rotation head");
    let zero = ctx.integer(Integer::ZERO)?;
    let one = ctx.integer(Integer::ONE)?;
    let two = ctx.integer(Integer::from_i64(2))?;
    let q = match kind {
        IDENTITY => [one, zero, zero, zero],
        QUATERNION => normalize(ctx, [args[0], args[1], args[2], args[3]])?,
        AXIS_ANGLE => {
            let (axis, extra) = entries(ctx, args[0], VECTOR)?;
            guards.extend(extra);
            let length = sqrt(
                ctx,
                sum_products(ctx, axis.iter().copied(), axis.iter().copied())?,
            )?;
            let half = divide(ctx, args[1], two)?;
            let factor = divide(ctx, trig(ctx, "sin", half)?, length)?;
            [
                trig(ctx, "cos", half)?,
                ctx.multiply(factor, axis[0])?,
                ctx.multiply(factor, axis[1])?,
                ctx.multiply(factor, axis[2])?,
            ]
        }
        PRODUCT => {
            let ([w, x, y, z], extra) = quaternion_parts(ctx, args[0])?;
            guards.extend(extra);
            let ([r, a, b, c], extra) = quaternion_parts(ctx, args[1])?;
            guards.extend(extra);
            let mul = |a, b| ctx.multiply(a, b);
            let sum = |x, y, z, t| ctx.add(ctx.add(x, y)?, ctx.add(z, t)?);
            [
                subtract(
                    ctx,
                    mul(w, r)?,
                    sum_products(ctx, [x, y, z].into_iter(), [a, b, c].into_iter())?,
                )?,
                sum(mul(w, a)?, mul(x, r)?, mul(y, c)?, negate(ctx, mul(z, b)?)?)?,
                sum(mul(w, b)?, mul(y, r)?, mul(z, a)?, negate(ctx, mul(x, c)?)?)?,
                sum(mul(w, c)?, mul(z, r)?, mul(x, b)?, negate(ctx, mul(y, a)?)?)?,
            ]
        }
        INVERSE => {
            let ([w, x, y, z], extra) = quaternion_parts(ctx, args[0])?;
            guards.extend(extra);
            [w, negate(ctx, x)?, negate(ctx, y)?, negate(ctx, z)?]
        }
        _ => {
            let (matrix, extra) = split_guards(ctx, matrix_of(ctx, plain)?)?;
            guards.extend(extra);
            let m = matrix::read_dense(ctx, "rotation", matrix)?;
            let t = ctx.add(m.entry(0, 0), ctx.add(m.entry(1, 1), m.entry(2, 2))?)?;
            let four = ctx.integer(Integer::from_i64(4))?;
            let w4 = ctx.add(one, t)?;
            if verin_core_functions::decide(ctx, relation(ctx, F::Greater, w4, zero)?)?
                == Truth::True
            {
                let d = ctx.multiply(two, sqrt(ctx, w4)?)?;
                [
                    divide(ctx, d, four)?,
                    divide(ctx, subtract(ctx, m.entry(2, 1), m.entry(1, 2))?, d)?,
                    divide(ctx, subtract(ctx, m.entry(0, 2), m.entry(2, 0))?, d)?,
                    divide(ctx, subtract(ctx, m.entry(1, 0), m.entry(0, 1))?, d)?,
                ]
            } else {
                let mut selected = None;
                for i in 0..3 {
                    let j = (i + 1) % 3;
                    let k = (i + 2) % 3;
                    let diagonal = ctx.add(
                        one,
                        subtract(ctx, m.entry(i, i), ctx.add(m.entry(j, j), m.entry(k, k))?)?,
                    )?;
                    if verin_core_functions::decide(
                        ctx,
                        relation(ctx, F::Greater, diagonal, zero)?,
                    )? == Truth::True
                    {
                        let d = ctx.multiply(two, sqrt(ctx, diagonal)?)?;
                        let mut q = [zero; 4];
                        q[0] = divide(ctx, subtract(ctx, m.entry(k, j), m.entry(j, k))?, d)?;
                        q[i + 1] = divide(ctx, d, four)?;
                        q[j + 1] = divide(ctx, ctx.add(m.entry(j, i), m.entry(i, j))?, d)?;
                        q[k + 1] = divide(ctx, ctx.add(m.entry(k, i), m.entry(i, k))?, d)?;
                        selected = Some(q);
                        break;
                    }
                }
                selected.ok_or_else(|| {
                    invalid(
                        "rotation",
                        "cannot select a quaternion branch without a proved nonzero component",
                    )
                })?
            }
        }
    };
    Ok((canonical(ctx, q)?, guards))
}

pub(super) fn to_quaternion(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let (q, guards) = quaternion_parts(ctx, expression("rotation", args, 0)?)?;
    guarded_values(ctx, &q, &guards)
}

fn axis_and_angle(ctx: &Ctx<'_>, value: Expr) -> Result<(Expr, Expr, Vec<Expr>), Error> {
    let ([w, x, y, z], guards) = quaternion_parts(ctx, value)?;
    let axis = [x, y, z];
    let length = sqrt(ctx, sum_products(ctx, axis.into_iter(), axis.into_iter())?)?;
    let angle = ctx.multiply(
        ctx.integer(Integer::from_i64(2))?,
        make(ctx, "arctan_xy", &[w, length])?,
    )?;
    let zero = ctx.integer(Integer::ZERO)?;
    let mut axis_guards = guards.clone();
    operations::require(
        ctx,
        relation(ctx, F::NotEqual, length, zero)?,
        &mut axis_guards,
        "rotation",
        "the identity rotation has no unique axis",
    )?;
    let vector = make(
        ctx,
        VECTOR,
        &[
            divide(ctx, x, length)?,
            divide(ctx, y, length)?,
            divide(ctx, z, length)?,
        ],
    )?;
    Ok((ctx.guarded(vector, &axis_guards)?, angle, guards))
}

pub(super) fn angle(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let value = expression("rotation", args, 0)?;
    let (value, guards) = split_guards(ctx, ctx.force(value)?)?;
    let result = if dimension(ctx, value)? == 3 {
        let ([w, x, y, z], extra) = quaternion_parts(ctx, value)?;
        let length = sqrt(
            ctx,
            sum_products(ctx, [x, y, z].into_iter(), [x, y, z].into_iter())?,
        )?;
        let a = ctx.multiply(
            ctx.integer(Integer::from_i64(2))?,
            make(ctx, "arctan_xy", &[w, length])?,
        )?;
        ctx.guarded(a, &extra)?
    } else if dimension(ctx, value)? == 2 {
        let (m, extra) = split_guards(ctx, matrix_of(ctx, value)?)?;
        let m = matrix::read_dense(ctx, "rotation", m)?;
        ctx.guarded(
            make(
                ctx,
                "arctan_xy",
                &[m.entry(0, 0), magnitude(ctx, m.entry(1, 0))?],
            )?,
            &extra,
        )?
    } else {
        return Err(invalid(
            "rotation",
            "a single angle is defined for two- and three-dimensional rotations",
        ));
    };
    Ok(Value::Expr(ctx.guarded(result, &guards)?))
}

fn magnitude(ctx: &Ctx<'_>, value: Expr) -> Result<Expr, Error> {
    ctx.construct_builtin(F::Magnitude, &[value])
}

pub(super) fn axis(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let (axis, _, _) = axis_and_angle(ctx, expression("rotation", args, 0)?)?;
    Ok(Value::Expr(axis))
}

pub(super) fn to_axis_angle(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let (axis, angle, guards) = axis_and_angle(ctx, expression("rotation", args, 0)?)?;
    guarded_values(ctx, &[axis, angle], &guards)
}

pub(super) fn to_euler(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let value = expression("rotation", args, 0)?;
    let (Some(Value::Text(sequence)), Some(Value::Text(axes))) = (args.get(1), args.get(2)) else {
        return Err(invalid("seq", "give an axis sequence and axes="));
    };
    let mut indices = sequence
        .bytes()
        .map(|b| match b {
            b'x' => Ok(0),
            b'y' => Ok(1),
            b'z' => Ok(2),
            _ => Err(invalid("seq", "use the axis letters x, y, z")),
        })
        .collect::<Result<Vec<_>, _>>()?;
    let moving = match axes.as_str() {
        "moving" => true,
        "fixed" => false,
        _ => return Err(invalid("axes", "use moving or fixed")),
    };
    if moving {
        indices.reverse();
    }
    let &[i, j, last] = indices.as_slice() else {
        return Err(invalid("seq", "give three axis letters"));
    };
    if i == j || j == last {
        return Err(invalid("seq", "adjacent axes must differ"));
    }
    if dimension(ctx, value)? != 3 {
        return Err(invalid("rotation", "give a three-dimensional rotation"));
    }
    let repeat = i == last;
    let k = 3 - i - j;
    let odd = j != (i + 1) % 3;
    let (matrix, guards) = split_guards(ctx, matrix_of(ctx, value)?)?;
    let m = matrix::read_dense(ctx, "rotation", matrix)?;
    let atan = |y, x| make(ctx, "arctan_xy", &[x, y]);
    let hypot = |a, b| sqrt(ctx, ctx.add(square(ctx, a)?, square(ctx, b)?)?);
    let zero = ctx.integer(Integer::ZERO)?;
    let scale = if repeat {
        hypot(m.entry(i, j), m.entry(i, k))?
    } else {
        hypot(m.entry(i, i), m.entry(j, i))?
    };
    let at_lock = relation(ctx, F::Equal, scale, zero)?;
    let locked = || -> Result<[Expr; 3], Error> {
        let middle = if repeat {
            atan(scale, m.entry(i, i))?
        } else {
            atan(negate(ctx, m.entry(k, i))?, scale)?
        };
        Ok([
            atan(negate(ctx, m.entry(j, k))?, m.entry(j, j))?,
            middle,
            zero,
        ])
    };
    let regular = || -> Result<[Expr; 3], Error> {
        if repeat {
            Ok([
                atan(m.entry(i, j), m.entry(i, k))?,
                atan(scale, m.entry(i, i))?,
                atan(m.entry(j, i), negate(ctx, m.entry(k, i))?)?,
            ])
        } else {
            Ok([
                atan(m.entry(k, j), m.entry(k, k))?,
                atan(negate(ctx, m.entry(k, i))?, scale)?,
                atan(m.entry(j, i), m.entry(i, i))?,
            ])
        }
    };
    let mut angles = match verin_core_functions::decide(ctx, at_lock)? {
        Truth::True => locked()?,
        Truth::False => regular()?,
        _ => {
            let a = locked()?;
            let b = regular()?;
            let truth = ctx.construct_builtin(F::True, &[])?;
            let case =
                |i: usize| ctx.construct_builtin(F::Piecewise, &[a[i], at_lock, b[i], truth]);
            [case(0)?, case(1)?, case(2)?]
        }
    };
    if odd {
        for a in &mut angles {
            *a = negate(ctx, *a)?;
        }
    }
    if moving {
        angles.reverse();
    }
    guarded_values(ctx, &angles, &guards)
}

fn weights(ctx: &Ctx<'_>, dot: Expr, t: Expr) -> Result<(Expr, Expr), Error> {
    let one = ctx.integer(Integer::ONE)?;
    let s = subtract(ctx, one, t)?;
    let equal = relation(ctx, F::Equal, dot, one)?;
    if verin_core_functions::decide(ctx, equal)? == Truth::True {
        return Ok((s, t));
    }
    let angle = trig(ctx, "arccos", dot)?;
    let denominator = trig(ctx, "sin", angle)?;
    let truth = ctx.construct_builtin(F::True, &[])?;
    let weight = |v| {
        ctx.construct_builtin(
            F::Piecewise,
            &[
                v,
                equal,
                divide(ctx, trig(ctx, "sin", ctx.multiply(v, angle)?)?, denominator)?,
                truth,
            ],
        )
    };
    Ok((weight(s)?, weight(t)?))
}

fn planar_slerp(ctx: &Ctx<'_>, a: Expr, b: Expr, t: Expr) -> Result<Value, Error> {
    let (left, mut guards) = split_guards(ctx, matrix_of(ctx, a)?)?;
    let (right, other) = split_guards(ctx, matrix_of(ctx, b)?)?;
    guards.extend(other);
    let left = matrix::read_dense(ctx, "rotation", left)?;
    let right = matrix::read_dense(ctx, "other", right)?;
    let (x, y, u, v) = (
        left.entry(0, 0),
        left.entry(1, 0),
        right.entry(0, 0),
        right.entry(1, 0),
    );
    let dot = ctx.add(ctx.multiply(x, u)?, ctx.multiply(y, v)?)?;
    let det = subtract(ctx, ctx.multiply(x, v)?, ctx.multiply(y, u)?)?;
    operations::require(
        ctx,
        relation(ctx, F::NotEqual, dot, ctx.integer(Integer::from_i64(-1))?)?,
        &mut guards,
        "other",
        "opposite rotations have no unique shortest interpolation",
    )?;
    operations::require(
        ctx,
        relation(ctx, F::Element, t, make(ctx, "Reals", &[])?)?,
        &mut guards,
        "t",
        "give a real interpolation parameter",
    )?;
    let delta = make(ctx, "arctan_xy", &[dot, det])?;
    let step = make(ctx, PLANAR, &[ctx.multiply(t, delta)?])?;
    Ok(Value::Expr(ctx.guarded(compose(ctx, a, step)?, &guards)?))
}

pub(super) fn slerp(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let left = expression("rotation", args, 0)?;
    let right = expression("other", args, 1)?;
    let (plain_left, _) = split_guards(ctx, ctx.force(left)?)?;
    let (plain_right, _) = split_guards(ctx, ctx.force(right)?)?;
    if dimension(ctx, plain_left)? == 2 && dimension(ctx, plain_right)? == 2 {
        return planar_slerp(ctx, left, right, expression("t", args, 2)?);
    }
    let (a, mut guards) = quaternion_parts(ctx, expression("rotation", args, 0)?)?;
    let (mut b, extra) = quaternion_parts(ctx, expression("other", args, 1)?)?;
    guards.extend(extra);
    let t = expression("t", args, 2)?;
    operations::require(
        ctx,
        relation(ctx, F::Element, t, make(ctx, "Reals", &[])?)?,
        &mut guards,
        "t",
        "give a real interpolation parameter",
    )?;
    let dot = sum_products(ctx, a.into_iter(), b.into_iter())?;
    let zero = ctx.integer(Integer::ZERO)?;
    operations::require(
        ctx,
        relation(ctx, F::NotEqual, dot, zero)?,
        &mut guards,
        "other",
        "opposite rotations have no unique shortest interpolation",
    )?;
    let negative = relation(ctx, F::Less, dot, zero)?;
    let truth = ctx.construct_builtin(F::True, &[])?;
    for x in &mut b {
        *x = ctx.construct_builtin(F::Piecewise, &[negate(ctx, *x)?, negative, *x, truth])?;
    }
    let (s, t) = weights(ctx, magnitude(ctx, dot)?, t)?;
    let q = a
        .into_iter()
        .zip(b)
        .map(|(x, y)| ctx.add(ctx.multiply(s, x)?, ctx.multiply(t, y)?))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(Value::Expr(
        ctx.guarded(make(ctx, QUATERNION, &q)?, &guards)?,
    ))
}

pub(in crate::geometry) fn vector_slerp(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let (a, mut guards) = entries(ctx, expression("vector", args, 0)?, VECTOR)?;
    let (b, extra) = entries(ctx, expression("other", args, 1)?, VECTOR)?;
    guards.extend(extra);
    matching(&a, &b)?;
    let one = ctx.integer(Integer::ONE)?;
    let reals = make(ctx, "Reals", &[])?;
    for items in [&a, &b] {
        for &x in items.iter() {
            operations::require(
                ctx,
                relation(ctx, F::Element, x, reals)?,
                &mut guards,
                "vector",
                "give real unit vectors",
            )?;
        }
        operations::require(
            ctx,
            relation(
                ctx,
                F::Equal,
                sum_products(ctx, items.iter().copied(), items.iter().copied())?,
                one,
            )?,
            &mut guards,
            "vector",
            "give unit vectors",
        )?;
    }
    let dot = sum_products(ctx, a.iter().copied(), b.iter().copied())?;
    operations::require(
        ctx,
        relation(ctx, F::NotEqual, dot, negate(ctx, one)?)?,
        &mut guards,
        "other",
        "opposite directions have no unique shortest interpolation",
    )?;
    let t = expression("t", args, 2)?;
    operations::require(
        ctx,
        relation(ctx, F::Element, t, reals)?,
        &mut guards,
        "t",
        "give a real interpolation parameter",
    )?;
    let (s, t) = weights(ctx, dot, t)?;
    let values = a
        .iter()
        .zip(b.iter())
        .map(|(&x, &y)| ctx.add(ctx.multiply(s, x)?, ctx.multiply(t, y)?))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(Value::Expr(
        ctx.guarded(make(ctx, VECTOR, &values)?, &guards)?,
    ))
}

pub(in crate::geometry) fn from_mirrors(
    ctx: &Ctx<'_>,
    first: Expr,
    second: Expr,
) -> Result<Expr, Error> {
    let (a, mut guards) = entries(
        ctx,
        affine::mirror(ctx, first)
            .and_then(|r| affine::mirror_normal(ctx, r))?
            .expect("reflection keeps its normal"),
        VECTOR,
    )?;
    let (b, extra) = entries(
        ctx,
        affine::mirror(ctx, second)
            .and_then(|r| affine::mirror_normal(ctx, r))?
            .expect("reflection keeps its normal"),
        VECTOR,
    )?;
    guards.extend(extra);
    let ([x, y, z], [u, v, w]) = (a.as_ref(), b.as_ref()) else {
        return Err(invalid("normal", "give three-dimensional mirror normals"));
    };
    let cross = |x, y, u, v| subtract(ctx, ctx.multiply(x, v)?, ctx.multiply(y, u)?);
    let q = [
        sum_products(ctx, a.iter().copied(), b.iter().copied())?,
        cross(*y, *z, *v, *w)?,
        cross(*z, *x, *w, *u)?,
        cross(*x, *y, *u, *v)?,
    ];
    ctx.guarded(make(ctx, QUATERNION, &q)?, &guards)
}

pub(super) fn from_reflections(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    Ok(Value::Expr(from_mirrors(
        ctx,
        expression("n1", args, 0)?,
        expression("n2", args, 1)?,
    )?))
}

pub(super) fn to_reflections(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let ([w, x, y, z], mut guards) = quaternion_parts(ctx, expression("rotation", args, 0)?)?;
    let q = [x, y, z];
    let zero = ctx.integer(Integer::ZERO)?;
    let one = ctx.integer(Integer::ONE)?;
    let length = sum_products(ctx, q.into_iter(), q.into_iter())?;
    let specified = match args.get(1) {
        Some(Value::Expr(first)) => Some(*first),
        _ => None,
    };
    if verin_core_functions::decide(ctx, relation(ctx, F::Equal, length, zero)?)? == Truth::True {
        let r = if let Some(first) = specified {
            if affine::mirror_normal(ctx, first)?.is_none() {
                return Err(invalid("first", "give a Reflection"));
            }
            first
        } else {
            affine::mirror(ctx, make(ctx, VECTOR, &[one, zero, zero])?)?
        };
        return guarded_values(ctx, &[r, r], &guards);
    }
    let first = if let Some(first) = specified {
        first
    } else {
        let mut normal = None;
        for candidate in [
            [zero, z, negate(ctx, y)?],
            [negate(ctx, z)?, zero, x],
            [y, negate(ctx, x)?, zero],
        ] {
            let squared = sum_products(ctx, candidate.into_iter(), candidate.into_iter())?;
            if verin_core_functions::decide(ctx, relation(ctx, F::Greater, squared, zero)?)?
                == Truth::True
            {
                normal = Some(make(ctx, VECTOR, &candidate)?);
                break;
            }
        }
        affine::mirror(
            ctx,
            normal.ok_or_else(|| {
                invalid(
                    "rotation",
                    "cannot choose a canonical mirror without a proved nonzero axis",
                )
            })?,
        )?
    };
    let n =
        affine::mirror_normal(ctx, first)?.ok_or_else(|| invalid("first", "give a Reflection"))?;
    let (n, extra) = entries(ctx, n, VECTOR)?;
    guards.extend(extra);
    let &[a, b, c] = n.as_ref() else {
        return Err(invalid("first", "give a three-dimensional mirror"));
    };
    let dot = sum_products(ctx, q.into_iter(), n.iter().copied())?;
    operations::require(
        ctx,
        relation(ctx, F::Equal, dot, zero)?,
        &mut guards,
        "first",
        "the first mirror must contain the rotation axis",
    )?;
    // q rotates the first normal by half the spatial angle via w*n + q_vec × n.
    let component = |n, x, y, a, b| {
        ctx.add(
            ctx.multiply(w, n)?,
            subtract(ctx, ctx.multiply(x, b)?, ctx.multiply(y, a)?)?,
        )
    };
    let second = make(
        ctx,
        VECTOR,
        &[
            component(a, y, z, b, c)?,
            component(b, z, x, c, a)?,
            component(c, x, y, a, b)?,
        ],
    )?;
    guarded_values(ctx, &[first, affine::mirror(ctx, second)?], &guards)
}
