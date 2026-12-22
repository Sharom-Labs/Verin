//! Explicit standard-frame vectors and points. The registered heads keep
//! ordered components as expression children, including for substitution.

use verin_kernel::{
    BuiltinFunction as F, Construction, Ctx, Error, ErrorKind, Expr, Facts, FunctionDescriptor,
    FunctionId, Integer, NodeView, RegistrationError, RegistryBuilder, RuleOutcome, Shape, Truth,
    Value,
};

use crate::matrix::split_guards;
use crate::operations::{expression, invalid, size};

const VECTOR: &str = "Vector";
const POINT: &str = "Point";
const WORLD: &str = "frame_world";

pub(crate) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    for name in [VECTOR, POINT, WORLD] {
        builder.function(FunctionDescriptor {
            name: name.into(),
            decorations: Default::default(),
            arity: (name == WORLD).then_some(0),
            properties: Default::default(),
            construct: (name != WORLD).then_some(validate),
            facts: (name != WORLD).then_some(facts),
        })?;
    }
    builder.operation("frame.world", |ctx, _| {
        Ok(Value::Expr(make(ctx, WORLD, &[])?))
    })?;
    builder.operation("vector", |ctx, args| construct(ctx, args, VECTOR))?;
    builder.operation("point", |ctx, args| construct(ctx, args, POINT))?;
    builder.operation("vector.components", |ctx, args| {
        components(ctx, args, VECTOR)
    })?;
    builder.operation("point.coordinates", |ctx, args| {
        components(ctx, args, POINT)
    })?;
    builder.operation("vector.dimension", |ctx, args| {
        let value = expression("dimension", args, 0)?;
        let (entries, _) = entries(ctx, value, VECTOR)?;
        Ok(Value::Integer(Integer::from_u64(entries.len() as u64)))
    })?;
    builder.operation("vector.component", component)?;
    builder.operation("vector.dot", |ctx, args| products(ctx, args, false))?;
    builder.operation("vector.cross", |ctx, args| products(ctx, args, true))?;
    builder.operation("vector.norm", norm)?;
    Ok(())
}

fn validate(c: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    if c.arguments().is_empty() {
        return Err(invalid(
            "components",
            "give at least one finite scalar component",
        ));
    }
    for &e in c.arguments() {
        if !is_scalar(c.ctx(), e)? {
            return Err(invalid("components", "give finite scalar components"));
        }
    }
    Ok(RuleOutcome::Keep)
}

fn is_scalar(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    let f = ctx.facts(e)?;
    Ok(f.is_finite_scalar())
}

fn facts(ctx: &Ctx<'_>, _: FunctionId, values: &[Expr]) -> Facts {
    let mut f = Facts::default();
    if let Ok(n) = ctx.integer(Integer::from_u64(values.len() as u64)) {
        f.domain.shape = Some(Shape(vec![n]));
    }
    f
}

fn make(ctx: &Ctx<'_>, name: &str, entries: &[Expr]) -> Result<Expr, Error> {
    let id = ctx.registry().function(name).ok_or_else(|| {
        Error::new(
            ErrorKind::Internal,
            "geometric constructor is not registered",
        )
    })?;
    ctx.construct(id, entries)
}

fn frame_guards(ctx: &Ctx<'_>, arg: Option<&Value>) -> Result<Vec<Expr>, Error> {
    match arg {
        None | Some(Value::Nothing) => return Ok(Vec::new()),
        Some(Value::Expr(e)) => {
            let (frame, guards) = split_guards(ctx, ctx.force(*e)?)?;
            if frame == make(ctx, WORLD, &[])? {
                return Ok(guards);
            }
        }
        _ => {}
    }
    Err(invalid(
        "frame",
        "use Frame.world for standard-frame components",
    ))
}

fn construct(ctx: &Ctx<'_>, args: &[Value], name: &str) -> Result<Value, Error> {
    let guards = frame_guards(ctx, args.get(1))?;
    let Some(Value::List(args)) = args.first() else {
        return Err(invalid("components", "give the ordered scalar components"));
    };
    let values = (0..args.len())
        .map(|i| expression(name, args, i))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(Value::Expr(
        ctx.guarded(make(ctx, name, &values)?, &guards)?,
    ))
}

fn entries<'w>(ctx: &Ctx<'w>, value: Expr, name: &str) -> Result<(&'w [Expr], Vec<Expr>), Error> {
    let (value, guards) = split_guards(ctx, ctx.force(value)?)?;
    if let NodeView::Call {
        function,
        arguments,
    } = ctx.view(value)?
        && Some(function) == ctx.registry().function(name)
    {
        return Ok((arguments, guards));
    }
    Err(invalid("value", format!("use a {name} in Frame.world")))
}

fn components(ctx: &Ctx<'_>, args: &[Value], name: &str) -> Result<Value, Error> {
    let (values, mut guards) = entries(ctx, expression(name, args, 0)?, name)?;
    guards.extend(frame_guards(ctx, args.get(1))?);
    Ok(Value::List(
        values
            .iter()
            .map(|&e| ctx.guarded(e, &guards).map(Value::Expr))
            .collect::<Result<_, _>>()?,
    ))
}

fn component(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let (values, guards) = entries(ctx, expression("component", args, 0)?, VECTOR)?;
    let index = size(args, 1, "index")?;
    let value = *values.get(index).ok_or_else(|| {
        invalid(
            "index",
            "use a zero-based index below the vector's dimension",
        )
    })?;
    Ok(Value::Expr(ctx.guarded(value, &guards)?))
}

fn matching(a: &[Expr], b: &[Expr]) -> Result<(), Error> {
    if a.len() == b.len() {
        Ok(())
    } else {
        Err(Error::new(
            ErrorKind::ShapeMismatch,
            "the operands must have the same dimension",
        ))
    }
}

fn negate(ctx: &Ctx<'_>, x: Expr) -> Result<Expr, Error> {
    ctx.multiply(ctx.integer(Integer::from_i64(-1))?, x)
}

fn subtract(ctx: &Ctx<'_>, x: Expr, y: Expr) -> Result<Expr, Error> {
    ctx.add(x, negate(ctx, y)?)
}

fn products(ctx: &Ctx<'_>, args: &[Value], cross: bool) -> Result<Value, Error> {
    let (a, mut guards) = entries(ctx, expression("vector product", args, 0)?, VECTOR)?;
    let (b, other) = entries(ctx, expression("vector product", args, 1)?, VECTOR)?;
    guards.extend(other);
    matching(a, b)?;
    let result = if cross {
        if a.len() != 3 {
            return Err(Error::new(
                ErrorKind::ShapeMismatch,
                "the cross product requires two 3D vectors",
            ));
        }
        let component = |i, j| subtract(ctx, ctx.multiply(a[i], b[j])?, ctx.multiply(a[j], b[i])?);
        make(
            ctx,
            VECTOR,
            &[component(1, 2)?, component(2, 0)?, component(0, 1)?],
        )?
    } else {
        let terms = a
            .iter()
            .zip(b)
            .map(|(&x, &y)| ctx.multiply(x, y))
            .collect::<Result<Vec<_>, _>>()?;
        ctx.construct_builtin(F::Add, &terms)?
    };
    Ok(Value::Expr(ctx.guarded(result, &guards)?))
}

fn norm(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let (values, mut guards) = entries(ctx, expression("norm", args, 0)?, VECTOR)?;
    guards.extend(frame_guards(ctx, args.get(2))?);
    let two = ctx.integer(Integer::from_i64(2))?;
    let p = match args.get(1) {
        Some(Value::Expr(p)) => {
            let (p, exponent_guards) = split_guards(ctx, ctx.force(*p)?)?;
            guards.extend(exponent_guards);
            p
        }
        None | Some(Value::Nothing) => two,
        _ => {
            return Err(invalid(
                "p",
                "give a real exponent at least one, or infinity",
            ));
        }
    };
    let one = ctx.integer(Integer::ONE)?;
    let minus_one = ctx.integer(Integer::from_i64(-1))?;
    let infinity = ctx.construct_builtin(F::Infinity, &[])?;
    let absolute = |x| ctx.construct_builtin(F::Magnitude, &[x]);
    let result = if p == infinity {
        // max(x, y) for nonnegative reals, without a new public function.
        let half = ctx.power(two, minus_one)?;
        values
            .iter()
            .try_fold(ctx.integer(Integer::ZERO)?, |x, &y| {
                let y = absolute(y)?;
                ctx.multiply(
                    half,
                    ctx.add(ctx.add(x, y)?, absolute(subtract(ctx, x, y)?)?)?,
                )
            })?
    } else {
        if p != two {
            // Comparisons are expression constructors, not decisions. Keep
            // only undecided bounds and reject an exponent proved out of range.
            let reals = make(ctx, "Reals", &[])?;
            for condition in [
                ctx.construct_builtin(F::Element, &[p, reals])?,
                ctx.construct_builtin(F::GreaterOrEqual, &[p, one])?,
            ] {
                match verin_core_functions::decide(ctx, condition)? {
                    Truth::True => {}
                    Truth::False => {
                        return Err(invalid(
                            "p",
                            "give a real exponent at least one, or infinity",
                        ));
                    }
                    Truth::Unknown | Truth::UnknownWith(_) => guards.push(condition),
                }
            }
        }
        let terms = values
            .iter()
            .map(|&x| ctx.power(absolute(x)?, p))
            .collect::<Result<Vec<_>, _>>()?;
        let sum = ctx.construct_builtin(F::Add, &terms)?;
        if p == two {
            ctx.construct_builtin(F::Sqrt, &[sum])?
        } else {
            ctx.power(sum, ctx.power(p, minus_one)?)?
        }
    };
    Ok(Value::Expr(ctx.guarded(result, &guards)?))
}

/// Arithmetic notation shared by the bindings.
#[doc(hidden)]
#[derive(Clone, Copy)]
pub enum GeometryArithmetic {
    Add,
    Subtract,
    Multiply,
    Divide,
    Power,
}

/// Handles an explicit vector or point operand, or declines for ordinary values.
#[doc(hidden)]
pub fn geometry_binary(
    ctx: &Ctx<'_>,
    op: GeometryArithmetic,
    a: Expr,
    b: Expr,
) -> Result<Option<Expr>, Error> {
    use GeometryArithmetic::{Add, Divide, Multiply, Power, Subtract};
    let geometry = |expr| -> Result<Option<_>, Error> {
        if !ctx
            .facts(expr)?
            .domain
            .shape
            .as_ref()
            .is_some_and(|shape| shape.0.len() == 1)
        {
            return Ok(None);
        }
        let (value, guards) = split_guards(ctx, ctx.force(expr)?)?;
        if let NodeView::Call {
            function,
            arguments,
        } = ctx.view(value)?
        {
            for name in [VECTOR, POINT] {
                if Some(function) == ctx.registry().function(name) {
                    return Ok(Some((name, arguments, guards)));
                }
            }
        }
        Ok(None)
    };
    let (a_kind, b_kind) = (geometry(a)?, geometry(b)?);
    let (head, terms, guards) = match (op, a_kind, b_kind) {
        (_, None, None) => return Ok(None),
        (Add | Subtract, Some((ak, a, mut guards)), Some((bk, b, right))) => {
            matching(a, b)?;
            guards.extend(right);
            let head = match (op, ak, bk) {
                (Add, VECTOR, VECTOR) | (Subtract, VECTOR, VECTOR) | (Subtract, POINT, POINT) => {
                    VECTOR
                }
                (Add, POINT, VECTOR) | (Add, VECTOR, POINT) | (Subtract, POINT, VECTOR) => POINT,
                _ => {
                    return Err(invalid(
                        "operands",
                        "subtract two points or translate a point by a vector",
                    ));
                }
            };
            let terms = a
                .iter()
                .zip(b)
                .map(|(&x, &y)| {
                    if matches!(op, Add) {
                        ctx.add(x, y)
                    } else {
                        subtract(ctx, x, y)
                    }
                })
                .collect::<Result<Vec<_>, _>>()?;
            (head, terms, guards)
        }
        (Multiply | Divide, Some((VECTOR, v, guards)), None)
        | (Multiply, None, Some((VECTOR, v, guards))) => {
            let scalar = if ctx.facts(a)?.domain.shape.is_none() {
                a
            } else {
                b
            };
            if !is_scalar(ctx, scalar)? {
                return Err(invalid("scalar", "scale a vector by a finite scalar"));
            }
            let scalar = if matches!(op, Divide) {
                ctx.power(scalar, ctx.integer(Integer::from_i64(-1))?)?
            } else {
                scalar
            };
            let terms = v
                .iter()
                .map(|&x| ctx.multiply(x, scalar))
                .collect::<Result<Vec<_>, _>>()?;
            (VECTOR, terms, guards)
        }
        (Add | Subtract | Multiply | Divide | Power, _, _) => {
            return Err(invalid(
                "operands",
                "use two vectors for addition or subtraction, a scalar for scaling, or dot or cross for vector products",
            ));
        }
    };
    Ok(Some(ctx.guarded(make(ctx, head, &terms)?, &guards)?))
}
