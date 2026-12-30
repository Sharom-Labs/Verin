//! Explicit standard-frame vectors and points. The registered heads keep
//! ordered components as expression children, including for substitution.

use std::borrow::Cow;

use verin_kernel::{
    BuiltinFunction as F, Construction, Ctx, Error, ErrorKind, Expr, FactBits, Facts, FunctionId,
    Integer, NodeView, NotationMetadata, PropertyValue, RuleOutcome, Shape, StaticNotation as N,
    StaticNotations, Truth, Value,
};

use crate::matrix::split_guards;
use crate::operations::{expression, invalid};

mod affine;
mod frames;
mod operations;
mod rotations;

pub(crate) use affine::NOTATIONS as AFFINE_NOTATIONS;
pub(crate) use frames::NOTATIONS as FRAME_NOTATIONS;
pub(crate) use rotations::NOTATIONS as ROTATION_NOTATIONS;

const COVECTOR: &str = "Covector";
const VECTOR: &str = "Vector";
const POINT: &str = "Point";
const WORLD: &str = "frame_world";
const COMPONENT: &str = "vector_component";

static ROWS: [N; 28] = [
    N::head(COVECTOR, 0)
        .with_variable_arity()
        .with_metadata(geometric_value),
    N::head(POINT, 0)
        .with_variable_arity()
        .with_metadata(geometric_value),
    N::head(VECTOR, 0)
        .with_variable_arity()
        .with_metadata(geometric_value),
    N::operation(
        "frame.world",
        |ctx, _| Ok(Value::Expr(make(ctx, WORLD, &[])?)),
        0,
    ),
    N::head(WORLD, 0),
    N::operation("point", |ctx, args| construct(ctx, args, POINT), 0),
    N::operation("point.angle_to", operations::angle, 0),
    N::operation("point.apply_each", operations::apply_each, 0),
    N::operation(
        "point.coordinates",
        |ctx, args| components(ctx, args, POINT),
        0,
    ),
    N::operation("point.distance", operations::distance, 0),
    N::operation("point.lerp", operations::lerp, 0),
    N::operation("point.midpoint", operations::midpoint, 0),
    N::operation("vector", |ctx, args| construct(ctx, args, VECTOR), 0),
    N::operation("vector.angle_to", operations::angle, 0),
    N::operation("vector.apply_each", operations::apply_each, 0),
    N::operation("vector.component", component, 0),
    N::operation(
        "vector.components",
        |ctx, args| components(ctx, args, VECTOR),
        0,
    ),
    N::operation("vector.cross", |ctx, args| products(ctx, args, true), 0),
    N::operation(
        "vector.dimension",
        |ctx, args| {
            let (value, guards) = split_guards(ctx, ctx.force(expression("dimension", args, 0)?)?)?;
            Ok(Value::Expr(
                ctx.guarded(dimension(ctx, value, VECTOR)?, &guards)?,
            ))
        },
        0,
    ),
    N::operation("vector.dot", |ctx, args| products(ctx, args, false), 0),
    N::operation("vector.filled", operations::filled, 0),
    N::operation("vector.inner", operations::inner, 0),
    N::operation("vector.lerp", operations::lerp, 0),
    N::operation("vector.norm", norm, 0),
    N::operation("vector.normalize", operations::normalize, 0),
    N::operation("vector.outer", operations::outer, 0),
    N::operation("vector.slerp", rotations::vector_slerp, 0),
    N::head(COMPONENT, 2).with_metadata(projection),
];
pub(crate) const NOTATIONS: StaticNotations = StaticNotations::new(&ROWS);

fn geometric_value(_: &str) -> NotationMetadata {
    NotationMetadata {
        construct: Some(validate),
        facts: Some(facts),
        properties: &[(
            verin_core_functions::DEFINED_WITH_ARGUMENTS,
            PropertyValue::Flag(true),
        )],
    }
}

fn projection(_: &str) -> NotationMetadata {
    NotationMetadata {
        construct: Some(construct_component),
        facts: Some(component_facts),
        // Construction discharges or retains the index bound. The call has
        // no additional definedness condition beyond its arguments.
        properties: &[(verin_core_functions::TOTAL, PropertyValue::Flag(true))],
    }
}

fn validate(c: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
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

/// Construct a standard-frame vector from ordered scalar components.
pub(crate) fn vector(ctx: &Ctx<'_>, components: &[Expr]) -> Result<Expr, Error> {
    make(ctx, VECTOR, components)
}

pub(crate) fn explicit_vector<'w>(ctx: &Ctx<'w>, value: Expr) -> Result<Option<&'w [Expr]>, Error> {
    Ok(match ctx.view(value)? {
        NodeView::Call {
            function,
            arguments,
        } if Some(function) == ctx.registry().function(VECTOR) => Some(arguments),
        _ => None,
    })
}

type Components<'w> = (Cow<'w, [Expr]>, Vec<Expr>);

/// Read a Vector's components, excluding points and covectors.
pub(crate) fn vector_entries<'w>(
    ctx: &Ctx<'w>,
    value: Expr,
) -> Result<Option<Components<'w>>, Error> {
    if let Some(entries) = explicit_vector(ctx, value)? {
        return Ok(Some((Cow::Borrowed(entries), Vec::new())));
    }
    if geometry_kind(ctx, value)? != Some(VECTOR) {
        return Ok(None);
    }
    entries(ctx, value, VECTOR).map(Some)
}

/// Materialize a vector as a column for an internal operation on expressions.
pub(crate) fn vector_column(ctx: &Ctx<'_>, value: Expr) -> Result<Option<Expr>, Error> {
    let Some((components, guards)) = vector_entries(ctx, value)? else {
        return Ok(None);
    };
    let column = crate::matrix::build(ctx, components.len(), 1, &components)?;
    Ok(Some(ctx.guarded(column, &guards)?))
}

fn construct(ctx: &Ctx<'_>, args: &[Value], name: &str) -> Result<Value, Error> {
    let frame = frames::argument(ctx, args.get(1))?;
    let Some(Value::List(args)) = args.first() else {
        return Err(invalid("components", "give the ordered scalar components"));
    };
    let values = (0..args.len())
        .map(|i| expression(name, args, i))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(Value::Expr(frames::in_world(
        ctx,
        frame,
        make(ctx, name, &values)?,
    )?))
}

fn head(ctx: &Ctx<'_>, e: Expr, name: &str) -> Result<bool, Error> {
    Ok(matches!(ctx.view(e)?, NodeView::Call { function, .. }
        if Some(function) == ctx.registry().function(name)))
}

fn geometry_kind(ctx: &Ctx<'_>, value: Expr) -> Result<Option<&'static str>, Error> {
    let facts = ctx.facts(value)?;
    if !facts.domain.shape.as_ref().is_some_and(|s| s.0.len() == 1) {
        return Ok(None);
    }
    let point_domain = match facts.domain.custom {
        Some(domain) => head(ctx, domain, "EuclideanSpace")?,
        None => false,
    };
    if head(ctx, value, POINT)? || point_domain {
        return Ok(Some(POINT));
    }
    if head(ctx, value, COVECTOR)? || head(ctx, value, "coordinate_covector")? {
        return Ok(Some(COVECTOR));
    }
    Ok(Some(VECTOR))
}

fn dimension(ctx: &Ctx<'_>, value: Expr, name: &str) -> Result<Expr, Error> {
    let kind = geometry_kind(ctx, value)?;
    if (kind == Some(name) || (name == VECTOR && kind == Some(COVECTOR)))
        && let Some(shape) = &ctx.facts(value)?.domain.shape
        && let [n] = shape.0.as_slice()
    {
        return Ok(*n);
    }
    Err(invalid("value", format!("use a {name} in Frame.world")))
}

fn explicit_entries<'w>(ctx: &Ctx<'w>, value: Expr) -> Result<Option<&'w [Expr]>, Error> {
    if let NodeView::Call {
        function,
        arguments,
    } = ctx.view(value)?
        && [VECTOR, POINT, COVECTOR]
            .iter()
            .any(|name| Some(function) == ctx.registry().function(name))
    {
        return Ok(Some(arguments));
    }
    Ok(None)
}

fn construct_component(c: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = c.ctx();
    let &[value, i] = c.arguments() else {
        unreachable!()
    };
    let Some(kind) = geometry_kind(ctx, value)? else {
        return Err(invalid("value", "use a vector or point"));
    };
    let NodeView::Integer(index) = ctx.view(i)? else {
        return Err(invalid("index", "use a nonnegative integer index"));
    };
    if index.is_negative() {
        return Err(invalid("index", "use a nonnegative integer index"));
    }
    let n = dimension(ctx, value, kind)?;
    let condition = ctx.construct_builtin(F::Less, &[i, n])?;
    match verin_core_functions::decide(ctx, condition)? {
        Truth::False => {
            return Err(invalid(
                "index",
                "use a zero-based index below the vector's dimension",
            ));
        }
        Truth::True => {}
        Truth::Unknown | Truth::UnknownWith(_) => c.require(condition),
    }
    if let Some(entries) = explicit_entries(ctx, value)? {
        let i = index
            .to_i64()
            .and_then(|i| usize::try_from(i).ok())
            .and_then(|i| entries.get(i))
            .copied()
            .ok_or_else(|| {
                invalid(
                    "index",
                    "use a zero-based index below the vector's dimension",
                )
            })?;
        return Ok(RuleOutcome::Replace(i));
    }
    Ok(RuleOutcome::Keep)
}

fn component_facts(ctx: &Ctx<'_>, _: FunctionId, args: &[Expr]) -> Facts {
    let mut f = Facts::default();
    if let Ok(value) = ctx.facts(args[0]) {
        f.domain.standard = value.domain.standard;
        f.bits = FactBits(FactBits::SCALAR);
    }
    f
}

fn entries<'w>(ctx: &Ctx<'w>, value: Expr, name: &str) -> Result<Components<'w>, Error> {
    let (value, guards) = split_guards(ctx, ctx.force(value)?)?;
    if is_chart_field(ctx, value)? {
        return Err(invalid(
            "value",
            "this operation needs a geometric value in the standard frame, not a chart field",
        ));
    }
    let n = dimension(ctx, value, name)?;
    if let Some(entries) = explicit_entries(ctx, value)? {
        return Ok((Cow::Borrowed(entries), guards));
    }
    let NodeView::Integer(n) = ctx.view(n)? else {
        return Err(invalid(
            "dimension",
            "give a known dimension to enumerate the components",
        ));
    };
    let n = n
        .to_i64()
        .and_then(|i| u32::try_from(i).ok())
        .ok_or_else(|| invalid("dimension", "the component list is too large"))?;
    let entries = (0..n)
        .map(|i| {
            ctx.check()?;
            let i = ctx.integer(Integer::from_u64(u64::from(i)))?;
            make(ctx, COMPONENT, &[value, i])
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok((Cow::Owned(entries), guards))
}

fn is_chart_field(ctx: &Ctx<'_>, value: Expr) -> Result<bool, Error> {
    Ok(head(ctx, value, "coordinate_vector")? || head(ctx, value, "coordinate_covector")?)
}

fn chart_components<'w>(ctx: &Ctx<'w>, value: Expr) -> Result<&'w [Expr], Error> {
    if let NodeView::Call {
        arguments: &[_, components],
        ..
    } = ctx.view(value)?
        && let NodeView::Call {
            function,
            arguments,
        } = ctx.view(components)?
        && function == F::Tuple.id()
    {
        return Ok(arguments);
    }
    Err(invalid("value", "give a coordinate field"))
}

fn components(ctx: &Ctx<'_>, args: &[Value], name: &str) -> Result<Value, Error> {
    let value = ctx.force(expression(name, args, 0)?)?;
    let (plain, _) = split_guards(ctx, value)?;
    if is_chart_field(ctx, plain)? {
        if !matches!(args.get(1), None | Some(Value::Nothing)) {
            return Err(invalid(
                "frame",
                "use in_coordinates to change the basis of a coordinate field",
            ));
        }
        let (_, guards) = split_guards(ctx, value)?;
        return Ok(Value::List(
            chart_components(ctx, plain)?
                .iter()
                .map(|&e| ctx.guarded(e, &guards).map(Value::Expr))
                .collect::<Result<_, _>>()?,
        ));
    }
    let frame = frames::argument(ctx, args.get(1))?;
    let value = frames::from_world(ctx, frame, value)?;
    let (values, guards) = entries(ctx, value, name)?;
    Ok(Value::List(
        values
            .iter()
            .map(|&e| ctx.guarded(e, &guards).map(Value::Expr))
            .collect::<Result<_, _>>()?,
    ))
}

fn component(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let value = expression("component", args, 0)?;
    let (value, guards) = split_guards(ctx, ctx.force(value)?)?;
    dimension(ctx, value, VECTOR)?;
    let Some(Value::Integer(index)) = args.get(1) else {
        return Err(invalid("index", "use a nonnegative integer index"));
    };
    if is_chart_field(ctx, value)? {
        let values = chart_components(ctx, value)?;
        let Some(e) = index
            .to_i64()
            .and_then(|i| usize::try_from(i).ok())
            .and_then(|i| values.get(i))
        else {
            return Err(invalid(
                "index",
                "use a zero-based index below the vector's dimension",
            ));
        };
        return Ok(Value::Expr(ctx.guarded(*e, &guards)?));
    }
    let i = ctx.integer(index.clone())?;
    Ok(Value::Expr(
        ctx.guarded(make(ctx, COMPONENT, &[value, i])?, &guards)?,
    ))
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

fn unit_vector(ctx: &Ctx<'_>, value: Expr) -> Result<bool, Error> {
    match ctx.facts(value)?.domain.custom {
        Some(domain) => head(ctx, domain, "UnitVectors"),
        None => Ok(false),
    }
}

fn products(ctx: &Ctx<'_>, args: &[Value], cross: bool) -> Result<Value, Error> {
    let left = expression("vector product", args, 0)?;
    let right = expression("vector product", args, 1)?;
    let dot = |a: &[Expr], b: &[Expr]| -> Result<Expr, Error> {
        let terms = a
            .iter()
            .zip(b.iter())
            .map(|(&x, &y)| ctx.multiply(x, y))
            .collect::<Result<Vec<_>, _>>()?;
        ctx.construct_builtin(F::Add, &terms)
    };
    if !cross {
        let (left, mut guards) = split_guards(ctx, ctx.force(left)?)?;
        let (right, other) = split_guards(ctx, ctx.force(right)?)?;
        let left_field = is_chart_field(ctx, left)?;
        let right_field = is_chart_field(ctx, right)?;
        if left_field || right_field {
            let chart = |field| match ctx.view(field)? {
                NodeView::Call {
                    arguments: &[chart, _],
                    ..
                } => Ok(chart),
                _ => Err(invalid("value", "give a coordinate field")),
            };
            if !left_field || !right_field || chart(left)? != chart(right)? {
                return Err(invalid(
                    "value",
                    "use in_coordinates to put both fields in the same basis",
                ));
            }
            guards.extend(other);
            let a = chart_components(ctx, left)?;
            let b = chart_components(ctx, right)?;
            matching(a, b)?;
            return Ok(Value::Expr(ctx.guarded(dot(a, b)?, &guards)?));
        }
        if left == right && unit_vector(ctx, left)? {
            guards.extend(other);
            return Ok(Value::Expr(
                ctx.guarded(ctx.integer(Integer::ONE)?, &guards)?,
            ));
        }
    }
    let (a, mut guards) = entries(ctx, left, VECTOR)?;
    let (b, other) = entries(ctx, right, VECTOR)?;
    guards.extend(other);
    matching(&a, &b)?;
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
        dot(&a, &b)?
    };
    Ok(Value::Expr(ctx.guarded(result, &guards)?))
}

fn norm(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let value = expression("norm", args, 0)?;
    let frame = frames::argument(ctx, args.get(2))?;
    let value = frames::from_world(ctx, frame, value)?;
    let (plain, mut guards) = split_guards(ctx, ctx.force(value)?)?;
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
    if p == two && unit_vector(ctx, plain)? {
        return Ok(Value::Expr(ctx.guarded(one, &guards)?));
    }
    let (values, extra) = entries(ctx, plain, VECTOR)?;
    guards.extend(extra);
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

/// Left application and composition of rigid transforms.
#[doc(hidden)]
pub fn transform_binary(
    ctx: &Ctx<'_>,
    op: GeometryArithmetic,
    a: Expr,
    b: Expr,
) -> Result<Option<Expr>, Error> {
    let is_transform = |value| {
        let (value, _) = split_guards(ctx, value)?;
        Ok::<_, Error>((
            affine::is_affine(ctx, value)?,
            frames::is_rigid(ctx, value)? || rotations::parts(ctx, value)?.is_some(),
        ))
    };
    let ((a_affine, a_orthogonal), (b_affine, b_orthogonal)) = (is_transform(a)?, is_transform(b)?);
    let (left, right) = (a_affine || a_orthogonal, b_affine || b_orthogonal);
    match (op, left, right) {
        (_, false, false) => Ok(None),
        (GeometryArithmetic::Multiply, true, true) if a_affine || b_affine => {
            affine::compose(ctx, a, b).map(Some)
        }
        (GeometryArithmetic::Multiply, true, true) => frames::compose(ctx, a, b).map(Some),
        (GeometryArithmetic::Multiply, true, false) if a_affine => {
            affine::apply(ctx, a, b).map(Some)
        }
        (GeometryArithmetic::Multiply, true, false) => frames::apply(ctx, a, b).map(Some),
        (GeometryArithmetic::Multiply, false, true) => Err(Error::new(
            ErrorKind::InvalidArgument {
                parameter: "operands".into(),
            },
            "Verin applies transforms on the left: write R * v. A row-vector chain v * A * B becomes B * A * v",
        )),
        _ => Err(invalid(
            "operands",
            "use multiplication to apply or compose transforms",
        )),
    }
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
            .is_some_and(|s| s.0.len() == 1)
        {
            return Ok(None);
        }
        let (value, _) = split_guards(ctx, ctx.force(expr)?)?;
        let Some(kind) = geometry_kind(ctx, value)? else {
            return Ok(None);
        };
        let (values, guards) = entries(ctx, expr, kind)?;
        Ok(Some((kind, values, guards)))
    };
    let (a_kind, b_kind) = (geometry(a)?, geometry(b)?);
    let (head, terms, guards) = match (op, a_kind, b_kind) {
        (_, None, None) => return Ok(None),
        (Add | Subtract, Some((ak, a, mut guards)), Some((bk, b, right))) => {
            matching(&a, &b)?;
            guards.extend(right);
            let head = match (op, ak, bk) {
                (Add, VECTOR, VECTOR) | (Subtract, VECTOR, VECTOR) | (Subtract, POINT, POINT) => {
                    VECTOR
                }
                (Add | Subtract, COVECTOR, COVECTOR) => COVECTOR,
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
                .zip(b.iter())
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
        (Multiply | Divide, Some((kind @ (VECTOR | COVECTOR), v, guards)), None)
        | (Multiply, None, Some((kind @ (VECTOR | COVECTOR), v, guards))) => {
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
            (kind, terms, guards)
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
