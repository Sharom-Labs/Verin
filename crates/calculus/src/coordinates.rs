//! Orthogonal Euclidean charts. The chart specification contains only names
//! and placement, so scalar coordinate symbols can own it without a cycle.

use verin_kernel::{
    BuiltinFunction as F, Construction, Ctx, Decorations, Error, Expr, Facts, FunctionId, IdMap,
    Integer, NodeView, NotationMetadata, PropertyValue, RuleOutcome, Shape, StaticNotation as N,
    StaticNotations, SymbolOptions, Value,
};

const CARTESIAN: &str = "coordinates_cartesian";
const POLAR: &str = "coordinates_polar";
const CYLINDRICAL: &str = "coordinates_cylindrical";
const SPHERICAL: &str = "coordinates_spherical";
const DOMAIN: &str = "coordinate_domain";
const VECTOR: &str = "coordinate_vector";
const COVECTOR: &str = "coordinate_covector";

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Kind {
    Cartesian,
    Polar,
    Cylindrical,
    Spherical,
}

static ROWS: [N; 15] = [
    N::head(COVECTOR, 2).with_metadata(field_metadata),
    N::head(DOMAIN, 3).with_metadata(domain_metadata),
    N::new(VECTOR, 2, vector, field_metadata),
    N::operation(
        "coordinates.cartesian",
        |ctx, args| constructor(ctx, args, CARTESIAN),
        0,
    ),
    N::operation(
        "coordinates.cylindrical",
        |ctx, args| constructor(ctx, args, CYLINDRICAL),
        0,
    ),
    N::operation(
        "coordinates.polar",
        |ctx, args| constructor(ctx, args, POLAR),
        0,
    ),
    N::operation(
        "coordinates.spherical",
        |ctx, args| constructor(ctx, args, SPHERICAL),
        0,
    ),
    N::head(CARTESIAN, 2).with_metadata(chart_metadata),
    N::head(CYLINDRICAL, 2).with_metadata(chart_metadata),
    N::head(POLAR, 2).with_metadata(chart_metadata),
    N::head(SPHERICAL, 2).with_metadata(chart_metadata),
    N::operation("coordinates_unpack", unpack, 0),
    N::operation("vector.in_coordinates", in_coordinates, 0),
    N::operation("vector.is_conservative", crate::potential::conservative, 0),
    N::operation("vector.potential", crate::potential::potential, 0),
];
pub(crate) const NOTATIONS: StaticNotations = StaticNotations::new(&ROWS);

fn invalid(parameter: &str, message: &str) -> Error {
    crate::invalid(parameter, message)
}
fn head(ctx: &Ctx<'_>, name: &str, args: &[Expr]) -> Result<Expr, Error> {
    let function = ctx
        .registry()
        .function(name)
        .ok_or_else(|| invalid("coordinates", "coordinate notation is not registered"))?;
    ctx.construct(function, args)
}
fn tuple(ctx: &Ctx<'_>, fields: &[Expr]) -> Result<Expr, Error> {
    ctx.construct_builtin(F::Tuple, fields)
}
fn items<'w>(ctx: &Ctx<'w>, value: Expr) -> Result<&'w [Expr], Error> {
    match ctx.view(value)? {
        NodeView::Call {
            function,
            arguments,
        } if function == F::Tuple.id() => Ok(arguments),
        _ => Err(invalid("coordinates", "give a tuple of coordinate data")),
    }
}
fn plain<'w>(ctx: &Ctx<'w>, value: Expr) -> Result<(Expr, &'w [Expr]), Error> {
    Ok(match ctx.view(value)? {
        NodeView::Guarded { value, conditions } => (value, conditions),
        _ => (value, &[]),
    })
}

fn name_node(ctx: &Ctx<'_>, name: &str) -> Result<Expr, Error> {
    let bytes = name
        .bytes()
        .map(|b| ctx.integer(Integer::from_u64(u64::from(b))))
        .collect::<Result<Vec<_>, _>>()?;
    tuple(ctx, &bytes)
}

fn name_of(ctx: &Ctx<'_>, node: Expr) -> Result<String, Error> {
    let bytes = items(ctx, node)?
        .iter()
        .map(|&x| {
            let NodeView::Integer(i) = ctx.view(x)? else {
                return Err(invalid("coordinates", "invalid coordinate name"));
            };
            i.to_i64()
                .and_then(|i| u8::try_from(i).ok())
                .ok_or_else(|| invalid("coordinates", "invalid coordinate name"))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let name =
        String::from_utf8(bytes).map_err(|_| invalid("coordinates", "invalid coordinate name"))?;
    if name.is_empty() || name.chars().any(|c| c.is_whitespace() || c.is_control()) {
        return Err(invalid(
            "coordinates",
            "give one nonempty name per coordinate",
        ));
    }
    Ok(name)
}

fn spec(ctx: &Ctx<'_>, chart: Expr) -> Result<Option<(Kind, Expr, Expr)>, Error> {
    let NodeView::Call {
        function,
        arguments: &[names, frame],
    } = ctx.view(chart)?
    else {
        return Ok(None);
    };
    let kind = match ctx
        .registry()
        .function_descriptor(function)
        .map(|d| d.name.as_str())
    {
        Some(CARTESIAN) => Kind::Cartesian,
        Some(POLAR) => Kind::Polar,
        Some(CYLINDRICAL) => Kind::Cylindrical,
        Some(SPHERICAL) => Kind::Spherical,
        _ => return Ok(None),
    };
    Ok(Some((kind, names, frame)))
}

fn chart_metadata(_: &str) -> NotationMetadata {
    NotationMetadata {
        construct: Some(validate_chart),
        facts: None,
        properties: &[],
    }
}

fn validate_chart(c: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = c.ctx();
    let args = c.arguments();
    let names = items(ctx, args[0])?;
    let kind = ctx
        .registry()
        .function_descriptor(c.function())
        .map(|d| d.name.as_str());
    if names.is_empty()
        || kind == Some(POLAR) && names.len() != 2
        || matches!(kind, Some(CYLINDRICAL | SPHERICAL)) && names.len() != 3
    {
        return Err(invalid("coordinates", "give one name for each coordinate"));
    }
    for (i, &name) in names.iter().enumerate() {
        name_of(ctx, name)?;
        if names[..i].contains(&name) {
            return Err(invalid("coordinates", "give distinct coordinate names"));
        }
    }
    let world = ctx.registry().function("frame_world");
    let child = ctx.registry().function("frame_child");
    if !matches!(ctx.view(args[1])?, NodeView::Call { function, .. } if Some(function) == world || Some(function) == child)
    {
        return Err(invalid("frame", "give a Frame"));
    }
    if kind == Some(CARTESIAN)
        && names.len() != 3
        && !matches!(ctx.view(args[1])?, NodeView::Call { function, .. } if Some(function) == world)
    {
        return Err(invalid(
            "frame",
            "give three Cartesian axes on a child frame",
        ));
    }
    if kind == Some(POLAR)
        && !matches!(ctx.view(args[1])?, NodeView::Call { function, .. } if Some(function) == world)
    {
        return Err(invalid("frame", "use the world frame for a planar chart"));
    }
    Ok(RuleOutcome::Keep)
}

fn domain_metadata(_: &str) -> NotationMetadata {
    NotationMetadata {
        construct: None,
        facts: None,
        properties: &[(
            verin_sets::MEMBER_FACTS_FROM,
            PropertyValue::Formula(base_set),
        )],
    }
}
fn base_set(_: &Ctx<'_>, args: &[Expr]) -> Result<Expr, Error> {
    Ok(args[2])
}

fn constructor(ctx: &Ctx<'_>, args: &[Value], kind: &str) -> Result<Value, Error> {
    let count = if kind == SPHERICAL { 3 } else { 2 };
    let (names, frame) = if kind == CARTESIAN {
        let Some(Value::List(names)) = args.first() else {
            return Err(invalid("names", "give the axes' names"));
        };
        (names.as_slice(), args.get(1))
    } else {
        (
            args.get(..count)
                .ok_or_else(|| invalid("coordinates", "give names for the chart axes"))?,
            args.get(count),
        )
    };
    let frame = match frame {
        Some(Value::Expr(frame)) => *frame,
        _ => head(ctx, "frame_world", &[])?,
    };
    let mut names = names
        .iter()
        .map(|name| match name {
            Value::Text(name) => name_node(ctx, name),
            _ => Err(invalid("coordinates", "give coordinate names as text")),
        })
        .collect::<Result<Vec<_>, _>>()?;
    if kind == CYLINDRICAL {
        names.push(name_node(ctx, "z")?);
    }
    Ok(Value::Expr(head(ctx, kind, &[tuple(ctx, &names)?, frame])?))
}

pub(crate) struct Chart<'w> {
    pub(crate) expression: Expr,
    pub(crate) kind: Kind,
    pub(crate) axes: Vec<Expr>,
    pub(crate) guards: &'w [Expr],
    pub(crate) frame: Expr,
}

pub(crate) fn read<'w>(ctx: &Ctx<'w>, value: Expr) -> Result<Option<Chart<'w>>, Error> {
    let (chart, guards) = plain(ctx, value)?;
    let Some((kind, names, frame)) = spec(ctx, chart)? else {
        return Ok(None);
    };
    let mut axes = Vec::new();
    let marker = format!("chart{:032x}", ctx.content_digest(chart)?);
    for (i, &name) in items(ctx, names)?.iter().enumerate() {
        let domain = head(
            ctx,
            DOMAIN,
            &[
                chart,
                ctx.integer(Integer::from_u64(i as u64))?,
                axis_set(ctx, kind, i)?,
            ],
        )?;
        let options = SymbolOptions {
            decorations: Decorations {
                left_subscript: Some(marker.clone()),
                ..Default::default()
            },
            domain: Some(domain),
        };
        axes.push(ctx.symbol(&name_of(ctx, name)?, options)?);
    }
    Ok(Some(Chart {
        expression: chart,
        kind,
        axes,
        guards,
        frame,
    }))
}

fn axis_set(ctx: &Ctx<'_>, kind: Kind, i: usize) -> Result<Expr, Error> {
    if kind == Kind::Cartesian || kind == Kind::Cylindrical && i == 2 {
        return head(ctx, "Reals", &[]);
    }
    if i == 0 {
        return head(ctx, "NonnegativeReals", &[]);
    }
    let polar = kind == Kind::Spherical && i == 1;
    let zero = ctx.integer(Integer::ZERO)?;
    let pi = head(ctx, "pi", &[])?;
    let lower = if polar {
        zero
    } else {
        ctx.multiply(ctx.integer(Integer::from_i64(-1))?, pi)?
    };
    let left_open = ctx.construct_builtin(if polar { F::False } else { F::True }, &[])?;
    let right_open = ctx.construct_builtin(F::False, &[])?;
    head(ctx, "Interval", &[lower, pi, left_open, right_open])
}

fn unpack(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let ch = require(ctx, expression(args, 0)?)?;
    Ok(Value::List(
        ch.axes
            .into_iter()
            .map(|a| ctx.guarded(a, ch.guards).map(Value::Expr))
            .collect::<Result<_, _>>()?,
    ))
}

pub(crate) fn require<'w>(ctx: &Ctx<'w>, value: Expr) -> Result<Chart<'w>, Error> {
    read(ctx, value)?.ok_or_else(|| invalid("coordinates", "give a Coordinates system"))
}

fn owners(ctx: &Ctx<'_>, field: Expr) -> Result<Vec<Expr>, Error> {
    let mut pending = vec![field];
    let mut seen = IdMap::default();
    let mut charts = Vec::new();
    while let Some(value) = pending.pop() {
        ctx.check()?;
        if seen.insert(value, ()).is_some() {
            continue;
        }
        let mut found = None;
        match ctx.view(value)? {
            NodeView::Symbol(id) => {
                if let Some(domain) = ctx.symbol_definition(id)?.domain
                    && let NodeView::Call {
                        function,
                        arguments,
                    } = ctx.view(domain)?
                    && Some(function) == ctx.registry().function(DOMAIN)
                {
                    found = Some(arguments[0]);
                }
            }
            NodeView::Guarded { value, conditions } => {
                pending.push(value);
                pending.extend(conditions);
            }
            NodeView::Call {
                function,
                arguments,
            } => {
                if [VECTOR, COVECTOR]
                    .into_iter()
                    .any(|h| Some(function) == ctx.registry().function(h))
                {
                    found = Some(arguments[0]);
                    pending.push(arguments[1]);
                } else {
                    pending.extend(arguments);
                }
            }
            NodeView::Apply { head, arguments } => {
                pending.push(head);
                pending.extend(arguments);
            }
            _ => (),
        }
        if let Some(found) = found
            && !charts.contains(&found)
        {
            charts.push(found);
        }
    }
    Ok(charts)
}

pub(crate) fn infer(ctx: &Ctx<'_>, field: Expr) -> Result<Option<Expr>, Error> {
    match owners(ctx, field)?.as_slice() {
        [] => Ok(None),
        [chart] => Ok(Some(*chart)),
        _ => Err(invalid(
            "variables",
            "the field uses more than one coordinate system; give a system explicitly",
        )),
    }
}

fn field_metadata(_: &str) -> NotationMetadata {
    NotationMetadata {
        construct: Some(validate_field),
        facts: Some(field_facts),
        properties: &[],
    }
}
fn validate_field(c: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = c.ctx();
    let args = c.arguments();
    let Some((_, names, _)) = spec(ctx, args[0])? else {
        return Err(invalid("coordinates", "give a Coordinates system"));
    };
    let values = items(ctx, args[1])?;
    if values.len() != items(ctx, names)?.len() {
        return Err(invalid("components", "give one component per coordinate"));
    }
    for &x in values {
        if !ctx.facts(x)?.is_finite_scalar() {
            return Err(invalid("components", "give finite scalar components"));
        }
    }
    Ok(RuleOutcome::Keep)
}
fn field_facts(ctx: &Ctx<'_>, _: FunctionId, args: &[Expr]) -> Facts {
    let mut facts = Facts::default();
    if let Ok(values) = items(ctx, args[1])
        && let Ok(n) = ctx.integer(Integer::from_u64(values.len() as u64))
    {
        facts.domain.shape = Some(Shape(vec![n]));
    }
    facts
}
pub(crate) fn field(
    ctx: &Ctx<'_>,
    chart: Expr,
    values: &[Expr],
    covector: bool,
) -> Result<Expr, Error> {
    head(
        ctx,
        if covector { COVECTOR } else { VECTOR },
        &[chart, tuple(ctx, values)?],
    )
}
type FieldParts<'w> = (Expr, &'w [Expr], bool);

pub(crate) fn field_parts<'w>(ctx: &Ctx<'w>, value: Expr) -> Result<Option<FieldParts<'w>>, Error> {
    let NodeView::Call {
        function,
        arguments: &[chart, values],
    } = ctx.view(value)?
    else {
        return Ok(None);
    };
    let covector = Some(function) == ctx.registry().function(COVECTOR);
    if !covector && Some(function) != ctx.registry().function(VECTOR) {
        return Ok(None);
    }
    Ok(Some((chart, items(ctx, values)?, covector)))
}
fn expression(args: &[Value], i: usize) -> Result<Expr, Error> {
    match args.get(i) {
        Some(Value::Expr(e)) => Ok(*e),
        _ => Err(invalid("coordinates", "give an expression")),
    }
}
fn vector(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let chart = require(ctx, expression(args, 0)?)?;
    let Some(Value::List(values)) = args.get(1) else {
        return Err(invalid("components", "give the components as a tuple"));
    };
    let values = (0..values.len())
        .map(|i| expression(values, i))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(Value::Expr(ctx.guarded(
        field(ctx, chart.expression, &values, false)?,
        &chart.regularity(ctx)?,
    )?))
}

impl Chart<'_> {
    pub(crate) fn factors(&self, ctx: &Ctx<'_>) -> Result<Vec<Expr>, Error> {
        let one = ctx.integer(Integer::ONE)?;
        Ok(match self.kind {
            Kind::Cartesian => vec![one; self.axes.len()],
            Kind::Polar => vec![one, self.axes[0]],
            Kind::Cylindrical => vec![one, self.axes[0], one],
            Kind::Spherical => vec![
                one,
                self.axes[0],
                ctx.multiply(self.axes[0], head(ctx, "sin", &[self.axes[1]])?)?,
            ],
        })
    }
    pub(crate) fn regularity(&self, ctx: &Ctx<'_>) -> Result<Vec<Expr>, Error> {
        let mut conditions = self.guards.to_vec();
        if self.kind != Kind::Cartesian {
            let zero = ctx.integer(Integer::ZERO)?;
            conditions.push(ctx.construct_builtin(F::Greater, &[self.axes[0], zero])?);
            let azimuth = self.axes[if self.kind == Kind::Spherical { 2 } else { 1 }];
            let pi = head(ctx, "pi", &[])?;
            let minus_pi = ctx.multiply(ctx.integer(Integer::from_i64(-1))?, pi)?;
            conditions.push(ctx.construct_builtin(F::Less, &[azimuth, pi])?);
            conditions.push(ctx.construct_builtin(F::Greater, &[azimuth, minus_pi])?);
            if self.kind == Kind::Spherical {
                conditions.push(ctx.construct_builtin(F::Greater, &[self.axes[1], zero])?);
                conditions.push(ctx.construct_builtin(F::Less, &[self.axes[1], pi])?);
            }
        }
        Ok(conditions)
    }
}

fn in_coordinates(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    Ok(Value::Expr(convert_field(
        ctx,
        expression(args, 0)?,
        expression(args, 1)?,
    )?))
}

pub(crate) fn convert_field(ctx: &Ctx<'_>, value: Expr, target: Expr) -> Result<Expr, Error> {
    let (plain_value, guards) = plain(ctx, ctx.force(value)?)?;
    let target = require(ctx, target)?;
    let Some((source, values, covector)) = field_parts(ctx, plain_value)? else {
        return Err(invalid(
            "vector",
            "give a coordinate field such as Vector(X, components)",
        ));
    };
    let source = require(ctx, source)?;
    if source.axes.len() != target.axes.len() {
        return Err(invalid("coordinates", "give charts of the same dimension"));
    }
    let substitute = |e, pairs: &[_]| verin_rewriting::substitute(ctx, e, pairs);
    let mut conditions = target.regularity(ctx)?;
    let values = if source.kind == target.kind && source.frame == target.frame {
        let pairs = source
            .axes
            .iter()
            .copied()
            .zip(target.axes.iter().copied())
            .collect::<Vec<_>>();
        for &condition in guards {
            conditions.push(substitute(condition, &pairs)?);
        }
        values
            .iter()
            .map(|&e| substitute(e, &pairs))
            .collect::<Result<Vec<_>, _>>()?
    } else {
        let source_coords = source.coordinates_from(ctx, &target)?;
        let source_basis = source.basis(ctx, &source_coords)?;
        let target_basis = target.basis(ctx, &target.axes)?;
        let pairs = source
            .axes
            .iter()
            .copied()
            .zip(source_coords)
            .collect::<Vec<_>>();
        for condition in guards.iter().copied().chain(source.regularity(ctx)?) {
            conditions.push(substitute(condition, &pairs)?);
        }
        let values = values
            .iter()
            .map(|&e| substitute(e, &pairs))
            .collect::<Result<Vec<_>, _>>()?;
        let mut ambient = (0..values.len())
            .map(|i| {
                products(
                    ctx,
                    source_basis.iter().map(|axis| axis[i]),
                    values.iter().copied(),
                )
            })
            .collect::<Result<Vec<_>, _>>()?;
        if source.frame != target.frame {
            ambient = change_frame(ctx, &ambient, source.frame, target.frame, false)?;
        }
        target_basis
            .iter()
            .map(|axis| products(ctx, axis.iter().copied(), ambient.iter().copied()))
            .collect::<Result<Vec<_>, _>>()?
    };
    let out = field(ctx, target.expression, &values, covector)?;
    ctx.guarded(out, &conditions)
}

pub(crate) fn scalar_in(ctx: &Ctx<'_>, value: Expr, target: &Chart<'_>) -> Result<Expr, Error> {
    let mut pairs = Vec::new();
    let mut conditions = Vec::new();
    for source in owners(ctx, value)? {
        if source == target.expression {
            continue;
        }
        let source = require(ctx, source)?;
        if source.axes.len() != target.axes.len() {
            return Err(invalid(
                "coordinates",
                "give charts of the same dimension, or explicitly give the independent variables",
            ));
        }
        let source_coordinates = source.coordinates_from(ctx, target)?;
        pairs.extend(source.axes.iter().copied().zip(source_coordinates));
        conditions.extend(source.regularity(ctx)?);
    }
    if pairs.is_empty() {
        return Ok(value);
    }
    verin_rewriting::substitute(ctx, ctx.guarded(value, &conditions)?, &pairs)
}

pub(crate) fn change_frame(
    ctx: &Ctx<'_>,
    values: &[Expr],
    source: Expr,
    target: Expr,
    point: bool,
) -> Result<Vec<Expr>, Error> {
    let invoke = |name, args: &[_]| {
        let operation = ctx
            .operation(name)
            .ok_or_else(|| invalid("frame", "frame operations are not registered"))?;
        ctx.call(operation, args)
    };
    let Value::Expr(pose) = invoke("frame.pose_in", &[Value::Expr(source), Value::Expr(target)])?
    else {
        return Err(invalid("frame", "expected a rigid pose"));
    };
    let value = head(ctx, if point { "Point" } else { "Vector" }, values)?;
    let Value::Expr(value) = invoke(
        "rigid_transform_apply",
        &[Value::Expr(pose), Value::Expr(value)],
    )?
    else {
        return Err(invalid("frame", "expected a transformed geometric value"));
    };
    let operation = if point {
        "point.coordinates"
    } else {
        "vector.components"
    };
    let Value::List(result) = invoke(operation, &[Value::Expr(value), Value::Nothing])? else {
        return Err(invalid("frame", "expected transformed components"));
    };
    (0..result.len()).map(|i| expression(&result, i)).collect()
}

fn products(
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

impl Chart<'_> {
    pub(crate) fn basis(&self, ctx: &Ctx<'_>, axes: &[Expr]) -> Result<Vec<Vec<Expr>>, Error> {
        let zero = ctx.integer(Integer::ZERO)?;
        let one = ctx.integer(Integer::ONE)?;
        if self.kind == Kind::Cartesian {
            return Ok((0..axes.len())
                .map(|i| {
                    let mut axis = vec![zero; axes.len()];
                    axis[i] = one;
                    axis
                })
                .collect());
        }
        let azimuth = axes[if self.kind == Kind::Spherical { 2 } else { 1 }];
        let s = head(ctx, "sin", &[azimuth])?;
        let c = head(ctx, "cos", &[azimuth])?;
        let neg = |e| ctx.multiply(ctx.integer(Integer::from_i64(-1))?, e);
        Ok(match self.kind {
            Kind::Cartesian => unreachable!(),
            Kind::Polar => vec![vec![c, s], vec![neg(s)?, c]],
            Kind::Cylindrical => vec![
                vec![c, s, zero],
                vec![neg(s)?, c, zero],
                vec![zero, zero, one],
            ],
            Kind::Spherical => {
                let st = head(ctx, "sin", &[axes[1]])?;
                let ct = head(ctx, "cos", &[axes[1]])?;
                vec![
                    vec![ctx.multiply(st, c)?, ctx.multiply(st, s)?, ct],
                    vec![ctx.multiply(ct, c)?, ctx.multiply(ct, s)?, neg(st)?],
                    vec![neg(s)?, c, zero],
                ]
            }
        })
    }

    fn position(&self, ctx: &Ctx<'_>) -> Result<Vec<Expr>, Error> {
        if self.kind == Kind::Cartesian {
            return Ok(self.axes.clone());
        }
        let basis = self.basis(ctx, &self.axes)?;
        let mut pos = basis[0]
            .iter()
            .map(|&a| ctx.multiply(self.axes[0], a))
            .collect::<Result<Vec<_>, _>>()?;
        if self.kind == Kind::Cylindrical {
            pos[2] = self.axes[2];
        }
        Ok(pos)
    }

    fn coordinates_from(&self, ctx: &Ctx<'_>, target: &Chart<'_>) -> Result<Vec<Expr>, Error> {
        if self.frame == target.frame && self.kind == target.kind {
            return Ok(target.axes.clone());
        }
        let mut position = target.position(ctx)?;
        if self.frame != target.frame {
            position = change_frame(ctx, &position, target.frame, self.frame, true)?;
        }
        self.coordinates_of(ctx, &position)
    }

    fn coordinates_of(&self, ctx: &Ctx<'_>, position: &[Expr]) -> Result<Vec<Expr>, Error> {
        if self.kind == Kind::Cartesian {
            return Ok(position.to_vec());
        }
        let [x, y, ..] = *position else {
            unreachable!()
        };
        let rho2 = ctx.add(ctx.multiply(x, x)?, ctx.multiply(y, y)?)?;
        let rho = ctx.construct_builtin(F::Sqrt, &[rho2])?;
        let operation = ctx.operation("arctan_xy").ok_or_else(|| {
            invalid(
                "coordinates",
                "the two-argument arctangent is not registered",
            )
        })?;
        let angle = |x, y| match ctx.call(operation, &[Value::Expr(x), Value::Expr(y)])? {
            Value::Expr(e) => Ok(e),
            _ => Err(invalid("coordinates", "could not determine the angle")),
        };
        let azimuth = angle(x, y)?;
        Ok(match self.kind {
            Kind::Cartesian => unreachable!(),
            Kind::Polar => vec![rho, azimuth],
            Kind::Cylindrical => vec![rho, azimuth, position[2]],
            Kind::Spherical => {
                let z = position[2];
                let r = ctx.construct_builtin(F::Sqrt, &[ctx.add(rho2, ctx.multiply(z, z)?)?])?;
                vec![r, angle(z, rho)?, azimuth]
            }
        })
    }
}
