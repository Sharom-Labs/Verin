//! Immutable child-to-parent placements. Geometry is stored in world
//! coordinates; conversion through a frame applies its rigid pose.

use super::*;

const FRAME: &str = "frame_child";
pub(super) const RIGID: &str = "rigid_transform";

static ROWS: [N; 18] = [
    N::operation("frame", frame, 0),
    N::operation("frame.ancestors", ancestors, 0),
    N::operation("frame.axis", axis, 0),
    N::operation("frame.origin", origin, 0),
    N::operation("frame.parent", parent, 0),
    N::operation("frame.pose_in", pose_in, 0),
    N::operation("frame.tree", tree, 0),
    N::operation("frame.x_axis", |ctx, args| axis_at(ctx, args, 0), 0),
    N::operation("frame.y_axis", |ctx, args| axis_at(ctx, args, 1), 0),
    N::operation("frame.z_axis", |ctx, args| axis_at(ctx, args, 2), 0),
    N::head(FRAME, 3).with_metadata(frame_metadata),
    N::new(RIGID, 2, rigid, rigid_metadata),
    N::operation("rigid_transform.identity", identity_operation, 0),
    N::operation("rigid_transform.inverse", inverse_operation, 0),
    N::operation(
        "rigid_transform.rotation",
        |ctx, args| rigid_member(ctx, args, 0),
        0,
    ),
    N::operation(
        "rigid_transform.translation",
        |ctx, args| rigid_member(ctx, args, 1),
        0,
    ),
    N::operation("rigid_transform_apply", apply_operation, 0),
    N::operation("rigid_transform_translation_only", translation_only, 0),
];
pub(crate) const NOTATIONS: StaticNotations = StaticNotations::new(&ROWS);

fn frame_metadata(_: &str) -> NotationMetadata {
    NotationMetadata {
        construct: Some(validate_frame),
        facts: None,
        properties: &[],
    }
}

fn rigid_metadata(_: &str) -> NotationMetadata {
    NotationMetadata {
        construct: Some(validate_rigid),
        facts: Some(rigid_facts),
        properties: &[],
    }
}

pub(super) fn rigid_facts(ctx: &Ctx<'_>, _: FunctionId, args: &[Expr]) -> Facts {
    let mut facts = Facts::default();
    facts.domain.shape = args
        .first()
        .and_then(|&r| ctx.facts(r).ok())
        .and_then(|f| f.domain.shape.clone());
    facts
}

pub(super) fn node_args<'w>(
    ctx: &Ctx<'w>,
    value: Expr,
    name: &str,
) -> Result<Option<&'w [Expr]>, Error> {
    Ok(match ctx.view(value)? {
        NodeView::Call {
            function,
            arguments,
        } if Some(function) == ctx.registry().function(name) => Some(arguments),
        _ => None,
    })
}

pub(super) fn is_rigid(ctx: &Ctx<'_>, value: Expr) -> Result<bool, Error> {
    Ok(node_args(ctx, value, RIGID)?.is_some())
}

fn validate_rigid(c: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = c.ctx();
    let args = c.arguments();
    let n = rotations::dimension(ctx, args[0])?;
    let (translation, guards) = entries(ctx, args[1], VECTOR)?;
    if translation.len() != n {
        return Err(invalid(
            "translation",
            "give a translation of the rotation's dimension",
        ));
    }
    for guard in guards {
        c.require(guard);
    }
    for &x in translation.iter() {
        rotations::require_real(c, x)?;
    }
    Ok(RuleOutcome::Keep)
}

fn validate_frame(c: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let &[name, mut parent, pose] = c.arguments() else {
        unreachable!()
    };
    let ctx = c.ctx();
    if !matches!(ctx.view(name)?, NodeView::Symbol(_)) {
        return Err(invalid("name", "give a frame name"));
    }
    if pose_dimension(ctx, pose)? != 3 {
        return Err(invalid("pose", "give a three-dimensional pose"));
    }
    while !head(ctx, parent, WORLD)? {
        ctx.check()?;
        let Some(&[parent_name, next, _]) = node_args(ctx, parent, FRAME)? else {
            return Err(invalid("parent", "give a Frame as parent"));
        };
        if name == parent_name {
            return Err(invalid("name", "use distinct frame names along a path"));
        }
        parent = next;
    }
    Ok(RuleOutcome::Keep)
}

pub(super) fn argument(ctx: &Ctx<'_>, arg: Option<&Value>) -> Result<Expr, Error> {
    let value = match arg {
        None | Some(Value::Nothing) => return make(ctx, WORLD, &[]),
        Some(Value::Expr(e)) => ctx.force(*e)?,
        _ => return Err(invalid("frame", "give a Frame")),
    };
    let (plain, _) = split_guards(ctx, value)?;
    if head(ctx, plain, WORLD)? || head(ctx, plain, FRAME)? {
        Ok(value)
    } else {
        Err(invalid("frame", "give a Frame"))
    }
}

fn frame(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let Some(Value::Text(name)) = args.first() else {
        return Err(invalid("name", "give a frame name"));
    };
    let name = ctx.symbol(
        name,
        verin_kernel::SymbolOptions {
            decorations: verin_kernel::Decorations {
                left_subscript: Some("frame".into()),
                ..Default::default()
            },
            domain: None,
        },
    )?;
    let parent = argument(ctx, args.get(1))?;
    let pose = match args.get(2) {
        None | Some(Value::Nothing) => identity(ctx, Integer::from_i64(3))?,
        _ => expression("pose", args, 2)?,
    };
    Ok(Value::Expr(make(ctx, FRAME, &[name, parent, pose])?))
}

// Each pair is a child frame and its placement in its parent.
type FrameChain = Vec<(Expr, Expr)>;

fn world_chain(ctx: &Ctx<'_>, frame: Expr) -> Result<(FrameChain, Vec<Expr>), Error> {
    let (mut frame, guards) = split_guards(ctx, ctx.force(frame)?)?;
    let mut chain = Vec::new();
    while let Some(&[_, parent, pose]) = node_args(ctx, frame, FRAME)? {
        ctx.check()?;
        chain.push((frame, pose));
        frame = parent;
    }
    if !head(ctx, frame, WORLD)? {
        return Err(invalid("frame", "give a Frame"));
    }
    Ok((chain, guards))
}

pub(super) fn in_world(ctx: &Ctx<'_>, frame: Expr, mut value: Expr) -> Result<Expr, Error> {
    let (chain, guards) = world_chain(ctx, frame)?;
    for (_, pose) in chain {
        value = apply(ctx, pose, value)?;
    }
    ctx.guarded(value, &guards)
}

pub(super) fn from_world(ctx: &Ctx<'_>, frame: Expr, mut value: Expr) -> Result<Expr, Error> {
    let (chain, guards) = world_chain(ctx, frame)?;
    for (_, pose) in chain.into_iter().rev() {
        value = apply(ctx, inverse(ctx, pose)?, value)?;
    }
    ctx.guarded(value, &guards)
}

fn parent(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let (value, guards) = split_guards(ctx, argument(ctx, args.first())?)?;
    Ok(match node_args(ctx, value, FRAME)? {
        Some(items) => Value::Expr(ctx.guarded(items[1], &guards)?),
        None => Value::Nothing,
    })
}

fn ancestors(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let (chain, guards) = world_chain(ctx, argument(ctx, args.first())?)?;
    if chain.is_empty() {
        return Ok(Value::List(Vec::new()));
    }
    let mut ancestors = chain
        .iter()
        .skip(1)
        .map(|&(frame, _)| frame)
        .collect::<Vec<_>>();
    ancestors.push(make(ctx, WORLD, &[])?);
    Ok(Value::List(
        ancestors
            .into_iter()
            .map(|frame| ctx.guarded(frame, &guards).map(Value::Expr))
            .collect::<Result<_, _>>()?,
    ))
}

pub(super) fn pose_in(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let (mut source, mut guards) = world_chain(ctx, argument(ctx, args.first())?)?;
    let (mut target, extra) = world_chain(ctx, argument(ctx, args.get(1))?)?;
    guards.extend(extra);
    while source
        .last()
        .zip(target.last())
        .is_some_and(|(a, b)| a.0 == b.0)
    {
        source.pop();
        target.pop();
    }
    let mut result = identity(ctx, Integer::from_i64(3))?;
    for (_, pose) in source {
        result = compose(ctx, pose, result)?;
    }
    for (_, pose) in target.into_iter().rev() {
        result = compose(ctx, inverse(ctx, pose)?, result)?;
    }
    Ok(Value::Expr(ctx.guarded(result, &guards)?))
}

fn origin(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let zero = ctx.integer(Integer::ZERO)?;
    Ok(Value::Expr(in_world(
        ctx,
        argument(ctx, args.first())?,
        make(ctx, POINT, &[zero; 3])?,
    )?))
}

fn axis_at(ctx: &Ctx<'_>, args: &[Value], i: usize) -> Result<Value, Error> {
    let mut values = [ctx.integer(Integer::ZERO)?; 3];
    let Some(value) = values.get_mut(i) else {
        return Err(invalid("index", "give a zero-based axis index below three"));
    };
    *value = ctx.integer(Integer::ONE)?;
    Ok(Value::Expr(in_world(
        ctx,
        argument(ctx, args.first())?,
        make(ctx, VECTOR, &values)?,
    )?))
}

fn axis(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let Some(Value::Integer(i)) = args.get(1) else {
        return Err(invalid("index", "give an integer axis index"));
    };
    axis_at(
        ctx,
        args,
        i.to_i64()
            .and_then(|i| usize::try_from(i).ok())
            .unwrap_or(usize::MAX),
    )
}

fn rigid(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    Ok(Value::Expr(make(
        ctx,
        RIGID,
        &[
            expression("rotation", args, 0)?,
            expression("translation", args, 1)?,
        ],
    )?))
}

fn rigid_member(ctx: &Ctx<'_>, args: &[Value], index: usize) -> Result<Value, Error> {
    let (value, guards) = split_guards(ctx, expression("transform", args, 0)?)?;
    if index == 0 && rotations::parts(ctx, value)?.is_some() {
        return Ok(Value::Expr(ctx.guarded(value, &guards)?));
    }
    let values = node_args(ctx, value, RIGID)?
        .ok_or_else(|| invalid("transform", "give a RigidTransform"))?;
    Ok(Value::Expr(ctx.guarded(values[index], &guards)?))
}

fn identity(ctx: &Ctx<'_>, n: Integer) -> Result<Expr, Error> {
    let rotation = make(ctx, "rotation_identity", &[ctx.integer(n)?])?;
    let zero = ctx.integer(Integer::ZERO)?;
    let n = rotations::dimension(ctx, rotation)?;
    let mut zeros = Vec::new();
    for _ in 0..n {
        ctx.check()?;
        zeros.push(zero);
    }
    make(ctx, RIGID, &[rotation, make(ctx, VECTOR, &zeros)?])
}

fn identity_operation(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let Some(Value::Integer(n)) = args.first() else {
        return Err(invalid("dimension", "give an integer dimension"));
    };
    Ok(Value::Expr(identity(ctx, n.clone())?))
}

fn pose_dimension(ctx: &Ctx<'_>, pose: Expr) -> Result<usize, Error> {
    let (pose, _) = split_guards(ctx, pose)?;
    rotations::dimension(
        ctx,
        node_args(ctx, pose, RIGID)?.map_or(pose, |args| args[0]),
    )
}

pub(super) fn add_shift(
    ctx: &Ctx<'_>,
    value: Expr,
    translation: Expr,
    negative: bool,
) -> Result<Expr, Error> {
    let (plain, _) = split_guards(ctx, value)?;
    let Some(kind @ (VECTOR | POINT)) = geometry_kind(ctx, plain)? else {
        return Err(invalid("value", "give a point or vector"));
    };
    let (a, mut guards) = entries(ctx, value, kind)?;
    let (b, extra) = entries(ctx, translation, VECTOR)?;
    guards.extend(extra);
    matching(&a, &b)?;
    let values = a
        .iter()
        .zip(b.iter())
        .map(|(&a, &b)| {
            if negative {
                subtract(ctx, a, b)
            } else {
                ctx.add(a, b)
            }
        })
        .collect::<Result<Vec<_>, _>>()?;
    ctx.guarded(make(ctx, kind, &values)?, &guards)
}

pub(super) fn apply(ctx: &Ctx<'_>, pose: Expr, value: Expr) -> Result<Expr, Error> {
    let (pose, guards) = split_guards(ctx, pose)?;
    let Some(&[r, t]) = node_args(ctx, pose, RIGID)? else {
        return rotations::apply(ctx, ctx.guarded(pose, &guards)?, value);
    };
    let value = rotations::apply(ctx, r, value)?;
    let (plain, _) = split_guards(ctx, value)?;
    let value = if geometry_kind(ctx, plain)? == Some(POINT) {
        add_shift(ctx, value, t, false)?
    } else {
        value
    };
    ctx.guarded(value, &guards)
}

fn apply_operation(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    Ok(Value::Expr(apply(
        ctx,
        expression("transform", args, 0)?,
        expression("value", args, 1)?,
    )?))
}

fn inverse(ctx: &Ctx<'_>, pose: Expr) -> Result<Expr, Error> {
    let (pose, guards) = split_guards(ctx, pose)?;
    let value = if let Some(&[r, t]) = node_args(ctx, pose, RIGID)? {
        let r = make(ctx, "rotation_inverse", &[r])?;
        let t = rotations::apply(ctx, r, t)?;
        let (values, extra) = entries(ctx, t, VECTOR)?;
        let neg = values
            .iter()
            .map(|&value| negate(ctx, value))
            .collect::<Result<Vec<_>, _>>()?;
        make(
            ctx,
            RIGID,
            &[r, ctx.guarded(make(ctx, VECTOR, &neg)?, &extra)?],
        )?
    } else {
        make(ctx, "rotation_inverse", &[pose])?
    };
    ctx.guarded(value, &guards)
}

fn inverse_operation(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    Ok(Value::Expr(inverse(
        ctx,
        expression("transform", args, 0)?,
    )?))
}

fn translation_only(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let shift = expression("translation", args, 0)?;
    let (values, _) = entries(ctx, shift, VECTOR)?;
    let n = ctx.integer(Integer::from_u64(values.len() as u64))?;
    let rotation = make(ctx, "rotation_identity", &[n])?;
    Ok(Value::Expr(with_translation(ctx, rotation, shift)?))
}

fn with_translation(ctx: &Ctx<'_>, r: Expr, t: Expr) -> Result<Expr, Error> {
    let (values, guards) = entries(ctx, t, VECTOR)?;
    let zero = ctx.integer(Integer::ZERO)?;
    for &value in values.iter() {
        if verin_core_functions::decide(ctx, ctx.construct_builtin(F::Equal, &[value, zero])?)?
            != Truth::True
        {
            return make(ctx, RIGID, &[r, t]);
        }
    }
    ctx.guarded(r, &guards)
}

pub(super) fn compose(ctx: &Ctx<'_>, left: Expr, right: Expr) -> Result<Expr, Error> {
    let (a, mut guards) = split_guards(ctx, left)?;
    let (b, extra) = split_guards(ctx, right)?;
    guards.extend(extra);
    let a_parts = node_args(ctx, a, RIGID)?;
    let b_parts = node_args(ctx, b, RIGID)?;
    let r = rotations::compose(
        ctx,
        a_parts.map_or(a, |p| p[0]),
        b_parts.map_or(b, |p| p[0]),
    )?;
    let value = match (a_parts, b_parts) {
        (None, None) => r,
        (Some(a), None) => with_translation(ctx, r, a[1])?,
        (None, Some(b)) => with_translation(ctx, r, rotations::apply(ctx, a, b[1])?)?,
        (Some(a), Some(b)) => with_translation(
            ctx,
            r,
            add_shift(ctx, rotations::apply(ctx, a[0], b[1])?, a[1], false)?,
        )?,
    };
    ctx.guarded(value, &guards)
}

fn tree(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    use std::collections::{HashMap, HashSet};
    let Some(Value::List(things)) = args.first() else {
        return Err(invalid(
            "things",
            "give the frames or expressions to collect",
        ));
    };
    let mut pending = (0..things.len())
        .map(|i| expression("things", things, i))
        .collect::<Result<Vec<_>, _>>()?;
    let mut seen = HashSet::new();
    let mut by_name = HashMap::new();
    let mut children: HashMap<_, Vec<_>> = HashMap::new();
    while let Some(value) = pending.pop() {
        ctx.check()?;
        if !seen.insert(value) {
            continue;
        }
        if let Some(&[name, parent, pose]) = node_args(ctx, value, FRAME)? {
            if let Some(previous) = by_name.insert(name, value)
                && previous != value
            {
                return Err(invalid("things", "use only one frame per name in a tree"));
            }
            children.entry(parent).or_default().push(value);
            pending.extend([parent, pose]);
        } else {
            match ctx.view(value)? {
                NodeView::Call { arguments, .. } => pending.extend(arguments),
                NodeView::Apply { head, arguments } => {
                    pending.push(head);
                    pending.extend(arguments);
                }
                NodeView::Guarded { value, conditions } => {
                    pending.push(value);
                    pending.extend(conditions);
                }
                NodeView::Lambda { body, .. } => pending.push(body),
                NodeView::Operator { formula, .. } => pending.push(formula),
                NodeView::Symbol(id) => pending.extend(ctx.symbol_definition(id)?.domain),
                _ => (),
            }
        }
    }
    let world = make(ctx, WORLD, &[])?;
    // Build leaves first without recursing through an arbitrary-depth tree.
    let mut visit = vec![(world, false)];
    let mut finished = HashMap::new();
    while let Some((frame, leaving)) = visit.pop() {
        ctx.check()?;
        let descendants = children.get(&frame).map_or(&[][..], Vec::as_slice);
        if leaving {
            let subtrees = descendants
                .iter()
                .rev()
                .map(|child| finished.remove(child).expect("each child was visited"))
                .collect::<Vec<_>>();
            let subtrees = ctx.construct_builtin(F::Tuple, &subtrees)?;
            finished.insert(frame, ctx.construct_builtin(F::Tuple, &[frame, subtrees])?);
        } else {
            visit.push((frame, true));
            visit.extend(descendants.iter().map(|&child| (child, false)));
        }
    }
    Ok(Value::Expr(finished[&world]))
}
