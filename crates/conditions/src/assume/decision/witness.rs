//! Bounded, exact witnesses. These are *not* tests for an identity. Every
//! intermediate must be defined, every symbol must admit its assigned value,
//! and every retained guard must hold at the very same point.
use verin_core_functions::decide;
use verin_kernel::{
    BuiltinFunction as F, Ctx, Error, ErrorKind, Expr, IdMap, IdSet, Integer, NodeView, Rational,
    Truth,
};

pub(super) fn find(
    ctx: &Ctx<'_>,
    condition: Expr,
    guards: &[Expr],
    target: Option<Expr>,
    wanted: Truth,
) -> Result<bool, Error> {
    let mut pending = guards.to_vec();
    pending.extend(target);
    pending.push(condition);
    let mut seen = IdSet::default();
    let mut symbols = Vec::new();
    let mut points = Vec::new();
    while let Some(e) = pending.pop() {
        ctx.check()?;
        if !seen.insert(e) {
            continue;
        }
        if seen.len() > 128 {
            return Ok(false);
        }
        match ctx.view(e)? {
            NodeView::Symbol(id) => {
                if symbols.len() == 2 {
                    return Ok(false);
                }
                symbols.push((e, ctx.symbol_definition(id)?.domain));
            }
            NodeView::Integer(_) | NodeView::Rational(_) => {
                if points.len() < 4 {
                    points.push(e)
                }
            }
            NodeView::Call {
                function,
                arguments,
            } if function == F::Element.id() => pending.push(arguments[0]),
            NodeView::Call { arguments, .. } => pending.extend_from_slice(arguments),
            _ => return Ok(false),
        }
    }
    if !symbols.is_empty() {
        for n in [0, 1, -1, 2, -2] {
            let x = ctx.integer(Integer::from_i64(n))?;
            if !points.contains(&x) {
                points.push(x)
            }
        }
        points.push(ctx.rational(Rational::new(
            Integer::ONE,
            Integer::from_i64(2),
            ctx.run(),
        )?)?);
    }
    let mut choices = Vec::new();
    for &(s, domain) in &symbols {
        let mut allowed = Vec::new();
        for &p in &points {
            if let Some(set) = domain
                && !member(ctx, p, set)?
            {
                continue;
            }
            allowed.push((s, p));
        }
        if allowed.is_empty() {
            return Ok(false);
        }
        choices.push(allowed);
    }
    let count = choices.iter().map(Vec::len).product::<usize>();
    for mut index in 0..count {
        ctx.check()?;
        let mut values = IdMap::default();
        for candidates in &choices {
            let (s, p) = candidates[index % candidates.len()];
            values.insert(s, p);
            index /= candidates.len();
        }
        let mut eval = |e| evaluate(ctx, e, &mut values);
        let mut check = || -> Result<bool, Error> {
            for &g in guards {
                let Some(g) = eval(g)? else { return Ok(false) };
                if decide(ctx, g)? != Truth::True {
                    return Ok(false);
                }
            }
            if let Some(t) = target
                && eval(t)?.is_none()
            {
                return Ok(false);
            }
            let Some(test) = eval(condition)? else {
                return Ok(false);
            };
            Ok(decide(ctx, test)? == wanted)
        };
        match check() {
            Ok(true) => return Ok(true),
            Ok(false)
            | Err(Error {
                kind: ErrorKind::Undefined { .. },
                ..
            }) => {}
            Err(e) => return Err(e),
        }
    }
    Ok(false)
}

fn member(ctx: &Ctx<'_>, p: Expr, set: Expr) -> Result<bool, Error> {
    if let NodeView::Call {
        function,
        arguments: [lo, hi, left, right],
    } = ctx.view(set)?
        && Some(function) == ctx.registry().function("Interval")
    {
        for (a, b, open) in [(*lo, p, *left), (p, *hi, *right)] {
            if !number(ctx, a)? || !number(ctx, b)? {
                return Ok(false);
            }
            let op = if decide(ctx, open)? == Truth::True {
                F::Less
            } else {
                F::LessOrEqual
            };
            if decide(ctx, ctx.construct_builtin(op, &[a, b])?)? != Truth::True {
                return Ok(false);
            }
        }
        return Ok(true);
    }
    Ok(decide(ctx, ctx.construct_builtin(F::Element, &[p, set])?)? == Truth::True)
}

fn number(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(matches!(
        ctx.view(e)?,
        NodeView::Integer(_) | NodeView::Rational(_)
    ))
}

/// No opaque calls: even a known sign does not imply definedness. Only
/// strict exact scalar arithmetic and total logical operations on it.
fn evaluate(ctx: &Ctx<'_>, e: Expr, memo: &mut IdMap<Expr, Expr>) -> Result<Option<Expr>, Error> {
    if let Some(&v) = memo.get(&e) {
        return Ok(Some(v));
    }
    if number(ctx, e)? {
        return Ok(Some(e));
    }
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(e)?
    else {
        return Ok(None);
    };
    let is = |f: F| f.id() == function;
    let arithmetic = is(F::Add) || is(F::Multiply) || is(F::Power);
    if !arithmetic
        && ![
            F::Equal,
            F::NotEqual,
            F::Greater,
            F::GreaterOrEqual,
            F::Less,
            F::LessOrEqual,
            F::Element,
            F::And,
            F::Or,
            F::Not,
            F::Implies,
            F::True,
            F::False,
        ]
        .into_iter()
        .any(is)
    {
        return Ok(None);
    }
    let mut args = Vec::new();
    for (i, &arg) in arguments.iter().enumerate() {
        if is(F::Element) && i == 1 {
            args.push(arg);
            continue;
        }
        let Some(v) = evaluate(ctx, arg, memo)? else {
            return Ok(None);
        };
        args.push(v);
    }
    if is(F::Power)
        && !matches!(ctx.view(args[1])?,NodeView::Integer(n) if n.to_i128().is_some_and(|k|(-16..=16).contains(&k)))
    {
        return Ok(None);
    }
    let v = ctx.construct(function, &args)?;
    if arithmetic && !number(ctx, v)? {
        return Ok(None);
    }
    memo.insert(e, v);
    Ok(Some(v))
}
