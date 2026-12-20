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
    let mut affine_cuts = Vec::new();
    while let Some(e) = pending.pop() {
        ctx.check()?;
        if !seen.insert(e) {
            continue;
        }
        if seen.len() > 128 {
            return Ok(false);
        }
        if affine_cuts.len() < 4
            && let Some((_, _, cut)) = super::affine::relation(ctx, e)?
        {
            let cut = ctx.rational(cut)?;
            if !affine_cuts.contains(&cut) {
                affine_cuts.push(cut);
            }
        }
        match ctx.view(e)? {
            NodeView::Symbol(id) => {
                if symbols.len() == 4 {
                    return Ok(false);
                }
                let domain = ctx.symbol_definition(id)?.domain;
                if let Some(set) = domain {
                    interval_points(ctx, set, &mut points)?;
                }
                symbols.push((e, domain));
            }
            NodeView::Integer(_) | NodeView::Rational(_) => {
                if !number(ctx, e)? {
                    return Ok(false);
                }
                if points.len() < 4 {
                    points.push(e)
                }
            }
            NodeView::Call {
                function,
                arguments,
            } if function == F::Element.id() => {
                interval_points(ctx, arguments[1], &mut points)?;
                pending.push(arguments[0]);
            }
            NodeView::Call { arguments, .. } if arguments.len() <= 128 => {
                pending.extend_from_slice(arguments)
            }
            _ => return Ok(false),
        }
    }
    if !symbols.is_empty() {
        // Try both sides of a boundary and interiors of narrow ranges.
        points.splice(0..0, affine_cuts);
        let mut boundaries = Vec::new();
        for &p in &points {
            if let Some(value) = super::bounds::literal(ctx, p)? {
                boundaries.push((value, p));
            }
        }
        boundaries.sort_by(|(a, _), (b, _)| a.cmp(b));
        boundaries.dedup_by(|(a, _), (b, _)| a == b);
        let half = ctx.rational(Rational::new(
            Integer::ONE,
            Integer::from_i64(2),
            ctx.run(),
        )?)?;
        for n in [0, 1, -1, 2, -2] {
            let x = ctx.integer(Integer::from_i64(n))?;
            if !points.contains(&x) {
                points.push(x)
            }
        }
        points.push(half);
        for &(_, b) in &boundaries {
            for n in [-1, 1] {
                let p = ctx.add(b, ctx.integer(Integer::from_i64(n))?)?;
                if !points.contains(&p) {
                    points.push(p)
                }
            }
        }
        for pair in boundaries.windows(2) {
            let p = ctx.multiply(ctx.add(pair[0].1, pair[1].1)?, half)?;
            if !points.contains(&p) {
                points.push(p)
            }
        }
    }
    let test = PointTest {
        ctx,
        guards,
        target,
        condition,
        wanted,
    };
    let mut values = IdMap::default();
    if let [(symbol, domain)] = symbols.as_slice() {
        // With one symbol the grid is just a list. Check domain membership
        // and try points in order, rather than filtering the entire list
        // before the first attempt. An early witness ends the search.
        let local = local_points(ctx, *domain)?;
        let mut seen = IdSet::default();
        let mut tried = 0;
        for &point in local.iter().chain(&points) {
            ctx.check()?;
            if !seen.insert(point) || !admits(ctx, *domain, point)? {
                continue;
            }
            values.clear();
            values.insert(*symbol, point);
            if test.check(&mut values)? {
                return Ok(true);
            }
            tried += 1;
            if tried == 128 {
                break;
            }
        }
        return Ok(false);
    }
    let mut choices = Vec::new();
    for &(s, domain) in &symbols {
        let local = local_points(ctx, domain)?;
        let mut allowed = Vec::new();
        for &p in local.iter().chain(&points) {
            if !admits(ctx, domain, p)? {
                continue;
            }
            if !allowed.contains(&(s, p)) {
                allowed.push((s, p));
            }
        }
        if allowed.is_empty() {
            return Ok(false);
        }
        choices.push(allowed);
    }
    let count = choices.iter().map(Vec::len).product::<usize>();
    // Also vary all coordinates near the start rather than starving the
    // last coordinates when the Cartesian grid exceeds the point budget.
    let diagonal = if count > 128 && choices.len() > 2 {
        8
    } else {
        0
    };
    for trial in 0..(count.min(128 - diagonal) + diagonal) {
        ctx.check()?;
        let mut index = trial.saturating_sub(diagonal);
        values.clear();
        for candidates in &choices {
            let rank = if trial < diagonal { trial } else { index };
            let (s, p) = candidates[rank % candidates.len()];
            values.insert(s, p);
            index /= candidates.len();
        }
        if test.check(&mut values)? {
            return Ok(true);
        }
    }
    Ok(false)
}

fn local_points(ctx: &Ctx<'_>, domain: Option<Expr>) -> Result<Vec<Expr>, Error> {
    let mut local = Vec::new();
    if let Some(set) = domain {
        interval_points(ctx, set, &mut local)?;
        if let [lo, hi] = local.as_slice() {
            let half = ctx.rational(Rational::new(
                Integer::ONE,
                Integer::from_i64(2),
                ctx.run(),
            )?)?;
            let midpoint = ctx.multiply(ctx.add(*lo, *hi)?, half)?;
            local.insert(0, midpoint);
        }
    }
    Ok(local)
}

fn admits(ctx: &Ctx<'_>, domain: Option<Expr>, point: Expr) -> Result<bool, Error> {
    match domain {
        Some(set) => member(ctx, point, set),
        None => Ok(true),
    }
}

struct PointTest<'c, 'w> {
    ctx: &'c Ctx<'w>,
    guards: &'c [Expr],
    target: Option<Expr>,
    condition: Expr,
    wanted: Truth,
}

impl PointTest<'_, '_> {
    fn check(&self, values: &mut IdMap<Expr, Expr>) -> Result<bool, Error> {
        let mut eval = |e| evaluate(self.ctx, e, values);
        let mut check = || -> Result<bool, Error> {
            for &g in self.guards {
                let Some(g) = eval(g)? else { return Ok(false) };
                if decide(self.ctx, g)? != Truth::True {
                    return Ok(false);
                }
            }
            if let Some(t) = self.target
                && eval(t)?.is_none()
            {
                return Ok(false);
            }
            let Some(test) = eval(self.condition)? else {
                return Ok(false);
            };
            Ok(decide(self.ctx, test)? == self.wanted)
        };
        match check() {
            Err(Error {
                kind: ErrorKind::Undefined { .. },
                ..
            }) => Ok(false),
            result => result,
        }
    }
}

fn interval_points(ctx: &Ctx<'_>, set: Expr, points: &mut Vec<Expr>) -> Result<(), Error> {
    if let NodeView::Call {
        function,
        arguments: [lo, hi, _, _],
    } = ctx.view(set)?
        && Some(function) == ctx.registry().function("Interval")
        && number(ctx, *lo)?
        && number(ctx, *hi)?
        && points.len() < 4
    {
        points.extend([*lo, *hi]);
    }
    Ok(())
}

fn member(ctx: &Ctx<'_>, p: Expr, set: Expr) -> Result<bool, Error> {
    Ok(decide(ctx, ctx.construct_builtin(F::Element, &[p, set])?)? == Truth::True)
}

fn number(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    // Bound intermediate growth too: a small DAG can repeat squaring.
    const BITS: u64 = 4096;
    Ok(match ctx.view(e)? {
        NodeView::Integer(n) => n.bit_length() <= BITS,
        NodeView::Rational(q) => {
            q.numerator().bit_length() <= BITS && q.denominator().bit_length() <= BITS
        }
        _ => false,
    })
}

/// Sets supported by the exact witness path. The set and all its operands
/// must be closed and defined at the candidate point.
fn closed_set(ctx: &Ctx<'_>, set: Expr, remaining: u8) -> Result<bool, Error> {
    if remaining == 0 {
        return Ok(false);
    }
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(set)?
    else {
        return Ok(false);
    };
    if arguments.is_empty() {
        return Ok(true);
    }
    let Some(descriptor) = ctx.registry().function_descriptor(function) else {
        return Ok(false);
    };
    if !descriptor.decorations.is_empty() {
        return Ok(false);
    }
    match (descriptor.name.as_str(), arguments) {
        ("Interval", &[lo, hi, _, _]) => Ok(number(ctx, lo)? && number(ctx, hi)?),
        ("FiniteSet", members) => {
            for &member in members {
                ctx.check()?;
                if !number(ctx, member)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        ("union" | "intersection" | "difference", parts) => {
            for &part in parts {
                ctx.check()?;
                if !closed_set(ctx, part, remaining - 1)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        _ => Ok(false),
    }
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
    // A membership witness must also account for every free symbol in
    // the set. Only the supported closed numeric and nullary sets qualify.
    if is(F::Element) {
        let Some(p) = evaluate(ctx, arguments[0], memo)? else {
            return Ok(None);
        };
        if !number(ctx, p)? {
            return Ok(None);
        }
        let set = arguments[1];
        if !closed_set(ctx, set, 64)? {
            return Ok(None);
        }
        return ctx.construct_builtin(F::Element, &[p, set]).map(Some);
    }
    let mut args = Vec::new();
    for &arg in arguments {
        let Some(v) = evaluate(ctx, arg, memo)? else {
            return Ok(None);
        };
        if is(F::And) || is(F::Or) || is(F::Implies) {
            let truth = decide(ctx, v)?;
            if (is(F::And) && truth == Truth::False)
                || (is(F::Or) && truth == Truth::True)
                || (is(F::Implies) && args.is_empty() && truth == Truth::False)
            {
                return ctx
                    .construct_builtin(if is(F::And) { F::False } else { F::True }, &[])
                    .map(Some);
            }
        }
        args.push(v);
    }
    if is(F::Power)
        && !matches!(ctx.view(args[1])?,NodeView::Integer(n) if n.to_i128().is_some_and(|k|(-16..=16).contains(&k)))
    {
        // Large nonnegative powers of 0 and ±1 have bounded exact values.
        if let (NodeView::Integer(x), NodeView::Integer(n)) =
            (ctx.view(args[0])?, ctx.view(args[1])?)
            && let Some(n) = n.to_i64().filter(|n| *n > 0)
            && let Some(x) = x.to_i64().filter(|v| (-1..=1).contains(v))
        {
            return ctx
                .integer(Integer::from_i64(if x == -1 && n % 2 == 0 { 1 } else { x }))
                .map(Some);
        }
        return Ok(None);
    }
    let v = ctx.construct(function, &args)?;
    if arithmetic && !number(ctx, v)? {
        return Ok(None);
    }
    memo.insert(e, v);
    Ok(Some(v))
}
