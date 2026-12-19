//! Necessary one-dimensional bounds. A gap proves emptiness; overlapping
//! bounds never prove existence (there may be other constraints).
use verin_kernel::{BuiltinFunction as F, Ctx, Error, Expr, IdMap, NodeView, Rational};

#[derive(Default)]
pub(super) struct Bounds {
    pub(super) lower: Option<(Rational, bool)>,
    pub(super) upper: Option<(Rational, bool)>,
    pub(super) excluded: Vec<Rational>,
}

impl Bounds {
    fn add(&mut self, relation: F, n: Rational) {
        if relation == F::NotEqual {
            self.excluded.push(n);
            return;
        }
        let strict = matches!(relation, F::Greater | F::Less);
        if matches!(relation, F::Greater | F::GreaterOrEqual | F::Equal)
            && self
                .lower
                .as_ref()
                .is_none_or(|(v, _)| n > *v || (n == *v && strict))
        {
            self.lower = Some((n.clone(), strict));
        }
        if matches!(relation, F::Less | F::LessOrEqual | F::Equal)
            && self
                .upper
                .as_ref()
                .is_none_or(|(v, _)| n < *v || (n == *v && strict))
        {
            self.upper = Some((n, strict));
        }
    }
    fn empty(&self) -> bool {
        match (&self.lower, &self.upper) {
            (Some((lo, l)), Some((hi, h))) => {
                lo > hi || (lo == hi && (*l || *h || self.excluded.contains(lo)))
            }
            _ => false,
        }
    }
}

pub(super) fn literal(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Rational>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Integer(n) => Some(Rational::from_integer(n.clone())),
        NodeView::Rational(q) => Some(q.clone()),
        _ => None,
    })
}

// `None` means the conjuncts themselves give an explicit contradiction.
pub(super) fn collect(ctx: &Ctx<'_>, parts: &[Expr]) -> Result<Option<IdMap<Expr, Bounds>>, Error> {
    let mut bounds: IdMap<Expr, Bounds> = IdMap::default();
    for &part in parts {
        ctx.check()?;
        let NodeView::Call {
            function,
            arguments,
        } = ctx.view(part)?
        else {
            continue;
        };
        if function == F::Not.id() && parts.contains(&arguments[0]) {
            return Ok(None);
        }
        let &[x, y] = arguments else { continue };
        if function == F::Element.id()
            && let Some(f) = ctx.registry().function("Interval")
            && matches!(ctx.view(y)?, NodeView::Call { function, .. } if function == f)
        {
            interval(ctx, y, bounds.entry(x).or_default())?;
            continue;
        }
        let Some((direct, reverse)) = [
            (F::Less, F::Greater),
            (F::Greater, F::Less),
            (F::LessOrEqual, F::GreaterOrEqual),
            (F::GreaterOrEqual, F::LessOrEqual),
            (F::Equal, F::Equal),
            (F::NotEqual, F::NotEqual),
        ]
        .into_iter()
        .find(|(f, _)| function == f.id()) else {
            continue;
        };
        if let Some((key, op, cut)) = super::affine::relation(ctx, part)? {
            add_bound(ctx, &mut bounds, key, op, cut)?;
        }
        for (key, op, value) in [(x, direct, y), (y, reverse, x)] {
            if let Some(n) = literal(ctx, value)? {
                add_bound(ctx, &mut bounds, key, op, n)?;
            }
        }
    }
    Ok((!bounds.values().any(Bounds::empty)).then_some(bounds))
}

fn add_bound(
    ctx: &Ctx<'_>,
    bounds: &mut IdMap<Expr, Bounds>,
    key: Expr,
    op: F,
    cut: Rational,
) -> Result<(), Error> {
    let entry = bounds.entry(key).or_default();
    entry.add(op, cut);
    if let NodeView::Symbol(id) = ctx.view(key)?
        && let Some(set) = ctx.symbol_definition(id)?.domain
    {
        interval(ctx, set, entry)?;
    }
    Ok(())
}

pub(super) fn interval(ctx: &Ctx<'_>, set: Expr, entry: &mut Bounds) -> Result<(), Error> {
    if let NodeView::Call {
        function,
        arguments: [lo, hi, l, r],
    } = ctx.view(set)?
        && Some(function) == ctx.registry().function("Interval")
    {
        let open = |flag| -> Result<bool, Error> {
            Ok(
                matches!(ctx.view(flag)?, NodeView::Call { function, .. } if function == F::True.id()),
            )
        };
        if let Some(a) = literal(ctx, *lo)? {
            entry.add(
                if open(*l)? {
                    F::Greater
                } else {
                    F::GreaterOrEqual
                },
                a,
            );
        }
        if let Some(b) = literal(ctx, *hi)? {
            entry.add(if open(*r)? { F::Less } else { F::LessOrEqual }, b);
        }
    }
    Ok(())
}
