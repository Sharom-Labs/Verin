//! Necessary order constraints on real expressions. A directed cycle
//! containing a strict edge cannot hold. A weak cycle by itself is allowed:
//! all its expressions may be equal. This is not a witness search.

use std::collections::BTreeMap;
use verin_kernel::{
    BuiltinFunction as F, Ctx, Error, Expr, IdMap, NodeView, Rational, StandardDomain,
};

#[derive(Default)]
struct Order {
    index: IdMap<Expr, usize>,
    out: Vec<Vec<(usize, bool)>>,
    incoming: Vec<Vec<usize>>,
}

impl Order {
    fn vertex(&mut self, value: Expr) -> usize {
        *self.index.entry(value).or_insert_with(|| {
            let i = self.out.len();
            self.out.push(Vec::new());
            self.incoming.push(Vec::new());
            i
        })
    }

    fn edge(&mut self, low: usize, high: usize, strict: bool) {
        self.out[low].push((high, strict));
        self.incoming[high].push(low);
    }

    /// Find strongly connected components (two iterative DFS passes).
    fn impossible(&self, ctx: &Ctx<'_>) -> Result<bool, Error> {
        if !self.out.iter().flatten().any(|&(_, strict)| strict) {
            return Ok(false);
        }
        let mut finish = Vec::new();
        let mut seen = vec![false; self.out.len()];
        for i in 0..self.out.len() {
            if seen[i] {
                continue;
            }
            seen[i] = true;
            let mut stack = vec![(i, self.out[i].iter())];
            while let Some((v, edges)) = stack.last_mut() {
                ctx.check()?;
                if let Some(&(next, _)) = edges.next() {
                    if !seen[next] {
                        seen[next] = true;
                        stack.push((next, self.out[next].iter()));
                    }
                } else {
                    finish.push(*v);
                    stack.pop();
                }
            }
        }
        let mut component = vec![None; self.out.len()];
        let mut stack = Vec::new();
        for root in finish.into_iter().rev() {
            if component[root].is_some() {
                continue;
            }
            component[root] = Some(root);
            stack.push(root);
            while let Some(v) = stack.pop() {
                ctx.check()?;
                for &next in &self.incoming[v] {
                    if component[next].is_none() {
                        component[next] = Some(root);
                        stack.push(next);
                    }
                }
            }
        }
        for (v, edges) in self.out.iter().enumerate() {
            ctx.check()?;
            if edges
                .iter()
                .any(|&(next, strict)| strict && component[v] == component[next])
            {
                return Ok(true);
            }
        }
        Ok(false)
    }
}

pub(super) fn incompatible(ctx: &Ctx<'_>, parts: &[Expr]) -> Result<bool, Error> {
    if parts.len() < 2 {
        return Ok(false);
    }
    let mut order = Order::default();
    let mut literals = BTreeMap::<Rational, usize>::new();
    for &part in parts {
        ctx.check()?;
        let NodeView::Call {
            function,
            arguments: &[left, right],
        } = ctx.view(part)?
        else {
            continue;
        };
        let (low, high, strict, equal) = match function {
            f if f == F::Less.id() => (left, right, true, false),
            f if f == F::Greater.id() => (right, left, true, false),
            f if f == F::LessOrEqual.id() => (left, right, false, false),
            f if f == F::GreaterOrEqual.id() => (right, left, false, false),
            f if f == F::Equal.id() => (left, right, false, true),
            _ => continue,
        };
        if !ctx
            .facts(low)?
            .domain
            .standard
            .contains(StandardDomain::REALS)
            || !ctx
                .facts(high)?
                .domain
                .standard
                .contains(StandardDomain::REALS)
        {
            continue;
        }
        let mut endpoint = |e| -> Result<usize, Error> {
            let i = order.vertex(e);
            if let Some(n) = super::bounds::literal(ctx, e)?
                && let Some(previous) = literals.insert(n, i)
                && previous != i
            {
                order.edge(previous, i, false);
                order.edge(i, previous, false);
            }
            Ok(i)
        };
        let a = endpoint(low)?;
        let b = endpoint(high)?;
        order.edge(a, b, strict);
        if equal {
            order.edge(b, a, false);
        }
    }
    let mut chain = literals.into_values();
    if let Some(mut previous) = chain.next() {
        for next in chain {
            order.edge(previous, next, true);
            previous = next;
        }
    }
    order.impossible(ctx)
}
