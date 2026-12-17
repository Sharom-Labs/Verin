//! Which nodes become definitions, in what order, and the rebuilt result.

use cedar_kernel::{Ctx, Error, Expr, SymbolOptions};

use super::LiftedExpression;
use super::graph::{Graph, Shape};

/// The nodes reachable from `root` in post order (children first, in
/// argument order), and how many edges reach each one; `None` if
/// regrouping made a cycle (a bug the caller recovers from).
pub(super) fn walk(graph: &Graph, root: u32) -> Option<(Vec<u32>, Vec<u32>)> {
    const NEW: u8 = 0;
    const OPEN: u8 = 1;
    const DONE: u8 = 2;
    let count = graph.nodes.len();
    let mut state = vec![NEW; count];
    let mut uses = vec![0u32; count];
    let mut order = Vec::with_capacity(count);
    let mut stack: Vec<(u32, usize)> = vec![(root, 0)];
    uses[root as usize] = 1;
    state[root as usize] = OPEN;
    while let Some(frame) = stack.last_mut() {
        let (id, next) = *frame;
        let children = &graph.nodes[id as usize].children;
        if let Some(&child) = children.get(next) {
            frame.1 += 1;
            uses[child as usize] += 1;
            match state[child as usize] {
                NEW => {
                    state[child as usize] = OPEN;
                    stack.push((child, 0));
                }
                OPEN => return None,
                _ => {}
            }
        } else {
            state[id as usize] = DONE;
            order.push(id);
            stack.pop();
        }
    }
    Some((order, uses))
}

/// Lifts every liftable node reached more than once, numbering fresh
/// symbols from `graph.fresh_start` in dependency order, and rebuilds the
/// rest around them.
pub(super) fn rebuild(
    ctx: &Ctx<'_>,
    graph: &Graph,
    root: u32,
    order: &[u32],
    uses: &[u32],
) -> Result<LiftedExpression, Error> {
    let count = graph.nodes.len();
    // What a parent sees: the symbol of a lifted node, or the rebuilt node.
    let mut seen: Vec<Option<Expr>> = vec![None; count];
    let mut definitions = Vec::new();
    let mut index = graph.fresh_start;
    let mut parts = Vec::new();
    for &id in order {
        let node = &graph.nodes[id as usize];
        parts.clear();
        let mut changed = node.regrouped;
        for &child in &node.children {
            let child_node = &graph.nodes[child as usize];
            let value = seen[child as usize].unwrap_or(child_node.expr);
            changed |= value != child_node.expr;
            parts.push(value);
        }
        let rebuilt = if !changed {
            node.expr
        } else {
            match node.shape {
                Shape::Leaf => node.expr,
                Shape::Call(function) => ctx.construct(function, &parts)?,
                Shape::Apply => ctx.apply(parts[0], &parts[1..])?,
                Shape::Guarded => ctx.guarded(parts[0], &parts[1..])?,
            }
        };
        if node.liftable && uses[id as usize] >= 2 && id != root {
            let symbol = ctx.fresh_symbol(index, SymbolOptions::default())?;
            index += 1;
            definitions.push((symbol, rebuilt));
            seen[id as usize] = Some(symbol);
        } else if rebuilt != node.expr {
            seen[id as usize] = Some(rebuilt);
        }
    }
    let expression = seen[root as usize].unwrap_or(graph.nodes[root as usize].expr);
    Ok(LiftedExpression {
        definitions,
        expression,
    })
}
