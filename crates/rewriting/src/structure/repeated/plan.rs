//! Which nodes become definitions, in what order, and the rebuilt result.

use cedar_kernel::{BuiltinFunction, Ctx, Error, Expr, FunctionId, NodeView, SymbolOptions};

use super::LiftedExpression;
use super::graph::{Graph, Shape};

/// What a rebuild gave: the result, or the nodes whose construction over
/// symbols did more than reorder (see [`plain`]), which the caller freezes
/// before trying again.
pub(super) enum Rebuilt {
    Done(LiftedExpression),
    Frozen(Vec<u32>),
}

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
) -> Result<Rebuilt, Error> {
    let count = graph.nodes.len();
    let mut frozen = Vec::new();
    let mut scratch = Scratch::default();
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
            let rebuilt = match node.shape {
                Shape::Leaf => node.expr,
                Shape::Call(function) => ctx.construct(function, &parts)?,
                Shape::Apply => ctx.apply(parts[0], &parts[1..])?,
                Shape::Guarded => ctx.guarded(parts[0], &parts[1..])?,
            };
            if rebuilt != node.expr && !plain(ctx, node.shape, &parts, rebuilt, &mut scratch)? {
                frozen.push(id);
            }
            rebuilt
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
    if !frozen.is_empty() {
        return Ok(Rebuilt::Frozen(frozen));
    }
    let expression = seen[root as usize].unwrap_or(graph.nodes[root as usize].expr);
    Ok(Rebuilt::Done(LiftedExpression {
        definitions,
        expression,
    }))
}

/// Whether construction over `parts` only reordered them (and flattened
/// sums into sums, products into products). Anything more means a rule saw
/// a symbol where the input had its value, and the two can differ: a fresh
/// symbol is a defined value, so `-s + s` cancels where `-t + t` with `t`
/// possibly undefined does not. Such a node must keep its value inside.
fn plain(
    ctx: &Ctx<'_>,
    shape: Shape,
    parts: &[Expr],
    rebuilt: Expr,
    scratch: &mut Scratch,
) -> Result<bool, Error> {
    let view = ctx.view(rebuilt)?;
    Ok(match (shape, view) {
        (
            Shape::Call(function),
            NodeView::Call {
                function: built,
                arguments,
            },
        ) if built == function => same_parts(ctx, function, parts, arguments, scratch)?,
        (Shape::Apply, NodeView::Apply { head, arguments }) => {
            head == parts[0] && arguments == &parts[1..]
        }
        (Shape::Guarded, NodeView::Guarded { value, conditions }) => {
            let mut wanted = parts[1..].to_vec();
            wanted.sort_by(|&a, &b| ctx.compare(a, b));
            wanted.dedup();
            value == parts[0] && conditions == wanted.as_slice()
        }
        _ => false,
    })
}

/// Buffers reused across the nodes of one rebuild.
#[derive(Default)]
pub(super) struct Scratch {
    wanted: Vec<u64>,
    built: Vec<u64>,
}

/// `arguments` are `parts`, possibly reordered, with nested sums (in a
/// sum) or products (in a product) flattened.
fn same_parts(
    ctx: &Ctx<'_>,
    function: FunctionId,
    parts: &[Expr],
    arguments: &[Expr],
    scratch: &mut Scratch,
) -> Result<bool, Error> {
    if parts == arguments {
        return Ok(true);
    }
    let associative =
        function == BuiltinFunction::Add.id() || function == BuiltinFunction::Multiply.id();
    scratch.wanted.clear();
    for &part in parts {
        match ctx.view(part)? {
            NodeView::Call {
                function: inner,
                arguments: inside,
            } if associative && inner == function => {
                scratch.wanted.extend(inside.iter().map(|e| e.to_bits()))
            }
            _ => scratch.wanted.push(part.to_bits()),
        }
    }
    if scratch.wanted.len() != arguments.len() {
        return Ok(false);
    }
    scratch.built.clear();
    scratch.built.extend(arguments.iter().map(|e| e.to_bits()));
    scratch.wanted.sort_unstable();
    scratch.built.sort_unstable();
    Ok(scratch.wanted == scratch.built)
}
