//! The expression as a graph of distinct nodes, with dense ids.
//!
//! Each node keeps the children it is rebuilt from. They start as its real
//! children; regrouping (see `groups`) may replace those of a sum or
//! product by a shorter list that includes a new group node, which is
//! added to the graph. Every node always equals construction of its head
//! over its children, which is what makes the result round-trip exactly.

use cedar_kernel::{Ctx, Error, Expr, FunctionId, NodeView};

use crate::structure::handles::HandleMap;
use crate::structure::{Heads, Part, part};

/// How a node is rebuilt from its children.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Shape {
    /// No children: kept as it is.
    Leaf,
    Call(FunctionId),
    /// The first child is the head.
    Apply,
    /// The first child is the value, the rest its conditions.
    Guarded,
}

pub(super) struct Node {
    pub expr: Expr,
    pub shape: Shape,
    pub children: Vec<u32>,
    /// May become a definition: calls and applications, not containers,
    /// guarded values, or leaves.
    pub liftable: bool,
    /// The children are not the node's real arguments.
    pub regrouped: bool,
}

pub(super) struct Graph {
    pub ids: HandleMap<u32>,
    pub nodes: Vec<Node>,
    /// One more than the largest index of a fresh symbol in the input, so
    /// new fresh symbols never print like an input one.
    pub fresh_start: u32,
}

impl Graph {
    pub fn of(ctx: &Ctx<'_>, heads: Heads, root: Expr) -> Result<(Graph, u32), Error> {
        let mut graph = Graph {
            ids: HandleMap::default(),
            nodes: Vec::new(),
            fresh_start: 0,
        };
        let root = graph.visit(ctx, heads, root)?;
        Ok((graph, root))
    }

    /// Adds a node built by regrouping (or finds it), returning its id.
    pub fn add(&mut self, node: Node) -> u32 {
        if let Some(&id) = self.ids.get(&node.expr) {
            return id;
        }
        let id = self.nodes.len() as u32;
        self.ids.insert(node.expr, id);
        self.nodes.push(node);
        id
    }

    fn visit(&mut self, ctx: &Ctx<'_>, heads: Heads, e: Expr) -> Result<u32, Error> {
        if let Some(&id) = self.ids.get(&e) {
            return Ok(id);
        }
        if self.nodes.len().is_multiple_of(1024) {
            ctx.check()?;
        }
        let (shape, liftable, first, rest): (Shape, bool, Option<Expr>, &[Expr]) =
            match part(ctx, heads, e)? {
                Part::Leaf => {
                    self.note_fresh(ctx, e)?;
                    (Shape::Leaf, false, None, &[])
                }
                Part::Opaque => (Shape::Leaf, false, None, &[]),
                Part::Container {
                    function,
                    arguments,
                } => (Shape::Call(function), false, None, arguments),
                Part::Call {
                    function,
                    arguments,
                } => (Shape::Call(function), true, None, arguments),
                Part::Apply { head, arguments } => (Shape::Apply, true, Some(head), arguments),
                Part::Guarded { value, conditions } => {
                    (Shape::Guarded, false, Some(value), conditions)
                }
            };
        let mut children = Vec::with_capacity(rest.len() + usize::from(first.is_some()));
        for child in first.into_iter().chain(rest.iter().copied()) {
            children.push(self.visit(ctx, heads, child)?);
        }
        Ok(self.add(Node {
            expr: e,
            shape,
            children,
            liftable,
            regrouped: false,
        }))
    }

    fn note_fresh(&mut self, ctx: &Ctx<'_>, e: Expr) -> Result<(), Error> {
        if let NodeView::Symbol(id) = ctx.view(e)?
            && let Some(origin) = ctx.symbol_definition(id)?.fresh
        {
            self.fresh_start = self.fresh_start.max(origin.local_index.saturating_add(1));
        }
        Ok(())
    }
}
