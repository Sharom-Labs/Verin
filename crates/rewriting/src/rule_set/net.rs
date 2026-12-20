//! The decision tree (a discrimination net) over rule patterns.
//!
//! Each pattern becomes a sequence of keys, read in preorder: a call of an
//! ordered function is its function and arity followed by its arguments' keys;
//! a part without placeholders is the part itself; a placeholder, or a call
//! that defaults could skip, is "any" and stands for a whole subject
//! subtree. A call of a commutative function is one key, its function plus
//! one *representative* argument head that every match must contain (its
//! arguments can match in any order, so they are not walked); the
//! signature filter then checks the rest.
//!
//! Looking up a subject walks the net along every edge the subject allows
//! and returns the rules stored where the walk ends: a superset of the rules
//! that can match, which the caller tries in rule order. The net is built
//! once per rule set; a lookup costs about one hash probe per subject node
//! plus the size of the candidate list, instead of one match per rule.

use verin_kernel::{Commutativity, Ctx, Error, Expr, FunctionId, IdMap, NodeView};

use super::signature::{mandatory, skippable};
use crate::matching::{CallKind, Pattern, Variable};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Key {
    Call(FunctionId, u32),
    Commutative(FunctionId, Option<Part>),
    Part(Expr),
}

/// The representative argument of a commutative call.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Part {
    Head(FunctionId),
    Whole(Expr),
}

#[derive(Clone, Copy, Debug)]
enum Edge {
    Any,
    Key(Key),
}

#[derive(Default)]
struct Node {
    edges: IdMap<Key, usize>,
    any: Option<usize>,
    rules: Vec<u32>,
}

pub(crate) struct Net {
    nodes: Vec<Node>,
}

impl Net {
    pub(crate) fn new() -> Net {
        Net {
            nodes: vec![Node::default()],
        }
    }

    pub(crate) fn insert(&mut self, pattern: &Pattern, variables: &[Variable], rule: u32) {
        let mut edges = Vec::new();
        keys(pattern, variables, &mut edges);
        let mut node = 0;
        for edge in edges {
            let existing = match edge {
                Edge::Any => self.nodes[node].any,
                Edge::Key(key) => self.nodes[node].edges.get(&key).copied(),
            };
            node = match existing {
                Some(next) => next,
                None => {
                    let next = self.nodes.len();
                    self.nodes.push(Node::default());
                    match edge {
                        Edge::Any => self.nodes[node].any = Some(next),
                        Edge::Key(key) => {
                            self.nodes[node].edges.insert(key, next);
                        }
                    }
                    next
                }
            };
        }
        self.nodes[node].rules.push(rule);
    }

    /// The rules that may match `subject`, ascending and without repeats.
    pub(crate) fn candidates(
        &self,
        ctx: &Ctx<'_>,
        subject: Expr,
        out: &mut Vec<u32>,
    ) -> Result<(), Error> {
        out.clear();
        let mut stack = vec![subject];
        self.walk(ctx, 0, &mut stack, out)?;
        out.sort_unstable();
        out.dedup();
        Ok(())
    }

    fn walk(
        &self,
        ctx: &Ctx<'_>,
        node: usize,
        stack: &mut Vec<Expr>,
        out: &mut Vec<u32>,
    ) -> Result<(), Error> {
        let here = &self.nodes[node];
        let Some(term) = stack.pop() else {
            out.extend_from_slice(&here.rules);
            return Ok(());
        };
        if let Some(any) = here.any {
            self.walk(ctx, any, stack, out)?;
        }
        if !here.edges.is_empty() {
            if let Some(&next) = here.edges.get(&Key::Part(term)) {
                self.walk(ctx, next, stack, out)?;
            }
            if let NodeView::Call {
                function,
                arguments,
            } = ctx.view(term)?
            {
                if commutative(ctx, function) {
                    let mut parts: Vec<Option<Part>> = vec![None];
                    for &argument in arguments {
                        parts.push(Some(Part::Whole(argument)));
                        if let NodeView::Call { function, .. } = ctx.view(argument)? {
                            let head = Some(Part::Head(function));
                            if !parts.contains(&head) {
                                parts.push(head);
                            }
                        }
                    }
                    for part in parts {
                        if let Some(&next) = here.edges.get(&Key::Commutative(function, part)) {
                            self.walk(ctx, next, stack, out)?;
                        }
                    }
                } else if let Some(&next) =
                    here.edges.get(&Key::Call(function, arguments.len() as u32))
                {
                    let depth = stack.len();
                    stack.extend(arguments.iter().rev());
                    self.walk(ctx, next, stack, out)?;
                    stack.truncate(depth);
                }
            }
        }
        stack.push(term);
        Ok(())
    }
}

fn commutative(ctx: &Ctx<'_>, function: FunctionId) -> bool {
    ctx.registry()
        .function_descriptor(function)
        .is_some_and(|d| d.properties.commutativity != Commutativity::Never)
}

fn keys(p: &Pattern, variables: &[Variable], out: &mut Vec<Edge>) {
    match p {
        Pattern::Literal(e) => out.push(Edge::Key(Key::Part(*e))),
        Pattern::Variable(_) | Pattern::Apply { .. } => out.push(Edge::Any),
        Pattern::Call {
            function,
            arguments,
            kind,
        } => {
            if skippable(arguments, *kind, variables)
                || (*kind == CallKind::Commutative
                    && mandatory(arguments, variables) != arguments.len())
            {
                out.push(Edge::Any);
                return;
            }
            match kind {
                CallKind::Ordered => {
                    out.push(Edge::Key(Key::Call(*function, arguments.len() as u32)));
                    for argument in arguments.iter() {
                        keys(argument, variables, out);
                    }
                }
                // Argument count is not fixed. The signature already
                // requires the head, so a wildcard here cannot miss a split.
                CallKind::AssociativeOrdered | CallKind::SequenceOrdered => out.push(Edge::Any),
                _ => out.push(Edge::Key(Key::Commutative(
                    *function,
                    representative(arguments, variables),
                ))),
            }
        }
    }
}

/// An argument every match must contain as a whole argument of the
/// subject: a call that cannot be skipped (preferring heads other than
/// `power`, which is everywhere) or a part without placeholders.
fn representative(arguments: &[Pattern], variables: &[Variable]) -> Option<Part> {
    let power = verin_kernel::BuiltinFunction::Power.id();
    let mut best: Option<(u8, Part)> = None;
    for argument in arguments {
        let candidate = match argument {
            Pattern::Call {
                function,
                arguments,
                kind,
            } if !skippable(arguments, *kind, variables) => {
                let rank = if *function == power { 2 } else { 0 };
                Some((rank, Part::Head(*function)))
            }
            Pattern::Literal(e) => Some((1, Part::Whole(*e))),
            _ => None,
        };
        if let Some(candidate) = candidate
            && best.is_none_or(|best| candidate.0 < best.0)
        {
            best = Some(candidate);
        }
    }
    best.map(|(_, part)| part)
}
