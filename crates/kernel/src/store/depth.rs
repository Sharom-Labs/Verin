//! Bound the longest dependency path before publishing a node. Both normal
//! construction and the quiet-call fast path go through `record`. Children
//! are already interned: no recursive walk, even for a shared subexpression.
use super::{Error, ErrorKind, Expr, Facts, Node, NodeRecord, Store, UNSETTLED};
use crate::{Truth, Value};
use std::sync::atomic::AtomicU8;

use verin_execution::MAX_EXPRESSION_DEPTH as MAX_DEPTH;

impl Store {
    pub(crate) fn record(
        &self,
        node: Node,
        facts: Facts,
        hash: u128,
        scalar_arguments: bool,
    ) -> Result<NodeRecord, Error> {
        // Hashing already checked the handles against this generation.
        let depth = match &node {
            Node::Symbol { id, .. } => self
                .symbol(*id)
                .and_then(|s| s.domain)
                .map_or(0, |domain| self.parent_depth(domain)),
            Node::Pending(id) => {
                let entry = self
                    .pending(*id)
                    .expect("pending entry precedes its handle");
                self.argument_depth(&entry.spec.arguments)
            }
            _ => node
                .children()
                .map(|e| self.parent_depth(e))
                .max()
                .unwrap_or(0),
        };
        if depth > MAX_DEPTH {
            return Err(Error::new(
                ErrorKind::InvalidArgument {
                    parameter: "expression".into(),
                },
                format!(
                    "expression nesting exceeds {MAX_DEPTH} levels; use a shallower expression"
                ),
            ));
        }
        Ok(NodeRecord {
            node,
            facts,
            hash: [hash as u64, (hash >> 64) as u64],
            settled: AtomicU8::new(UNSETTLED),
            scalar_arguments,
            depth,
        })
    }

    fn parent_depth(&self, child: Expr) -> u16 {
        self.node(child.index())
            .expect("child precedes parent")
            .depth
            + 1
    }

    fn argument_depth(&self, args: &[Value]) -> u16 {
        args.iter()
            .map(|arg| match arg {
                Value::Expr(e) | Value::Truth(Truth::UnknownWith(e)) => self.parent_depth(*e),
                Value::List(items) => self.argument_depth(items),
                Value::Certificate(c) => std::iter::once(c.claim)
                    .chain(c.payload.iter().copied())
                    .map(|e| self.parent_depth(e))
                    .max()
                    .unwrap_or(0),
                _ => 0,
            })
            .max()
            .unwrap_or(0)
    }
}
