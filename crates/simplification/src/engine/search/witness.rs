//! The successful unions form a forest. A congruence edge points to a
//! previously connected child pair. Follow only the winner's path, not
//! every external proposal that happened to join the same e-class.

use verin_kernel::{Ctx, Error, IdSet, RuleTheorem};

#[derive(Clone, Copy)]
pub(super) enum Reason {
    Existing,
    External(&'static str),
    Congruence(usize, usize),
}

#[derive(Default)]
pub(super) struct Witness {
    edges: Vec<Vec<(usize, Reason)>>,
    has_external: bool,
}

impl Witness {
    pub(super) fn join(&mut self, left: usize, right: usize, reason: Reason) {
        self.has_external |= matches!(reason, Reason::External(_));
        let size = left.max(right) + 1;
        if size > self.edges.len() {
            self.edges.resize_with(size, Vec::new);
        }
        self.edges[left].push((right, reason));
        self.edges[right].push((left, reason));
    }

    pub(super) fn citations(
        &self,
        ctx: &Ctx<'_>,
        left: usize,
        right: usize,
    ) -> Result<Vec<RuleTheorem>, Error> {
        let mut citations = Vec::new();
        if !self.has_external {
            return Ok(citations);
        }
        let mut pending = vec![(left, right)];
        let mut used = IdSet::default();
        while let Some((a, b)) = pending.pop() {
            if a == b || !used.insert((a.min(b), a.max(b))) {
                continue;
            }
            let mut todo = vec![(a, a, 0, Reason::Existing)];
            let mut path = Vec::new();
            while let Some((node, parent, len, reason)) = todo.pop() {
                ctx.check()?;
                path.truncate(len);
                path.push(reason);
                if node == b {
                    for &reason in &path {
                        match reason {
                            Reason::External(citation) => {
                                citations.push(RuleTheorem(citation.into()))
                            }
                            Reason::Congruence(x, y) => pending.push((x, y)),
                            Reason::Existing => {}
                        }
                    }
                    break;
                }
                for &(next, reason) in &self.edges[node] {
                    if next != parent {
                        todo.push((next, node, len + 1, reason));
                    }
                }
            }
        }
        citations.sort();
        citations.dedup();
        Ok(citations)
    }
}
