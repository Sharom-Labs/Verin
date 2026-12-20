//! Shared parts of sums and products: `a + b + c` and `a + b + d` share
//! the group `a + b`, which becomes one node both are rebuilt from
//! (`(a + b) + c`). Sums and products are flat and sorted, so a shared
//! part is never a node of its own until it is found here.
//!
//! The search follows SymPy's `match_common_args` (in `cse_main.py`), on
//! node ids: each sum (then each product) in turn is intersected with the
//! later ones sharing at least two arguments with it, smallest overlap
//! first, so smaller groups form first and nest inside larger ones. The
//! cost is the number of (argument, node containing it) pairs visited,
//! not the square of the number of sums.
//!
//! Every regrouped node is checked: construction over its new children
//! must give the node itself, or it keeps its real children. Groups are
//! built by construction, so they equal construction over their children
//! by definition. Together this makes substituting the definitions back
//! give the input node exactly.

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, FactBits, FunctionId};

use super::graph::{Graph, Node, Shape};

/// Regroups the sums, then the products, of `graph`.
pub(super) fn regroup(ctx: &Ctx<'_>, graph: &mut Graph) -> Result<(), Error> {
    for function in [BuiltinFunction::Add, BuiltinFunction::Multiply] {
        Search::new(ctx, graph, function.id())?.run(graph)?;
    }
    Ok(())
}

struct Search<'c, 'w> {
    ctx: &'c Ctx<'w>,
    function: FunctionId,
    /// The node of each sum (or product) taking part, in graph order.
    funcs: Vec<u32>,
    /// Each one's current arguments, as sorted node ids.
    arguments: Vec<Vec<u32>>,
    /// For each node id, the funcs having it among their arguments
    /// (ascending).
    holders: Vec<Vec<u32>>,
    changed: Vec<bool>,
}

impl<'c, 'w> Search<'c, 'w> {
    fn new(ctx: &'c Ctx<'w>, graph: &Graph, function: FunctionId) -> Result<Search<'c, 'w>, Error> {
        let multiply = function == BuiltinFunction::Multiply.id();
        let mut funcs = Vec::new();
        let mut arguments = Vec::new();
        for (id, node) in graph.nodes.iter().enumerate() {
            if node.shape != Shape::Call(function) || !node.liftable || node.children.len() < 2 {
                continue;
            }
            // Products of matrices do not commute; only scalar products
            // regroup freely.
            if multiply && !ctx.facts(node.expr)?.bits.contains(FactBits::SCALAR) {
                continue;
            }
            let mut sorted = node.children.clone();
            sorted.sort_unstable();
            sorted.dedup();
            if sorted.len() != node.children.len() {
                continue;
            }
            funcs.push(id as u32);
            arguments.push(sorted);
        }
        let mut holders = vec![Vec::new(); graph.nodes.len()];
        for (index, list) in arguments.iter().enumerate() {
            for &argument in list {
                holders[argument as usize].push(index as u32);
            }
        }
        let changed = vec![false; funcs.len()];
        Ok(Search {
            ctx,
            function,
            funcs,
            arguments,
            holders,
            changed,
        })
    }

    fn run(mut self, graph: &mut Graph) -> Result<(), Error> {
        let mut counts = vec![0u32; self.funcs.len()];
        let mut touched = Vec::new();
        let mut candidates = Vec::new();
        let mut common = Vec::new();
        let mut parts = Vec::new();
        for i in 0..self.funcs.len() {
            if i % 64 == 0 {
                self.ctx.check()?;
            }
            touched.clear();
            for &argument in &self.arguments[i] {
                let holders = &self.holders[argument as usize];
                let next = holders.partition_point(|&j| j as usize <= i);
                for &j in &holders[next..] {
                    if counts[j as usize] == 0 {
                        touched.push(j);
                    }
                    counts[j as usize] += 1;
                }
            }
            candidates.clear();
            for &j in &touched {
                let count = std::mem::take(&mut counts[j as usize]);
                if count >= 2 {
                    candidates.push((count, j));
                }
            }
            candidates.sort_unstable();
            for position in 0..candidates.len() {
                let j = candidates[position].1 as usize;
                intersection(&self.arguments[i], &self.arguments[j], &mut common);
                if common.len() < 2 {
                    continue;
                }
                let Some(group) = self.group(graph, &common, &mut parts)? else {
                    continue;
                };
                self.replace(i, &common, group);
                self.replace(j, &common, group);
                for &(_, k) in &candidates[position + 1..] {
                    if contains_all(&self.arguments[k as usize], &common) {
                        self.replace(k as usize, &common, group);
                    }
                }
            }
        }
        self.finish(graph)
    }

    /// The node for the group of `common`, added to the graph if new;
    /// `None` if construction does not give a new sum or product.
    fn group(
        &mut self,
        graph: &mut Graph,
        common: &[u32],
        parts: &mut Vec<Expr>,
    ) -> Result<Option<u32>, Error> {
        parts.clear();
        parts.extend(common.iter().map(|&id| graph.nodes[id as usize].expr));
        let expr = self.ctx.construct(self.function, parts)?;
        if parts.contains(&expr) {
            return Ok(None);
        }
        let id = match graph.ids.get(&expr) {
            Some(&id) => {
                let node = &mut graph.nodes[id as usize];
                if node.shape != Shape::Call(self.function) || !node.liftable {
                    return Ok(None);
                }
                if node.children != common {
                    node.children = common.to_vec();
                    node.regrouped = true;
                }
                id
            }
            None => graph.add(Node {
                expr,
                shape: Shape::Call(self.function),
                children: common.to_vec(),
                liftable: true,
                regrouped: true,
            }),
        };
        if self.holders.len() <= id as usize {
            self.holders.resize(id as usize + 1, Vec::new());
        }
        Ok(Some(id))
    }

    /// Replaces `common` in func `index`'s arguments by `group`, unless
    /// they are exactly `common` (the func is the group itself).
    fn replace(&mut self, index: usize, common: &[u32], group: u32) {
        let current = &self.arguments[index];
        if current.as_slice() == common || self.funcs[index] == group {
            return;
        }
        let mut next: Vec<u32> = current
            .iter()
            .copied()
            .filter(|id| common.binary_search(id).is_err())
            .collect();
        if let Err(position) = next.binary_search(&group) {
            next.insert(position, group);
        }
        for &argument in common {
            let holders = &mut self.holders[argument as usize];
            if let Ok(position) = holders.binary_search(&(index as u32)) {
                holders.remove(position);
            }
        }
        let holders = &mut self.holders[group as usize];
        if let Err(position) = holders.binary_search(&(index as u32)) {
            holders.insert(position, index as u32);
        }
        self.arguments[index] = next;
        self.changed[index] = true;
    }

    /// Gives each changed func its new children where construction over
    /// them gives the func's node back.
    fn finish(self, graph: &mut Graph) -> Result<(), Error> {
        for (index, &id) in self.funcs.iter().enumerate() {
            if !self.changed[index] {
                continue;
            }
            let children = &self.arguments[index];
            let parts: Vec<Expr> = children
                .iter()
                .map(|&child| graph.nodes[child as usize].expr)
                .collect();
            let node = &graph.nodes[id as usize];
            if self.ctx.construct(self.function, &parts)? == node.expr {
                let node = &mut graph.nodes[id as usize];
                node.children = children.clone();
                node.regrouped = true;
            }
        }
        Ok(())
    }
}

/// The ids in both sorted lists.
fn intersection(a: &[u32], b: &[u32], common: &mut Vec<u32>) {
    let (mut i, mut j) = (0, 0);
    common.clear();
    while i < a.len() && j < b.len() {
        match a[i].cmp(&b[j]) {
            std::cmp::Ordering::Less => i += 1,
            std::cmp::Ordering::Greater => j += 1,
            std::cmp::Ordering::Equal => {
                common.push(a[i]);
                i += 1;
                j += 1;
            }
        }
    }
}

/// Whether sorted `all` contains every id of sorted `part`.
fn contains_all(all: &[u32], part: &[u32]) -> bool {
    part.iter().all(|id| all.binary_search(id).is_ok())
}
