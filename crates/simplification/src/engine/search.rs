//! Opt-in exploration after the cheap fixed-point passes.
//!
//! E-nodes are concrete, canonical Verin expressions. Union-find records
//! their e-classes; rebuilding parents transports those equivalences through
//! congruence using the engine's own canonical constructors. We materialize
//! representatives incrementally rather than expanding a Cartesian product.
//! The portfolio instead keeps small beams of *whole* representatives, in
//! deterministic round-robin order.

use std::time::Duration;

use verin_kernel::{
    Ctx, Error, ErrorKind, EvidenceLevel, Expr, IdMap, IdSet, NodeView, ReportStep,
};

use super::{Engine, enters, independent_check};
use crate::methods::{METHODS, Tools, search::Move};
use crate::options::Strategy;
use crate::report::SimplifyStep;

const NODE_LIMIT: usize = 20_000;
const VISIT_LIMIT: usize = 200_000;
const SUBJECT_LIMIT: usize = 2_000;
const RULE_LIMIT: usize = 512;
const WATCHDOG: Duration = Duration::from_secs(30);
const WIDTH: usize = 3;

#[derive(Default)]
struct Limits {
    visits: usize,
    applications: usize,
    subjects: usize,
    checks: IdMap<(Expr, Expr), bool>,
}

impl Limits {
    fn visit(&mut self, engine: &mut Engine<'_, '_, '_>) -> bool {
        self.visits += 1;
        if self.visits > VISIT_LIMIT {
            engine.report.budget_exhausted = true;
            return false;
        }
        // These bookkeeping visits don't run a rule or allocate an e-node;
        // those operations poll independently before spending work.
        self.visits % 32 != 1 || engine.spend(0)
    }

    fn applied(&mut self, engine: &mut Engine<'_, '_, '_>) -> bool {
        self.applications += 1;
        if self.applications > RULE_LIMIT {
            engine.report.budget_exhausted = true;
            return false;
        }
        true
    }
}

struct Node {
    expr: Expr,
    children: Vec<usize>,
    parent: usize,
    members: Vec<usize>,
}

#[derive(Default)]
struct Graph {
    ids: IdMap<Expr, usize>,
    nodes: Vec<Node>,
    transported: IdSet<(usize, usize, usize)>,
}

impl Graph {
    fn add(&mut self, engine: &mut Engine<'_, '_, '_>, expr: Expr) -> Result<Option<usize>, Error> {
        if let Some(&id) = self.ids.get(&expr) {
            return Ok(Some(id));
        }
        let kids = children(engine.tools.ctx, expr)?;
        let mut ids = Vec::new();
        for &child in kids {
            let Some(id) = self.add(engine, child)? else {
                return Ok(None);
            };
            ids.push(id);
        }
        if self.nodes.len() == NODE_LIMIT || !engine.spend(1) {
            engine.report.budget_exhausted = true;
            return Ok(None);
        }
        let id = self.nodes.len();
        self.ids.insert(expr, id);
        self.nodes.push(Node {
            expr,
            children: ids,
            parent: id,
            members: vec![id],
        });
        Ok(Some(id))
    }

    fn class(&self, mut id: usize) -> usize {
        while self.nodes[id].parent != id {
            id = self.nodes[id].parent;
        }
        id
    }

    /// A cyclic equation stays in the graph; do not unroll it into larger
    /// and larger concrete representatives during congruence rebuilding.
    fn would_unroll(&self, parent: usize, replacement: usize) -> bool {
        let target = self.class(parent);
        let mut stack = vec![replacement];
        let mut seen = IdSet::default();
        while let Some(id) = stack.pop() {
            if self.class(id) == target {
                return true;
            }
            if seen.insert(id) {
                stack.extend(self.nodes[id].children.iter().copied());
            }
        }
        false
    }

    fn union(&mut self, left: usize, right: usize) -> bool {
        let (mut a, mut b) = (self.class(left), self.class(right));
        if a == b {
            return false;
        }
        if self.nodes[a].members.len() < self.nodes[b].members.len() {
            std::mem::swap(&mut a, &mut b);
        }
        self.nodes[b].parent = a;
        let members = std::mem::take(&mut self.nodes[b].members);
        self.nodes[a].members.extend(members);
        true
    }
}

impl Engine<'_, '_, '_> {
    pub(super) fn explore(
        &mut self,
        input: Expr,
        baseline: Expr,
        strategy: Strategy,
    ) -> Result<Expr, Error> {
        if self.tools.size(baseline)? == 0 || self.methods.is_empty() || !self.spend(0) {
            return Ok(baseline);
        }
        let mut moves = Vec::new();
        for &method in self.methods {
            Move::for_method(&METHODS[method], &mut moves);
        }
        if moves.is_empty() {
            return Ok(baseline);
        }
        // The watchdog is a last resort, not an alternate work schedule.
        self.watchdog = Some(
            self.tools
                .ctx
                .run()
                .clock()
                .elapsed()
                .saturating_add(WATCHDOG),
        );
        let result = match strategy {
            Strategy::Search => self.saturate(input, baseline, &moves),
            Strategy::Portfolio => self.portfolio(baseline, &moves),
            Strategy::Passes => unreachable!(),
        };
        self.watchdog = None;
        result
    }

    fn saturate(&mut self, input: Expr, baseline: Expr, moves: &[Move]) -> Result<Expr, Error> {
        let ctx = self.tools.ctx;
        let mut graph = Graph::default();
        let mut limits = Limits::default();
        let mut best = baseline;
        let Some(root) = graph.add(self, baseline)? else {
            return Ok(best);
        };
        if input != baseline {
            let Some(seed) = graph.add(self, input)? else {
                return Ok(best);
            };
            // Seed the graph with the equivalence already established by
            // the passes. This is not new evidence; any new result must
            // still pass the independent check against the pass result.
            graph.union(root, seed);
        }
        let start = self.report.trace.len();
        let mut seen = IdSet::default();
        let mut cursor = 0;
        'round: loop {
            let mut changed = false;
            let end = graph.nodes.len();
            for id in cursor..end {
                if !limits.visit(self) {
                    break 'round;
                }
                let expr = graph.nodes[id].expr;
                if children(ctx, expr)?.is_empty() || self.may_be_infinite(expr)? {
                    continue;
                }
                limits.subjects += 1;
                if limits.subjects > SUBJECT_LIMIT {
                    self.report.budget_exhausted = true;
                    break 'round;
                }
                for &rule in moves {
                    if !limits.visit(self) {
                        break 'round;
                    }
                    let Some(output) = self.propose(rule, expr)? else {
                        continue;
                    };
                    if graph
                        .ids
                        .get(&output)
                        .is_some_and(|&other| graph.class(other) == graph.class(id))
                    {
                        // The graph already knows this equality. No new
                        // e-node, union, or result candidate follows from it.
                        continue;
                    }
                    if !self.check_candidate(expr, output, &mut limits)? {
                        continue;
                    }
                    if !limits.applied(self) {
                        break 'round;
                    }
                    let Some(other) = graph.add(self, output)? else {
                        break 'round;
                    };
                    changed |= graph.union(id, other);
                    if graph.class(id) == graph.class(root) && seen.insert(output) {
                        best = self
                            .compete("search", rule.name(), baseline, best, output, &mut limits)?
                            .0;
                    }
                }
            }
            cursor = end;
            for id in 0..end {
                for pos in 0..graph.nodes[id].children.len() {
                    let child = graph.nodes[id].children[pos];
                    let class = graph.class(child);
                    for member in 0..graph.nodes[class].members.len() {
                        if !limits.visit(self) {
                            break 'round;
                        }
                        let other = graph.nodes[class].members[member];
                        if other == child
                            || !graph.transported.insert((id, pos, other))
                            || graph.would_unroll(id, other)
                        {
                            continue;
                        }
                        if !self.spend(1) {
                            break 'round;
                        }
                        let expr = graph.nodes[id].expr;
                        let args = graph.nodes[id]
                            .children
                            .iter()
                            .enumerate()
                            .map(|(i, &old)| graph.nodes[if i == pos { other } else { old }].expr)
                            .collect::<Vec<_>>();
                        if let Some(rebuilt) = rebuild(ctx, expr, &args)? {
                            let Some(new) = graph.add(self, rebuilt)? else {
                                break 'round;
                            };
                            changed |= graph.union(id, new);
                            if graph.class(id) == graph.class(root) && seen.insert(rebuilt) {
                                best = self
                                    .compete(
                                        "search",
                                        "congruence",
                                        baseline,
                                        best,
                                        rebuilt,
                                        &mut limits,
                                    )?
                                    .0;
                            }
                        }
                    }
                }
            }
            let class = graph.class(root);
            for &id in &graph.nodes[class].members {
                let expr = graph.nodes[id].expr;
                if expr != baseline && expr != input && seen.insert(expr) {
                    best = self
                        .compete("search", "e-graph", baseline, best, expr, &mut limits)?
                        .0;
                }
            }
            if !self.spend(0)
                || self.tools.size(best)? == 0
                || (!changed && cursor == graph.nodes.len())
            {
                break;
            }
        }
        self.mark_winner(start, best);
        self.record_winner("search", baseline, best);
        Ok(best)
    }

    fn portfolio(&mut self, baseline: Expr, moves: &[Move]) -> Result<Expr, Error> {
        let mut best = baseline;
        let start = self.report.trace.len();
        let mut limits = Limits::default();
        loop {
            let old_best = best;
            let mut forward = Beam::new(best);
            let mut reverse = Beam::new(best);
            while (!forward.next.is_empty() || !reverse.next.is_empty()) && self.spend(0) {
                best = self.beam_step(
                    &mut forward,
                    moves.iter().copied(),
                    "forward",
                    baseline,
                    best,
                    &mut limits,
                )?;
                best = self.beam_step(
                    &mut reverse,
                    moves.iter().rev().copied(),
                    "reverse",
                    baseline,
                    best,
                    &mut limits,
                )?;
                if self.tools.size(best)? == 0 {
                    break;
                }
            }
            if best == old_best || self.report.budget_exhausted || self.tools.size(best)? == 0 {
                break;
            }
        }
        self.mark_winner(start, best);
        self.record_winner("portfolio", baseline, best);
        Ok(best)
    }

    fn beam_step(
        &mut self,
        beam: &mut Beam,
        rules: impl Iterator<Item = Move> + Clone,
        label: &str,
        baseline: Expr,
        mut best: Expr,
        limits: &mut Limits,
    ) -> Result<Expr, Error> {
        let ctx = self.tools.ctx;
        let mut next = Vec::new();
        for top in std::mem::take(&mut beam.next) {
            let parts = distinct_parts(ctx, top)?;
            if parts.len() > SUBJECT_LIMIT {
                self.report.budget_exhausted = true;
                break;
            }
            'parts: for part in parts {
                if !limits.visit(self) {
                    break;
                }
                if self.may_be_infinite(part)? {
                    continue;
                }
                for rule in rules.clone() {
                    if !limits.visit(self) {
                        break 'parts;
                    }
                    let Some(out) = self.propose(rule, part)? else {
                        continue;
                    };
                    if !self.check_candidate(part, out, limits)? {
                        continue;
                    }
                    if !limits.applied(self) {
                        break 'parts;
                    }
                    let Some(candidate) = replace(ctx, top, part, out, &mut IdMap::default())?
                    else {
                        continue;
                    };
                    if !beam.seen.insert(candidate) {
                        continue;
                    }
                    if !self.spend(1) {
                        break 'parts;
                    }
                    let (winner, checked) =
                        self.compete("portfolio", label, baseline, best, candidate, limits)?;
                    best = winner;
                    let cost = self.tools.size(candidate)?;
                    let ceiling = self.tools.size(best)?;
                    if checked && cost <= ceiling.saturating_add(ceiling / 5) {
                        next.push((cost, candidate));
                    }
                }
            }
        }
        // Stable sorting: different rule orders purposefully keep different
        // candidates on ties. Never order by a workspace handle.
        let ceiling = self.tools.size(best)?;
        next.retain(|&(cost, _)| cost <= ceiling.saturating_add(ceiling / 5));
        next.sort_by_key(|&(cost, _)| cost);
        beam.next = next.into_iter().take(WIDTH).map(|(_, expr)| expr).collect();
        Ok(best)
    }

    fn propose(&mut self, rule: Move, input: Expr) -> Result<Option<Expr>, Error> {
        let ctx = self.tools.ctx;
        if !rule.applies(ctx, input)? || !self.spend(1) {
            return Ok(None);
        }
        let remaining = self.remaining().unwrap_or(WATCHDOG);
        let attempt = ctx.with_time_budget(remaining, |bounded| {
            let mut tools = Tools::new(bounded);
            tools.exploring = true;
            tools.matching_selected = self.tools.matching_selected;
            std::mem::swap(&mut tools.measure, &mut self.tools.measure);
            let proposal = rule.run(&mut tools, input);
            std::mem::swap(&mut tools.measure, &mut self.tools.measure);
            bounded.check()?;
            proposal
        });
        let attempt = match attempt {
            Err(e) if matches!(e.kind, ErrorKind::Undefined { .. }) => return Ok(None),
            other => other,
        };
        let Some(output) = self.completed(attempt)? else {
            return Ok(None);
        };
        Ok((input != output).then_some(output))
    }

    fn check_candidate(
        &mut self,
        input: Expr,
        output: Expr,
        limits: &mut Limits,
    ) -> Result<bool, Error> {
        if input == output {
            return Ok(true);
        }
        if !self.spend(1) {
            return Ok(false);
        }
        if let Some(&verdict) = limits.checks.get(&(input, output)) {
            return Ok(verdict);
        }
        let ctx = self.tools.ctx;
        let attempt = ctx.with_time_budget(self.remaining().unwrap_or(WATCHDOG), |bounded| {
            let verdict = independent_check(bounded, input, output)?;
            bounded.check()?;
            Ok(verdict)
        });
        let Some(verdict) = self.completed(attempt)? else {
            return Ok(false);
        };
        // Samples alone must not admit a change in explicit obstructions.
        let guards = |expr| {
            Ok::<_, Error>(match ctx.view(expr)? {
                NodeView::Guarded { conditions, .. } => conditions,
                _ => &[][..],
            })
        };
        let checked = verdict <= EvidenceLevel::VerinProved
            || (verdict == EvidenceLevel::NumericallyChecked && guards(input)? == guards(output)?);
        limits.checks.insert((input, output), checked);
        // The exact checker establishes equality of both value and domain.
        // This memo also covers the inverse edge of a proved local rule.
        if verdict <= EvidenceLevel::VerinProved {
            limits.checks.insert((output, input), true);
        }
        Ok(checked)
    }

    fn compete(
        &mut self,
        strategy: &'static str,
        rule: &str,
        baseline: Expr,
        best: Expr,
        candidate: Expr,
        limits: &mut Limits,
    ) -> Result<(Expr, bool), Error> {
        if candidate == baseline || candidate == best {
            return Ok((best, true));
        }
        let ctx = self.tools.ctx;
        let started = self.diagnostic.then(|| ctx.run().clock().elapsed());
        let cost = self.tools.size(candidate)?;
        let checked = self.check_candidate(baseline, candidate, limits)?;
        let wins = checked && cost < self.tools.size(best)?;
        if let Some(started) = started {
            let elapsed = ctx.run().clock().elapsed().saturating_sub(started);
            self.report.trace.push(ReportStep {
                method: strategy.to_owned(),
                rule: rule.to_owned(),
                before: baseline,
                after: Some(candidate),
                size_before: self.tools.size(baseline)?,
                size_after: cost,
                elapsed,
                accepted: wins,
                conditions: Vec::new(),
                evidence: None,
            });
        }
        Ok((if wins { candidate } else { best }, checked))
    }

    fn record_winner(&mut self, method: &'static str, baseline: Expr, winner: Expr) {
        if baseline != winner {
            self.report.steps.push(SimplifyStep {
                method: method.into(),
                subject: baseline,
                output: winner,
                theorems: Vec::new(),
                conditions: Vec::new(),
                elapsed: Duration::ZERO,
            });
        }
    }

    fn mark_winner(&mut self, start: usize, winner: Expr) {
        let mut marked = false;
        for step in &mut self.report.trace[start..] {
            step.accepted &= !marked && step.after == Some(winner);
            if step.accepted {
                marked = true;
            } else {
                step.after = None;
            }
        }
    }
}

struct Beam {
    next: Vec<Expr>,
    seen: IdSet<Expr>,
}

impl Beam {
    fn new(e: Expr) -> Self {
        let mut seen = IdSet::default();
        seen.insert(e);
        Self {
            next: vec![e],
            seen,
        }
    }
}

fn children<'w>(ctx: &Ctx<'w>, e: Expr) -> Result<&'w [Expr], Error> {
    Ok(match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if enters(ctx, function) => arguments,
        NodeView::Apply { arguments, .. } => arguments,
        // Treat guards as opaque. Rebuilding them must never move their
        // conditions into a different scope.
        _ => &[],
    })
}

fn rebuild(ctx: &Ctx<'_>, input: Expr, args: &[Expr]) -> Result<Option<Expr>, Error> {
    let constructed = match ctx.view(input)? {
        NodeView::Call { function, .. } => ctx.construct(function, args),
        NodeView::Apply { head, .. } => ctx.apply(head, args),
        _ => return Ok(None),
    };
    match constructed {
        Err(error) if matches!(error.kind, ErrorKind::Undefined { .. }) => Ok(None),
        other => other.map(Some),
    }
}

fn distinct_parts(ctx: &Ctx<'_>, start: Expr) -> Result<Vec<Expr>, Error> {
    let mut seen = IdSet::default();
    let mut work = vec![start];
    let mut parts = Vec::new();
    while let Some(e) = work.pop() {
        ctx.check()?;
        if !seen.insert(e) {
            continue;
        }
        parts.push(e);
        if parts.len() > SUBJECT_LIMIT {
            break;
        }
        work.extend(children(ctx, e)?.iter().rev().copied());
    }
    Ok(parts)
}

fn replace(
    ctx: &Ctx<'_>,
    node: Expr,
    part: Expr,
    out: Expr,
    memo: &mut IdMap<Expr, Expr>,
) -> Result<Option<Expr>, Error> {
    if node == part {
        return Ok(Some(out));
    }
    if let Some(&known) = memo.get(&node) {
        return Ok(Some(known));
    }
    let original = children(ctx, node)?;
    if original.is_empty() {
        return Ok(Some(node));
    }
    let mut args = Vec::with_capacity(original.len());
    for &arg in original {
        let Some(arg) = replace(ctx, arg, part, out, memo)? else {
            return Ok(None);
        };
        args.push(arg);
    }
    let changed = if args == original {
        node
    } else {
        let Some(changed) = rebuild(ctx, node, &args)? else {
            return Ok(None);
        };
        changed
    };
    memo.insert(node, changed);
    Ok(Some(changed))
}
