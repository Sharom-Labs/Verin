//! Opt-in exploration after the cheap fixed-point passes.
//!
//! E-nodes are concrete, canonical Verin expressions. Union-find records
//! their e-classes; rebuilding parents transports those equivalences through
//! congruence using the engine's own canonical constructors. We materialize
//! representatives incrementally rather than expanding a Cartesian product.
//! The portfolio instead keeps small beams of *whole* representatives, in
//! deterministic round-robin order.

use std::{ops::Range, time::Duration};

use verin_kernel::{
    BuiltinFunction, Ctx, Error, ErrorKind, EvidenceLevel, Expr, FunctionId, IdMap, IdSet,
    NodeView, ReportStep,
};

mod witness;

use self::witness::{Reason, Witness};
use super::{Engine, enters};
use crate::methods::{
    METHODS, method_index, osr,
    search::{Move, argument_head},
};
use crate::options::Strategy;
use crate::report::SimplifyStep;

const WIDTH: usize = 3;
// A layer can expose a rewrite in its parent without improving the root yet.
// Allow that lookahead, but do not keep growing equivalent representatives
// when the extraction cost has stopped decreasing.
const STALLED_ROUNDS: usize = 2;

#[derive(Default)]
struct Checks {
    visits: usize,
    proposals: IdMap<(Expr, usize), Expr>,
    replacements: IdMap<(Expr, Expr, Expr), Option<Expr>>,
}

impl Checks {
    fn visit(&mut self, engine: &mut Engine<'_, '_, '_>) -> Result<bool, Error> {
        self.visits = (self.visits + 1) % 32;
        if self.visits == 1 {
            engine.tools.ctx.check()?;
            return Ok(engine.room());
        }
        Ok(true)
    }
}

struct Node<'w> {
    expr: Expr,
    function: Option<FunctionId>,
    arguments: &'w [Expr],
    children: Range<usize>,
    circular: bool,
    hyperbolic: bool,
    shape: osr::Shape,
    parent: usize,
    /// A class root is its implicit first member. Singleton classes need
    /// no allocation and have nothing to transport to a parent.
    members: Vec<usize>,
}

#[derive(Default)]
struct Graph<'w> {
    ids: IdMap<Expr, usize>,
    nodes: Vec<Node<'w>>,
    children: Vec<usize>,
    transported: IdSet<(usize, usize, usize)>,
    cycle_stack: Vec<usize>,
    cycle_seen: Vec<usize>,
    cycle_generation: usize,
    witness: Option<Witness>,
}

impl<'w> Graph<'w> {
    fn add(&mut self, engine: &mut Engine<'_, 'w, '_>, expr: Expr) -> Result<Option<usize>, Error> {
        if let Some(&id) = self.ids.get(&expr) {
            return Ok(Some(id));
        }
        let ctx = engine.tools.ctx;
        let view = ctx.view(expr)?;
        let shape = osr::Shape::of(view);
        let (function, arguments) = match view {
            NodeView::Call {
                function,
                arguments,
            } if enters(ctx, function) => (Some(function), arguments),
            NodeView::Apply { arguments, .. } => (None, arguments),
            _ => (None, &[][..]),
        };
        let mut hyperbolic =
            function.is_some_and(|f| Some(f) == engine.tools.sinh || Some(f) == engine.tools.cosh);
        let mut circular = function.is_some_and(|head| {
            head == BuiltinFunction::Sin.id()
                || head == BuiltinFunction::Cos.id()
                || head == BuiltinFunction::Tan.id()
        });
        // Contiguous child ranges avoid a heap allocation for every unary
        // or binary node. Reserve this node's range before adding children.
        let start = self.children.len();
        let end = start + arguments.len();
        if end != start {
            self.children.resize(end, 0);
        }
        for (offset, &child) in arguments.iter().enumerate() {
            let Some(id) = self.add(engine, child)? else {
                return Ok(None);
            };
            self.children[start + offset] = id;
            circular |= self.nodes[id].circular;
            hyperbolic |= self.nodes[id].hyperbolic;
        }
        if !engine.room() {
            return Ok(None);
        }
        let id = self.nodes.len();
        self.ids.insert(expr, id);
        self.nodes.push(Node {
            expr,
            function,
            arguments,
            children: start..end,
            circular,
            hyperbolic,
            shape,
            parent: id,
            members: Vec::new(),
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
    fn would_unroll(&mut self, parent: usize, replacement: usize) -> bool {
        let target = self.class(parent);
        self.cycle_stack.clear();
        self.cycle_stack.push(replacement);
        self.cycle_seen.resize(self.nodes.len(), 0);
        self.cycle_generation = self.cycle_generation.wrapping_add(1);
        if self.cycle_generation == 0 {
            self.cycle_seen.fill(0);
            self.cycle_generation = 1;
        }
        while let Some(id) = self.cycle_stack.pop() {
            if self.cycle_seen[id] == self.cycle_generation {
                continue;
            }
            self.cycle_seen[id] = self.cycle_generation;
            if self.class(id) == target {
                return true;
            }
            self.cycle_stack
                .extend_from_slice(&self.children[self.nodes[id].children.clone()]);
        }
        false
    }

    fn member(&self, class: usize, index: usize) -> usize {
        if index == 0 {
            class
        } else {
            self.nodes[class].members[index - 1]
        }
    }

    fn union(&mut self, left: usize, right: usize, reason: Reason) -> bool {
        let (mut a, mut b) = (self.class(left), self.class(right));
        if a == b {
            return false;
        }
        if self.nodes[a].members.len() < self.nodes[b].members.len() {
            std::mem::swap(&mut a, &mut b);
        }
        if let Some(witness) = &mut self.witness {
            witness.join(left, right, reason);
        }
        self.nodes[b].parent = a;
        let members = std::mem::take(&mut self.nodes[b].members);
        self.nodes[a].members.push(b);
        self.nodes[a].members.extend(members);
        true
    }
}

/// Fix the congruence frontier after this round's local proposals. Newly
/// rebuilt parents enter this snapshot in the next round. Without a
/// snapshot, traversing in topological order can materialize combinations
/// across several levels before a progress test.
#[derive(Default)]
struct Congruence {
    classes: Vec<usize>,
    ranges: Vec<Range<usize>>,
    members: Vec<usize>,
    ranked: Vec<(u64, usize)>,
}

impl Congruence {
    fn capture(
        &mut self,
        graph: &Graph<'_>,
        engine: &mut Engine<'_, '_, '_>,
        limits: &mut Checks,
    ) -> Result<bool, Error> {
        self.classes.clear();
        self.ranges.clear();
        self.members.clear();
        let default_cost = engine.tools.measure.is_default();
        for (id, node) in graph.nodes.iter().enumerate() {
            if !limits.visit(engine)? {
                return Ok(false);
            }
            self.classes.push(graph.class(id));
            let start = self.members.len();
            if !node.members.is_empty() {
                if default_cost && node.members.len() >= WIDTH {
                    self.ranked.clear();
                    for member in std::iter::once(id).chain(node.members.iter().copied()) {
                        if !limits.visit(engine)? {
                            return Ok(false);
                        }
                        let cost = engine.tools.size(graph.nodes[member].expr)?;
                        self.ranked.push((cost, member));
                    }
                    self.ranked.sort_unstable();
                    // Keep different outer forms for lookahead (e.g. an
                    // expanded sum as well as a cheaper factored product).
                    // Equalities remain in the graph; only parent rebuilding
                    // avoids repeating the same shape with many variants.
                    for &(_, member) in &self.ranked {
                        let alternative = &graph.nodes[member];
                        if self.members[start..].iter().any(|&i| {
                            let previous = &graph.nodes[i];
                            previous.function == alternative.function
                                && previous.shape == alternative.shape
                                && previous.arguments.len() == alternative.arguments.len()
                        }) {
                            continue;
                        }
                        self.members.push(member);
                        if self.members.len() - start == WIDTH {
                            break;
                        }
                    }
                } else {
                    self.members.push(id);
                    self.members.extend_from_slice(&node.members);
                }
            }
            self.ranges.push(start..self.members.len());
        }
        Ok(true)
    }

    fn alternatives(&self, child: usize) -> &[usize] {
        &self.members[self.ranges[self.classes[child]].clone()]
    }
}

/// An unguarded unary call on an exact literal. The normal graph still
/// gets to explore this seed.
fn closed_literal_call(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    let NodeView::Call {
        arguments: [argument],
        ..
    } = ctx.view(e)?
    else {
        return Ok(false);
    };
    crate::rewrite::is_number(ctx, *argument)
}

/// A recovered principal root already exposes its affine factors under
/// magnitude. Re-expanding the old radicand is not needed to simplify them.
fn recovered_magnitude(ctx: &Ctx<'_>, input: Expr, result: Expr) -> Result<bool, Error> {
    Ok(
        matches!(ctx.view(result)?, NodeView::Call { function, arguments: [_] }
        if function == BuiltinFunction::Magnitude.id())
            && matches!(ctx.view(input)?, NodeView::Call { function, arguments: [_, exponent] }
            if function == BuiltinFunction::Power.id()
                && matches!(ctx.view(*exponent)?, NodeView::Rational(q)
                    if q.numerator().to_i64() == Some(1) && q.denominator().to_i64() == Some(2))),
    )
}

impl<'w> Engine<'_, 'w, '_> {
    pub(super) fn explore(
        &mut self,
        input: Expr,
        baseline: Expr,
        strategy: Strategy,
    ) -> Result<Expr, Error> {
        let cost = self.tools.size(baseline)?;
        if cost == 0 || self.methods.is_empty() || !self.room() {
            return Ok(baseline);
        }
        if cost >= 8 && self.method_mask & (1 << method_index("radicals.denest")) != 0 {
            let ctx = self.tools.ctx;
            let duration = self
                .remaining()
                .unwrap_or(Duration::from_millis(750))
                .min(Duration::from_millis(750));
            let compact = ctx.with_time_budget(duration, |probe| -> Result<_, Error> {
                let Some(candidate) =
                    crate::methods::radicals::compact::propose(probe, baseline, cost)?
                else {
                    return Ok(None);
                };
                if self.tools.size(candidate)? < cost
                    && verin_checking::exact_simplification(probe, baseline, candidate)?
                {
                    Ok(Some(candidate))
                } else {
                    Ok(None)
                }
            });
            ctx.check()?;
            if let Ok(Some(candidate)) = compact {
                self.accepted = candidate;
                self.record_winner("radicals.compact", baseline, candidate, Vec::new());
                return Ok(candidate);
            }
        }
        if cost >= 8
            && self.tools.measure.is_default()
            && self.method_mask & (1 << method_index("radicals.denest")) != 0
        {
            let ctx = self.tools.ctx;
            let alternatives = crate::methods::radicals::grouped_fractions(ctx, baseline)?;
            let mut best = None;
            if !alternatives.is_empty() {
                let old = cost.saturating_add(large_fraction_cost(ctx, baseline)?);
                for candidate in alternatives {
                    let size = self
                        .tools
                        .size(candidate)?
                        .saturating_add(large_fraction_cost(ctx, candidate)?);
                    if size < old && best.is_none_or(|(prev, _)| size < prev) {
                        best = Some((size, candidate));
                    }
                }
            }
            if let Some((_, candidate)) = best
                && self.check_candidate(baseline, candidate)?
            {
                self.accepted = candidate;
                self.record_winner(
                    "radicals.grouped_coefficients",
                    baseline,
                    candidate,
                    Vec::new(),
                );
                return Ok(candidate);
            }
        }
        if matches!(cost, 2 | 3)
            && crate::methods::search::inert_powers(self.tools.ctx, input, baseline)?
        {
            self.room();
            return Ok(baseline);
        }
        if self.tools.measure.is_default()
            && ((input != baseline
                && cost == 1
                && super::stop::at_declared_scalar_floor(self.tools.ctx, baseline)?)
                || (cost <= 3
                    && super::stop::at_extraction_floor(self.tools.ctx, input, baseline, cost)?)
                || (input != baseline
                    && super::stop::at_read_once_floor(self.tools.ctx, input, baseline, cost)?))
        {
            self.room();
            return Ok(baseline);
        }
        if strategy == Strategy::Search
            && cost == 3
            && self.tools.measure.is_default()
            && matches!(self.methods, [method] if METHODS[*method].name == "trig.fu")
            && super::stop::at_fu_wave_floor(self.tools.ctx, input, baseline)?
        {
            self.room();
            return Ok(baseline);
        }
        if (strategy == Strategy::Portfolio || input == baseline)
            && cost <= 8
            && self.tools.measure.is_default()
            && matches!(self.methods, [method] if METHODS[*method].name == "trig.fu")
            && !may_have_circular_wave(self.tools.ctx, baseline, &mut 16)?
        {
            self.room();
            return Ok(baseline);
        }
        if (strategy == Strategy::Portfolio || input == baseline)
            && children(self.tools.ctx, baseline)?.is_empty()
        {
            return Ok(baseline);
        }
        let mut moves = Vec::new();
        let mut mask = self.tools.special.selected(self.method_mask);
        while mask != 0 {
            let method = mask.trailing_zeros() as usize;
            mask &= mask - 1;
            Move::for_method(&METHODS[method], &mut moves);
        }
        if moves.is_empty() {
            return Ok(baseline);
        }
        match strategy {
            Strategy::Search => {
                // Reuse the incumbent as the seed after an outsized contraction.
                // For a closed, one-operation result the same rule is useful
                // sooner: there is no remaining symbolic context to simplify.
                // This is a search choice, not an optimality proof. Keep both
                // representatives with a custom cost. A compact guarded
                // result is opaque to search; don't reconstruct numerous
                // unguarded alternatives solely from a much larger source.
                let seed = if input != baseline && self.tools.measure.is_default() {
                    let original_cost = self.tools.size(input)?;
                    if original_cost >= 128.max(cost.saturating_mul(8))
                        || (cost <= 8
                            && original_cost >= cost.saturating_mul(6)
                            && matches!(self.tools.ctx.view(baseline)?, NodeView::Guarded { .. }))
                        || (original_cost >= cost.saturating_mul(2)
                            && recovered_magnitude(self.tools.ctx, input, baseline)?)
                        || (cost == 1
                            && original_cost >= 6
                            && closed_literal_call(self.tools.ctx, baseline)?)
                    {
                        baseline
                    } else {
                        input
                    }
                } else {
                    input
                };
                self.saturate(seed, baseline, &moves)
            }
            Strategy::Portfolio => self.portfolio(baseline, &moves),
            Strategy::Passes => unreachable!(),
        }
    }

    /// On an operation-count tie, prefer one radical to two. Do this after
    /// search, so factoring or Euler recognition still sees the original
    /// coefficients rather than a new algebraic atom.
    pub(super) fn finish_root_quotient(&mut self, input: Expr) -> Result<Expr, Error> {
        if !self.tools.measure.is_default()
            || self.method_mask & (1 << method_index("powers.combine")) == 0
        {
            return Ok(input);
        }
        let ctx = self.tools.ctx;
        let NodeView::Call {
            function,
            arguments,
        } = ctx.view(input)?
        else {
            return Ok(input);
        };
        if function != BuiltinFunction::Multiply.id() {
            return Ok(input);
        }
        if let Some(output) = verin_checking::checkers::square_root_quotient(ctx, arguments)?
            && output != input
            && self.tools.size(output)? <= self.tools.size(input)?
            && self.room()
            && self.check_candidate(input, output)?
        {
            self.accepted = output;
            self.record_winner("powers.root_quotient", input, output, Vec::new());
            return Ok(output);
        }
        Ok(input)
    }

    fn saturate(&mut self, input: Expr, baseline: Expr, moves: &[Move]) -> Result<Expr, Error> {
        let ctx = self.tools.ctx;
        let needs_base = moves.iter().copied().any(Move::needs_argument_head);
        let packs = osr::Packs::new(
            self.method_mask & ((1 << method_index("trig")) | (1 << method_index("trig.matching")))
                != 0,
            self.method_mask & (1 << method_index("rational")) != 0,
        );
        let mut graph = Graph {
            witness: (self.keep_steps || self.diagnostic).then(Witness::default),
            ..Graph::default()
        };
        let mut limits = Checks::default();
        let mut best = baseline;
        let Some(root) = graph.add(self, baseline)? else {
            return Ok(best);
        };
        let mut seed_checked = input == baseline;
        if input != baseline {
            let Some(seed) = graph.add(self, input)? else {
                return Ok(best);
            };
            // Seed the graph with the equivalence already established by
            // the passes. This is not new evidence; any new result must
            // still pass the independent check against the pass result.
            graph.union(root, seed, Reason::Existing);
        }
        let start = self.report.trace.len();
        let mut seen = IdSet::default();
        let mut cursor = 0;
        let mut stalled = 0;
        // Finish the native circular-expansion frontier before attempting
        // the overlapping external trig pack. A native winner that reaches
        // the floor or exhausts the budget pays no extra proof work.
        let mut external_trig_active =
            self.method_mask & ((1 << method_index("trig")) | (1 << method_index("trig.fu"))) == 0;
        let mut pending = Vec::new();
        let mut congruence = Congruence::default();
        let mut lifted = Vec::new();
        'round: loop {
            let previous = best;
            let mut changed = false;
            // Deferred rules may add nodes, but the local rule scan is
            // over the representatives present at the start of the round.
            let end = graph.nodes.len();
            let fallback = external_trig_active && !pending.is_empty();
            if fallback {
                for (id, rules) in pending.drain(..) {
                    let Some(joined) = self.saturate_external(
                        &mut graph,
                        (root, id),
                        rules,
                        (&mut limits, &mut seen),
                        (baseline, &mut best),
                    )?
                    else {
                        break 'round;
                    };
                    changed |= joined;
                }
            }
            // The native frontier already spent its no-progress rounds.
            // Leave its cursor in place in case a deferred proposal wins.
            let from = if fallback { end } else { cursor };
            for id in from..end {
                if !limits.visit(self)? {
                    break 'round;
                }
                let node = &graph.nodes[id];
                let expr = node.expr;
                let Some(function) = node.function else {
                    continue;
                };
                let arguments = node.arguments;
                if arguments.is_empty() {
                    continue;
                }
                let circular = node.circular;
                let waves = circular || node.hyperbolic;
                let kids = &graph.children[node.children.clone()];
                let first = graph.nodes[kids[0]].function;
                let base = (needs_base
                    && (function == BuiltinFunction::Log.id()
                        || function == BuiltinFunction::Power.id()))
                .then_some(first)
                .flatten();
                let [binary_sum, binary_product] = if function == BuiltinFunction::Multiply.id()
                    && let [a, b] = kids
                {
                    let has_sum = [*a, *b].into_iter().any(|i| {
                        graph.nodes[i].function == Some(BuiltinFunction::Add.id())
                            && graph.nodes[i].arguments.len() == 2
                    });
                    [has_sum, true]
                } else {
                    [false, false]
                };
                let special = self.tools.special;
                let mut applicable = moves
                    .iter()
                    .copied()
                    .filter(|rule| {
                        rule.search_shape(circular, waves, binary_sum, binary_product)
                            && rule.applies(function, base, special.kronecker, special.bessel)
                    })
                    .peekable();
                let mut external = match kids {
                    [a] => packs.moves(function, graph.nodes[*a].shape, None, circular),
                    [a, b] => packs.moves(
                        function,
                        graph.nodes[*a].shape,
                        Some(graph.nodes[*b].shape),
                        circular,
                    ),
                    _ => Default::default(),
                };
                if !external_trig_active && !external[0].is_empty() {
                    pending.push((
                        id,
                        [std::mem::take(&mut external[0]), osr::Candidates::default()],
                    ));
                }
                if external.iter().any(|rules| !rules.is_empty()) {
                    let Some(joined) = self.saturate_external(
                        &mut graph,
                        (root, id),
                        external,
                        (&mut limits, &mut seen),
                        (baseline, &mut best),
                    )?
                    else {
                        break 'round;
                    };
                    changed |= joined;
                }
                if applicable.peek().is_none() || self.may_be_infinite(expr)? {
                    continue;
                }
                for rule in applicable {
                    if !limits.visit(self)? {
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
                    if !self.check_candidate(expr, output)? {
                        continue;
                    }
                    let Some(other) = graph.add(self, output)? else {
                        break 'round;
                    };
                    changed |= graph.union(id, other, Reason::Existing);
                    if graph.class(id) == graph.class(root) && seen.insert(output) {
                        if !seed_checked && expr == input {
                            seed_checked = true;
                            self.check_candidate(input, baseline)?;
                        }
                        best = self
                            .compete(Strategy::Search, rule.name(), baseline, best, output)?
                            .0;
                        if self.tools.size(best)? == 0 {
                            break 'round;
                        }
                    }
                }
            }
            if !fallback {
                cursor = end;
            }
            if !congruence.capture(&graph, self, &mut limits)? {
                break;
            }
            // Carry one rebuilt form along each concrete path this round.
            // A local change under several wrappers can then reach the root
            // without repeatedly interleaving their growing e-classes.
            lifted.clear();
            lifted.resize(end, None);
            for id in 0..end {
                if !limits.visit(self)? {
                    break 'round;
                }
                for pos in graph.nodes[id].children.clone() {
                    let child = graph.children[pos];
                    for other in congruence
                        .alternatives(child)
                        .iter()
                        .copied()
                        .chain(lifted[child])
                    {
                        if !limits.visit(self)? {
                            break 'round;
                        }
                        if other == child
                            || !graph.transported.insert((id, pos, other))
                            || graph.would_unroll(id, other)
                        {
                            continue;
                        }
                        if !self.room() {
                            break 'round;
                        }
                        let expr = graph.nodes[id].expr;
                        let mut args = graph.nodes[id].arguments.to_vec();
                        args[pos - graph.nodes[id].children.start] = graph.nodes[other].expr;
                        if let Some(rebuilt) =
                            self.rebuild_candidate(|bounded| rebuild(bounded, expr, &args))?
                        {
                            if self.equality.in_arithmetic_context(ctx, expr, rebuilt)? {
                                self.equality.join_exact(expr, rebuilt);
                                if !seed_checked && expr == input {
                                    seed_checked = true;
                                    self.check_candidate(input, baseline)?;
                                }
                            }
                            let Some(new) = graph.add(self, rebuilt)? else {
                                break 'round;
                            };
                            changed |= graph.union(id, new, Reason::Congruence(child, other));
                            if new != id && lifted[id].is_none() {
                                lifted[id] = Some(new);
                            }
                            if graph.class(id) == graph.class(root) && seen.insert(rebuilt) {
                                best = self
                                    .compete(
                                        Strategy::Search,
                                        "congruence",
                                        baseline,
                                        best,
                                        rebuilt,
                                    )?
                                    .0;
                                if self.tools.size(best)? == 0 {
                                    break 'round;
                                }
                            }
                        }
                    }
                }
            }
            let class = graph.class(root);
            for member in 0..=graph.nodes[class].members.len() {
                let expr = graph.nodes[graph.member(class, member)].expr;
                if expr != baseline && expr != input && seen.insert(expr) {
                    best = self
                        .compete(Strategy::Search, "e-graph", baseline, best, expr)?
                        .0;
                    if self.tools.size(best)? == 0 {
                        break 'round;
                    }
                }
            }
            stalled = if best == previous { stalled + 1 } else { 0 };
            if !self.room() || self.tools.size(best)? == 0 {
                break;
            }
            if stalled == STALLED_ROUNDS || (!changed && cursor == graph.nodes.len()) {
                if external_trig_active || pending.is_empty() {
                    break;
                }
                external_trig_active = true;
                // Admit the deferred moves without granting a second full
                // stall window on the graph already grown by the native rules.
                stalled = STALLED_ROUNDS - 1;
            }
        }
        self.mark_winner(start, best);
        let theorems = if let Some(witness) = &graph.witness
            && baseline != best
        {
            witness.citations(ctx, root, graph.ids[&best])?
        } else {
            Vec::new()
        };
        if self.diagnostic
            && !theorems.is_empty()
            && let Some(step) = self.report.trace[start..].iter_mut().find(|s| s.accepted)
        {
            step.rule = theorems
                .iter()
                .map(|t| t.0.as_ref())
                .collect::<Vec<_>>()
                .join(", ");
        }
        self.record_winner("search", baseline, best, theorems);
        self.room();
        Ok(best)
    }

    // Returns None when the search must stop, including when a candidate
    // attains the extraction floor of zero.
    fn saturate_external(
        &mut self,
        graph: &mut Graph<'w>,
        (root, id): (usize, usize),
        rules: [osr::Candidates; 2],
        (limits, seen): (&mut Checks, &mut IdSet<Expr>),
        (baseline, best): (Expr, &mut Expr),
    ) -> Result<Option<bool>, Error> {
        let ctx = self.tools.ctx;
        let expr = graph.nodes[id].expr;
        if self.may_be_infinite(expr)? {
            return Ok(Some(false));
        }
        let arguments = graph.nodes[id].arguments;
        let mut changed = false;
        for rule in rules.into_iter().flatten() {
            let Some(bindings) = rule.bindings(ctx, arguments)? else {
                continue;
            };
            if !limits.visit(self)? {
                return Ok(None);
            }
            let Some((output, citation)) = self.propose_external(rule, expr, &bindings)? else {
                continue;
            };
            if graph
                .ids
                .get(&output)
                .is_some_and(|&other| graph.class(other) == graph.class(id))
                || !self.check_external(expr, output)?
            {
                continue;
            }
            let Some(other) = graph.add(self, output)? else {
                return Ok(None);
            };
            changed |= graph.union(id, other, Reason::External(citation));
            if graph.class(id) == graph.class(root) && seen.insert(output) {
                *best = self
                    .compete(Strategy::Search, citation, baseline, *best, output)?
                    .0;
                if self.tools.size(*best)? == 0 {
                    return Ok(None);
                }
            }
        }
        Ok(Some(changed))
    }

    fn portfolio(&mut self, baseline: Expr, moves: &[Move]) -> Result<Expr, Error> {
        let mut best = baseline;
        let start = self.report.trace.len();
        let mut limits = Checks::default();
        loop {
            let old_best = best;
            let mut forward = Beam::new(best);
            let mut reverse: Option<Beam> = None;
            let mut stalled = 0;
            while (forward.has_next() || reverse.as_ref().is_some_and(Beam::has_next))
                && self.room()
            {
                let previous = best;
                best = self.beam_step(
                    &mut forward,
                    moves.iter().copied().enumerate(),
                    "forward",
                    baseline,
                    best,
                    &mut limits,
                )?;
                // On the shared seed, the other order cannot help if
                // every proposal was either identical or checked and too
                // large. A failed check is different: a later move may
                // have supplied an exact fact that makes it admissible.
                if reverse.is_none() && !self.diagnostic && !forward.order_sensitive {
                    break;
                }
                if self.tools.size(best)? == 0 {
                    break;
                }
                best = self.beam_step(
                    reverse.get_or_insert_with(|| Beam::new(old_best)),
                    moves.iter().copied().enumerate().rev(),
                    "reverse",
                    baseline,
                    best,
                    &mut limits,
                )?;
                stalled = if best == previous { stalled + 1 } else { 0 };
                if stalled == STALLED_ROUNDS || self.tools.size(best)? == 0 {
                    break;
                }
            }
            if best == old_best || self.report.budget_exhausted || self.tools.size(best)? == 0 {
                break;
            }
        }
        self.mark_winner(start, best);
        self.record_winner("portfolio", baseline, best, Vec::new());
        Ok(best)
    }

    fn beam_step(
        &mut self,
        beam: &mut Beam,
        rules: impl Iterator<Item = (usize, Move)> + Clone,
        label: &str,
        baseline: Expr,
        mut best: Expr,
        limits: &mut Checks,
    ) -> Result<Expr, Error> {
        let ctx = self.tools.ctx;
        let needs_base = rules.clone().any(|(_, rule)| rule.needs_argument_head());
        let mut next: [Option<(u64, Expr)>; WIDTH] = [None; WIDTH];
        let mut seen = IdSet::default();
        let mut pending = Vec::new();
        for top in std::mem::take(&mut beam.next).into_iter().flatten() {
            // Visit calls in preorder without accumulating a second copy of
            // the traversal. Check the local budget even between calls (e.g.
            // while walking a wide layer of atoms).
            seen.clear();
            pending.clear();
            pending.push(top);
            'parts: while let Some(part) = pending.pop() {
                if !limits.visit(self)? {
                    break;
                }
                let (function, arguments) = match ctx.view(part)? {
                    NodeView::Call {
                        function,
                        arguments,
                    } if enters(ctx, function) && seen.insert(part) => {
                        pending.extend(arguments.iter().rev().copied());
                        (function, arguments)
                    }
                    NodeView::Apply { arguments, .. } if seen.insert(part) => {
                        pending.extend(arguments.iter().rev().copied());
                        continue;
                    }
                    _ => continue,
                };
                let base = if needs_base {
                    argument_head(ctx, function, arguments)?
                } else {
                    None
                };
                let special = self.tools.special;
                let mut applicable = rules
                    .clone()
                    .filter(|(_, rule)| {
                        rule.applies(function, base, special.kronecker, special.bessel)
                    })
                    .peekable();
                if applicable.peek().is_none() || self.may_be_infinite(part)? {
                    continue;
                }
                for (index, rule) in applicable {
                    if !limits.visit(self)? {
                        break 'parts;
                    }
                    let out = if let Some(&known) = limits.proposals.get(&(part, index)) {
                        known
                    } else {
                        let Some(out) = self.propose(rule, part)? else {
                            continue;
                        };
                        limits.proposals.insert((part, index), out);
                        out
                    };
                    if !self.check_candidate(part, out)? {
                        beam.order_sensitive = true;
                        continue;
                    }
                    let candidate = if top == part {
                        Some(out)
                    } else if let Some(&known) = limits.replacements.get(&(top, part, out)) {
                        known
                    } else {
                        let rebuilt = self.rebuild_candidate(|bounded| {
                            replace(bounded, top, part, out, &mut IdMap::default())
                        })?;
                        limits.replacements.insert((top, part, out), rebuilt);
                        rebuilt
                    };
                    let Some(candidate) = candidate else {
                        continue;
                    };
                    if candidate == beam.seed || !beam.seen.insert(candidate) {
                        continue;
                    }
                    if !self.room() {
                        break 'parts;
                    }
                    let (winner, checked) =
                        self.compete(Strategy::Portfolio, label, baseline, best, candidate)?;
                    best = winner;
                    let ceiling = self.tools.size(best)?;
                    if ceiling == 0 {
                        return Ok(best);
                    }
                    let cost = self.tools.size(candidate)?;
                    let fits = cost <= ceiling.saturating_add(ceiling / 5);
                    if !checked || fits {
                        beam.order_sensitive = true;
                    }
                    if checked && fits {
                        // Insert after ties (first seen wins). No discarded
                        // entry can become eligible when the ceiling falls:
                        // every retained entry is at least as cheap.
                        if let Some(i) = next
                            .iter()
                            .position(|slot| slot.is_none_or(|(old, _)| cost < old))
                        {
                            next[i..].rotate_right(1);
                            next[i] = Some((cost, candidate));
                        }
                    }
                }
            }
        }
        let ceiling = self.tools.size(best)?;
        beam.next = next.map(|slot| {
            slot.filter(|&(cost, _)| cost <= ceiling.saturating_add(ceiling / 5))
                .map(|(_, expr)| expr)
        });
        Ok(best)
    }

    fn rebuild_candidate(
        &mut self,
        rebuild: impl FnOnce(&Ctx<'_>) -> Result<Option<Expr>, Error>,
    ) -> Result<Option<Expr>, Error> {
        let ctx = self.tools.ctx;
        if let Some(remaining) = self.remaining() {
            // Canonical parent constructors can do real work as well as
            // the local rules and checker. A deadline inside reconstruction
            // discards the speculative form, not an earlier incumbent.
            let attempt = ctx.with_time_budget(remaining, |bounded| {
                let result = rebuild(bounded)?;
                bounded.check()?;
                Ok(result)
            });
            Ok(self.completed(attempt)?.flatten())
        } else {
            rebuild(ctx)
        }
    }

    fn propose(&mut self, rule: Move, input: Expr) -> Result<Option<Expr>, Error> {
        let ctx = self.tools.ctx;
        if !self.room() {
            return Ok(None);
        }
        let remaining = self.remaining();
        let attempt = match remaining {
            Some(remaining) => ctx.with_time_budget(remaining, |bounded| {
                let mut tools = self.tools.with_context(bounded);
                tools.exploring = true;
                std::mem::swap(&mut tools.measure, &mut self.tools.measure);
                let proposal = rule.run(&mut tools, input);
                std::mem::swap(&mut tools.measure, &mut self.tools.measure);
                bounded.check()?;
                proposal
            }),
            None => {
                self.tools.exploring = true;
                let proposal = rule.run(&mut self.tools, input);
                self.tools.exploring = false;
                ctx.check()?;
                proposal
            }
        };
        let attempt = match attempt {
            Err(e) if matches!(e.kind, ErrorKind::Undefined { .. }) => return Ok(None),
            other => other,
        };
        let Some(output) = self.completed(attempt)? else {
            return Ok(None);
        };
        Ok((input != output).then_some(output))
    }

    fn propose_external(
        &mut self,
        rule: &osr::Move,
        input: Expr,
        bindings: &osr::Bindings,
    ) -> Result<Option<(Expr, &'static str)>, Error> {
        if !self.room() {
            return Ok(None);
        }
        let ctx = self.tools.ctx;
        let proposal = |ctx: &Ctx<'_>| {
            let out = rule.propose(ctx, input, bindings);
            ctx.check()?;
            out
        };
        let attempt = if let Some(remaining) = self.remaining() {
            ctx.with_time_budget(remaining, proposal)
        } else {
            proposal(ctx)
        };
        match attempt {
            Err(e) if matches!(e.kind, ErrorKind::Undefined { .. }) => Ok(None),
            other => Ok(self.completed(other)?.flatten()),
        }
    }

    fn check_candidate(&mut self, input: Expr, output: Expr) -> Result<bool, Error> {
        if input == output {
            return Ok(true);
        }
        if !self.room() {
            return Ok(false);
        }
        let ctx = self.tools.ctx;
        let remaining = self.remaining();
        let mut check = |bounded: &Ctx<'_>| {
            // Fall back to the full independent exact-first checker when
            // no domain-preserving child proof fits this particular pair.
            let verdict = if self
                .equality
                .in_arithmetic_context(bounded, input, output)?
            {
                EvidenceLevel::VerinProved
            } else {
                self.equality.check(bounded, input, output)?
            };
            bounded.check()?;
            Ok(verdict)
        };
        let attempt = match remaining {
            Some(remaining) => ctx.with_time_budget(remaining, check),
            None => check(ctx),
        };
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
        Ok(verdict <= EvidenceLevel::VerinProved
            || (verdict == EvidenceLevel::NumericallyChecked && guards(input)? == guards(output)?))
    }

    fn check_external(&mut self, input: Expr, output: Expr) -> Result<bool, Error> {
        if !self.room() {
            return Ok(false);
        }
        let ctx = self.tools.ctx;
        let guards = |expr| {
            Ok::<_, Error>(match ctx.view(expr)? {
                NodeView::Guarded { conditions, .. } => conditions,
                _ => &[][..],
            })
        };
        if guards(input)? != guards(output)? {
            return Ok(false);
        }
        let prove = |bounded: &Ctx<'_>| {
            let exact = self
                .equality
                .in_arithmetic_context(bounded, input, output)?
                || verin_checking::exact_simplification(bounded, input, output)?;
            bounded.check()?;
            Ok(exact)
        };
        let attempt = match self.remaining() {
            Some(remaining) => ctx.with_time_budget(remaining, prove),
            None => prove(ctx),
        };
        if self.completed(attempt)? == Some(true) {
            self.equality.join_exact(input, output);
            Ok(true)
        } else {
            Ok(false)
        }
    }

    fn compete(
        &mut self,
        strategy: Strategy,
        rule: &str,
        baseline: Expr,
        best: Expr,
        candidate: Expr,
    ) -> Result<(Expr, bool), Error> {
        if candidate == baseline || candidate == best {
            return Ok((best, true));
        }
        let ctx = self.tools.ctx;
        let started = self.diagnostic.then(|| ctx.run().clock().elapsed());
        let cost = self.tools.size(candidate)?;
        let improves = cost < self.tools.size(best)?;
        // Search already admitted this representative to the graph. It
        // remains available for exploration, but checking it against the
        // whole baseline is only needed before publishing a better result.
        // Portfolio also needs the verdict to decide who enters its beam.
        let checked = (improves || strategy == Strategy::Portfolio)
            && self.check_candidate(baseline, candidate)?;
        let wins = checked && improves;
        if wins {
            self.accepted = candidate;
        }
        if let Some(started) = started {
            let elapsed = ctx.run().clock().elapsed().saturating_sub(started);
            self.report.trace.push(ReportStep {
                method: match strategy {
                    Strategy::Search => "search",
                    Strategy::Portfolio => "portfolio",
                    Strategy::Passes => unreachable!(),
                }
                .to_owned(),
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

    fn record_winner(
        &mut self,
        method: &'static str,
        baseline: Expr,
        winner: Expr,
        theorems: Vec<verin_kernel::RuleTheorem>,
    ) {
        if self.keep_steps && baseline != winner {
            self.report.steps.push(SimplifyStep {
                method: method.into(),
                subject: baseline,
                output: winner,
                theorems,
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

/// An exact rational with a wide denominator hides a displayed quotient.
/// Charge its numerator/denominator structure only for the closed-field
/// layout comparison, leaving ordinary simplify cost and small calls alone.
fn large_fraction_cost(ctx: &Ctx<'_>, e: Expr) -> Result<u64, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Rational(q) if q.denominator().bit_length() > 64 => 2,
        NodeView::Call { arguments, .. } => {
            let mut size = 0;
            for &arg in arguments {
                size += large_fraction_cost(ctx, arg)?;
            }
            size
        }
        _ => 0,
    })
}

struct Beam {
    seed: Expr,
    order_sensitive: bool,
    // Same fixed width as the sorted candidates in a layer. The occupied
    // entries form a prefix: filtering removes only the expensive tail.
    next: [Option<Expr>; WIDTH],
    seen: IdSet<Expr>,
}

impl Beam {
    fn new(e: Expr) -> Self {
        let mut next = [None; WIDTH];
        next[0] = Some(e);
        Self {
            seed: e,
            order_sensitive: false,
            next,
            seen: IdSet::default(),
        }
    }

    fn has_next(&self) -> bool {
        self.next[0].is_some()
    }
}

/// Every local Fu move needs a circular wave in the expression it visits.
/// This shortcut is only an applicability test; if walking a deep tree
/// would be costly, decline the shortcut and run the full strategy.
pub(super) fn may_have_circular_wave(
    ctx: &Ctx<'_>,
    e: Expr,
    remaining: &mut usize,
) -> Result<bool, Error> {
    let Some(next) = remaining.checked_sub(1) else {
        return Ok(true);
    };
    *remaining = next;
    let args = match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if enters(ctx, function) => {
            let circular = [
                BuiltinFunction::Sin,
                BuiltinFunction::Cos,
                BuiltinFunction::Tan,
            ];
            if circular.iter().any(|b| b.id() == function) {
                return Ok(true);
            }
            arguments
        }
        NodeView::Apply { arguments, .. } => arguments,
        NodeView::Guarded { value, .. } => return may_have_circular_wave(ctx, value, remaining),
        _ => return Ok(false),
    };
    for &arg in args {
        if may_have_circular_wave(ctx, arg, remaining)? {
            return Ok(true);
        }
    }
    Ok(false)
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
    let mut args: Option<Vec<Expr>> = None;
    for (i, &arg) in original.iter().enumerate() {
        let Some(new_arg) = replace(ctx, arg, part, out, memo)? else {
            return Ok(None);
        };
        if let Some(args) = &mut args {
            args.push(new_arg);
        } else if new_arg != arg {
            let mut changed = Vec::with_capacity(original.len());
            changed.extend_from_slice(&original[..i]);
            changed.push(new_arg);
            args = Some(changed);
        }
    }
    let changed = if let Some(args) = args {
        let Some(changed) = rebuild(ctx, node, &args)? else {
            return Ok(None);
        };
        changed
    } else {
        node
    };
    memo.insert(node, changed);
    Ok(Some(changed))
}
