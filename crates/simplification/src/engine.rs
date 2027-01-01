//! The passes: bottom-up sweeps over the expression, each part rewritten
//! by the selected methods while one makes it strictly smaller, repeated
//! until a sweep no longer shrinks the whole. Deterministic: parts are
//! visited in argument order, methods in registry order, ties go to the
//! earlier method, and nothing depends on handle values or threads.

use std::time::Duration;

use verin_kernel::{
    BuiltinFunction, Ctx, Error, ErrorKind, EvidenceLevel, Expr, FactBits, IdMap, IncompleteLimit,
    NodeView, ReportStep, Value,
};

use crate::methods::{METHODS, Tools};
use crate::options::{Options, Strategy};
use crate::report::{Report, SimplifyStep};

/// Simplifies `e` and reports the steps.
pub fn simplify_with_report(
    ctx: &Ctx<'_>,
    e: Expr,
    options: &Options,
) -> Result<(Expr, Report), Error> {
    simplify_impl(ctx, e, options, None, false)
}

pub(crate) fn simplify_impl(
    ctx: &Ctx<'_>,
    e: Expr,
    options: &Options,
    invocation: Option<&[Value]>,
    diagnostic: bool,
) -> Result<(Expr, Report), Error> {
    // An unlimited plain call never exposes elapsed time. Do not read the
    // clock there; reports and operation-local time limits still use it.
    let resumable = invocation.is_some();
    let timed = !resumable || diagnostic || options.time_budget.is_some();
    let started = if timed {
        ctx.run().clock().elapsed()
    } else {
        Duration::ZERO
    };
    let elapsed = || {
        if timed {
            ctx.run().clock().elapsed().saturating_sub(started)
        } else {
            Duration::ZERO
        }
    };
    ctx.check()?;
    if let Some(limit) = local_limit(ctx, options.time_budget, options.memory_budget) {
        let mut report = Report::default();
        report.stop(limit);
        return Ok((e, report));
    }
    let e = verin_conditions::refine_guarded(ctx, ctx.force(e)?)?;
    let (value, guards) = match ctx.view(e)? {
        NodeView::Guarded { value, conditions } => (value, conditions),
        _ => (e, &[][..]),
    };
    if !matches!(
        ctx.view(value)?,
        NodeView::Call { .. } | NodeView::Apply { .. }
    ) && options.custom.is_empty()
    {
        return Ok((
            e,
            Report {
                elapsed: elapsed(),
                ..Report::default()
            },
        ));
    }
    // A small tree without a circular wave offers no Fu move, in either
    // phase. Leave explicitly budgeted, weighted and custom calls on the
    // regular path so their costs and stops retain the same meaning.
    if matches!(options.methods.as_slice(), [method] if METHODS[*method].name == "trig.fu")
        && options.custom.is_empty()
        && options.weights.is_empty()
        && options.cost_function.is_none()
        && options.time_budget.is_none()
        && options.memory_budget.is_none()
        && !search::may_have_circular_wave(ctx, value, &mut 16)?
    {
        ctx.check()?;
        return Ok((
            e,
            Report {
                elapsed: elapsed(),
                ..Report::default()
            },
        ));
    }
    let method_mask = options.methods.iter().fold(0, |mask, &i| mask | (1 << i));
    let mut engine = Engine {
        tools: Tools::new(ctx, method_mask),
        methods: &options.methods,
        method_mask,
        report: Report::default(),
        memo: IdMap::default(),
        infinite: IdMap::default(),
        equality: EqualityCache {
            exact: (options.strategy != Strategy::Passes).then(ExactClasses::default),
            ..Default::default()
        },
        started,
        diagnostic,
        keep_steps: !resumable || ctx.recording(),
        time_budget: options.time_budget,
        memory_budget: options.memory_budget,
        accepted: value,
    };
    if !options.weights.is_empty() {
        engine.tools.measure.set_weights(&options.weights);
    }
    if let Some(callback) = &options.cost_function {
        engine.tools.measure.set_callback(Some(callback.clone()));
    }
    let start = if resumable {
        match ctx.load_checkpoint()? {
            Some(Value::Expr(current)) => current,
            // Older sweep checkpoints also stored the former work counter.
            Some(Value::List(state)) => match state.as_slice() {
                [Value::Expr(current), Value::Integer(_)] => *current,
                _ => value,
            },
            _ => value,
        }
    } else {
        value
    };
    engine.accepted = start;
    let attempt = (|| {
        let mut current = engine.passes(start, resumable)?;
        while options.strategy != Strategy::Passes && !engine.report.budget_exhausted {
            let winner = engine.explore(value, current, options.strategy)?;
            if options.strategy != Strategy::Portfolio || winner == current {
                current = winner;
                break;
            }
            // A beam win can expose a cheap pass. Close under both phases before
            // declaring a fixed point, without resetting the caller's budget.
            current = engine.passes(winner, false)?;
        }
        if options.strategy != Strategy::Passes && !engine.report.budget_exhausted {
            current = engine.finish_root_quotient(current)?;
        }
        if !options.custom.is_empty() && !engine.report.budget_exhausted {
            ctx.check()?;
            current = engine.apply_custom(current, &options.custom, options.checked)?;
            if options.checked {
                engine.accepted = current;
            }
        }
        ctx.check()?;
        if current == value {
            Ok(e)
        } else if guards.is_empty() {
            Ok(current)
        } else {
            ctx.guarded(current, guards)
        }
    })();
    let result = attempt.map_err(|error| {
        let Some(arguments) = invocation else {
            return error;
        };
        if engine.accepted == value {
            return error;
        }
        verin_incomplete::publish_partial(ctx, error, |ctx, reason| {
            let best = ctx.guarded(engine.accepted, guards)?;
            let part = verin_incomplete::simplify(ctx, reason, best, arguments)?;
            Ok((part, part))
        })
    })?;
    engine.report.elapsed = elapsed();
    Ok((result, engine.report))
}

fn local_limit(
    ctx: &Ctx<'_>,
    remaining: Option<Duration>,
    memory: Option<u64>,
) -> Option<IncompleteLimit> {
    if remaining == Some(Duration::ZERO) {
        Some(IncompleteLimit::Time)
    } else if memory.is_some_and(|limit| ctx.run().engine_memory().current() > limit) {
        Some(IncompleteLimit::Memory)
    } else {
        None
    }
}

mod custom;
mod search;
mod stop;

struct Engine<'c, 'w, 'o> {
    tools: Tools<'c, 'w>,
    methods: &'o [usize],
    method_mask: u64,
    report: Report,
    /// Per sweep: each part's rewritten form, by (part, root).
    memo: IdMap<(Expr, bool), Expr>,
    /// Whether a part may be infinite, by part (facts never change).
    infinite: IdMap<Expr, bool>,
    equality: EqualityCache,
    started: Duration,
    diagnostic: bool,
    keep_steps: bool,
    time_budget: Option<Duration>,
    memory_budget: Option<u64>,
    /// The last accepted whole form, never a speculative expansion.
    accepted: Expr,
}

impl Engine<'_, '_, '_> {
    fn passes(&mut self, start: Expr, resumable: bool) -> Result<Expr, Error> {
        let mut current = start;
        let mut current_size = self.tools.size(current)?;
        loop {
            let mark = self.report.steps.len();
            let trace_mark = self.report.trace.len();
            self.memo.clear();
            // On a wide arithmetic tree, reducing the whole fraction can
            // make its many local alternatives irrelevant. Try the root
            // normalizer once before traversing those alternatives.
            let rational = 1 << crate::methods::method_index("rational");
            let mut next = current;
            if current == start
                && current_size >= 24
                && self.tools.measure.is_default()
                && self.tools.matching_selected
                && self.method_mask & rational != 0
            {
                next = self.local(current, true, rational, true)?;
            }
            if next == current {
                next = self.visit(current, true)?;
            }
            let next_size = self.tools.size(next)?;
            if next == current || next_size >= current_size {
                self.report.steps.truncate(mark);
                self.reject_since(trace_mark);
                return Ok(current);
            }
            current = next;
            current_size = next_size;
            self.accepted = current;
            if self.report.budget_exhausted {
                return Ok(current);
            }
            if self.tools.measure.is_default()
                && stop::at_read_once_floor(self.tools.ctx, current, current, current_size)?
            {
                self.room();
                return Ok(current);
            }
            if resumable {
                self.tools.ctx.checkpoint(|| Value::Expr(current));
            }
        }
    }

    fn reject_since(&mut self, mark: usize) {
        for step in &mut self.report.trace[mark..] {
            step.after = None;
            step.accepted = false;
        }
    }

    /// Whether the explicitly requested operation budget still permits work.
    fn room(&mut self) -> bool {
        if self.report.budget_exhausted {
            return false;
        }
        if let Some(limit) = local_limit(self.tools.ctx, self.remaining(), self.memory_budget) {
            self.report.stop(limit);
            return false;
        }
        true
    }

    fn remaining(&self) -> Option<Duration> {
        self.time_budget.map(|budget| {
            budget.saturating_sub(
                self.tools
                    .ctx
                    .run()
                    .clock()
                    .elapsed()
                    .saturating_sub(self.started),
            )
        })
    }

    /// A deadline in a speculative operation discards only that proposal.
    /// The enclosing workspace's own limits and cancellation still interrupt
    /// the call, preserving the usual pending-value resume behavior.
    fn completed<T>(&mut self, attempt: Result<T, Error>) -> Result<Option<T>, Error> {
        match attempt {
            Ok(value) => Ok(self.room().then_some(value)),
            // An undecided optional proposal is not a failure of simplify.
            Err(error) if error.kind == ErrorKind::SolutionNotFound => {
                self.tools.ctx.check()?;
                Ok(None)
            }
            Err(error)
                if matches!(
                    &error.kind,
                    ErrorKind::Interrupted { interrupt, .. }
                        if matches!(interrupt.kind, verin_execution::InterruptKind::TimeLimit { .. })
                ) =>
            {
                self.tools.ctx.check()?;
                if self.remaining() == Some(Duration::ZERO) {
                    self.report.stop(IncompleteLimit::Time);
                    Ok(None)
                } else {
                    Err(error)
                }
            }
            Err(error) => Err(error),
        }
    }

    fn visit(&mut self, e: Expr, root: bool) -> Result<Expr, Error> {
        if !self.room() {
            self.tools.ctx.check()?;
            return Ok(e);
        }
        if let Some(&done) = self.memo.get(&(e, root)) {
            return Ok(done);
        }
        let ctx = self.tools.ctx;
        let result = match ctx.view(e)? {
            NodeView::Guarded { value, conditions } => {
                let new = self.visit(value, root)?;
                if new == value {
                    e
                } else {
                    ctx.guarded(new, conditions)?
                }
            }
            NodeView::Call {
                function,
                arguments,
            } => {
                let descriptor = named_descriptor(ctx, function);
                if let Some(descriptor) = descriptor {
                    self.tools.special.observe(ctx, function, &descriptor.name);
                }
                if function == BuiltinFunction::Piecewise.id() {
                    self.tools.special.observe_piecewise();
                    self.visit_piecewise(e, arguments)?
                } else if !enters_with_descriptor(ctx, function, descriptor) {
                    e
                } else {
                    let arithmetic = function == BuiltinFunction::Add.id()
                        || function == BuiltinFunction::Multiply.id()
                        || function == BuiltinFunction::Power.id();
                    // Try a complete period before child rewrites separate
                    // the phase from the poles needed to prove its domain.
                    let rational = 1 << crate::methods::method_index("rational");
                    let early = if function == BuiltinFunction::Exp.id() {
                        self.local(e, root, self.method_mask & rational, true)?
                    } else {
                        e
                    };
                    let node = if early != e {
                        early
                    } else {
                        match self.visit_arguments(arguments, !arithmetic)? {
                            Some(new) => ctx.construct(function, &new)?,
                            None => e,
                        }
                    };
                    self.local(node, root, self.method_mask, false)?
                }
            }
            NodeView::Apply { head, arguments } => match self.visit_arguments(arguments, true)? {
                Some(new) => ctx.apply(head, &new)?,
                None => e,
            },
            // A leaf needs no memo entry: a cache hit would cost about as
            // much as reading its node tag, without recording any work.
            _ => return Ok(e),
        };
        self.memo.insert((e, root), result);
        Ok(result)
    }

    /// Most parts in a fixed-point sweep stay unchanged. Borrow their
    /// canonical children unless the first replacement requires a rebuild.
    fn visit_arguments(
        &mut self,
        arguments: &[Expr],
        root: bool,
    ) -> Result<Option<Vec<Expr>>, Error> {
        self.visit_selected(arguments, root, 1)
    }

    fn visit_piecewise(&mut self, input: Expr, arguments: &[Expr]) -> Result<Expr, Error> {
        let mark = self.report.steps.len();
        let trace_mark = self.report.trace.len();
        let Some(new) = self.visit_selected(arguments, true, 2)? else {
            return Ok(input);
        };
        let ctx = self.tools.ctx;
        let attempt = |ctx: &Ctx<'_>| -> Result<Expr, Error> {
            // Reconstruct once so each branch holds its own conditions.
            // Decline if the constructor changes the sequence and the
            // result no longer follows by branchwise congruence.
            let candidate = match ctx.construct_builtin(BuiltinFunction::Piecewise, &new) {
                Ok(candidate) => candidate,
                Err(error) if matches!(error.kind, ErrorKind::Undefined { .. }) => {
                    return Ok(input);
                }
                Err(error) => return Err(error),
            };
            Ok(
                if candidate != input
                    && verin_checking::exact_simplification(ctx, input, candidate)?
                {
                    candidate
                } else {
                    input
                },
            )
        };
        if self.room() {
            let result = if let Some(remaining) = self.remaining() {
                ctx.with_time_budget(remaining, attempt)
            } else {
                attempt(ctx)
            };
            if let Some(candidate) = self.completed(result)?
                && candidate != input
            {
                return Ok(candidate);
            }
        }
        self.report.steps.truncate(mark);
        self.reject_since(trace_mark);
        Ok(input)
    }

    fn visit_selected(
        &mut self,
        arguments: &[Expr],
        root: bool,
        stride: usize,
    ) -> Result<Option<Vec<Expr>>, Error> {
        let mut new: Option<Vec<Expr>> = None;
        for (index, &argument) in arguments.iter().enumerate() {
            let value = if index.is_multiple_of(stride) {
                self.visit(argument, root)?
            } else {
                argument
            };
            if let Some(new) = &mut new {
                new.push(value);
            } else if value != argument {
                let mut rebuilt = Vec::with_capacity(arguments.len());
                rebuilt.extend_from_slice(&arguments[..index]);
                rebuilt.push(value);
                new = Some(rebuilt);
            }
        }
        Ok(new)
    }

    /// Rewrites one part while some method makes it strictly smaller; the
    /// smallest proposal wins (the earlier method on ties).
    fn local(
        &mut self,
        mut node: Expr,
        root: bool,
        methods: u64,
        root_preflight_only: bool,
    ) -> Result<Expr, Error> {
        let ctx = self.tools.ctx;
        loop {
            ctx.check()?;
            let (value, guards) = match ctx.view(node)? {
                NodeView::Guarded { value, conditions } => (value, conditions),
                _ => (node, &[][..]),
            };
            let NodeView::Call {
                function,
                arguments,
            } = ctx.view(value)?
            else {
                return Ok(node);
            };
            // The methods use field laws (`a·x - a·x` is 0, `sin² + cos²`
            // is 1), which fail where a part may be infinite (a symbol in
            // `ExtendedReals`): such a part is left as it is.
            if self.may_be_infinite(value)? {
                return Ok(node);
            }
            let mut best: Option<(u64, usize, crate::rewrite::Rewrite, Duration, usize)> = None;
            let base = crate::methods::base_head(ctx, function, arguments)?;
            for index in crate::methods::applicable(
                function,
                base,
                self.tools.special.kronecker,
                self.tools.special.bessel,
                self.tools.special.selected(methods),
            ) {
                let method = &METHODS[index];
                if let Some(applies) = method.applies
                    && !applies(&self.tools, function, arguments)?
                {
                    continue;
                }
                if !self.room() {
                    break;
                }
                let started = self.diagnostic.then(|| ctx.run().clock().elapsed());
                let propose = |tools: &mut Tools<'_, '_>, equality: &mut EqualityCache| {
                    if root_preflight_only {
                        crate::methods::rational::root_preflight(tools, value)
                    } else {
                        checked_proposal(tools, equality, method, value, root)
                    }
                };
                let proposal = if let Some(remaining) = self.remaining() {
                    let attempt = ctx.with_time_budget(remaining, |bounded| {
                        // Reuse measured forms even in the bounded scope.
                        let mut tools = self.tools.with_context(bounded);
                        std::mem::swap(&mut tools.measure, &mut self.tools.measure);
                        let proposal =
                            propose(&mut tools, &mut self.equality).and_then(|proposal| {
                                bounded.check()?;
                                Ok(proposal)
                            });
                        std::mem::swap(&mut tools.measure, &mut self.tools.measure);
                        proposal
                    });
                    let Some(proposal) = self.completed(attempt)? else {
                        break;
                    };
                    proposal
                } else {
                    let proposal = propose(&mut self.tools, &mut self.equality)?;
                    if !self.room() {
                        break;
                    }
                    proposal
                };
                if let Some(rewrite) = proposal {
                    let size = self.tools.size(rewrite.output)?;
                    let elapsed = started.map_or(Duration::ZERO, |start| {
                        ctx.run().clock().elapsed().saturating_sub(start)
                    });
                    let trace = self.report.trace.len();
                    if self.diagnostic {
                        self.report.trace.push(ReportStep {
                            method: method.name.to_owned(),
                            rule: rewrite
                                .theorems
                                .first()
                                .map_or(method.name, |cite| &cite.0)
                                .to_owned(),
                            before: value,
                            after: None,
                            size_before: self.tools.size(value)?,
                            size_after: size,
                            elapsed,
                            accepted: false,
                            conditions: rewrite.conditions.clone(),
                            evidence: None,
                        });
                    }
                    if best.as_ref().is_none_or(|(s, ..)| size < *s) {
                        let at_floor = !self.diagnostic
                            && (size == 0
                                || (size == 1
                                    && self.tools.measure.is_default()
                                    // Proving the floor can cost more than
                                    // finishing the remaining tiny matches.
                                    && self.tools.size(value)? >= 6
                                    && stop::at_extraction_floor(
                                        ctx,
                                        value,
                                        rewrite.output,
                                        size,
                                    )?));
                        best = Some((size, index, rewrite, elapsed, trace));
                        if at_floor {
                            break;
                        }
                    }
                }
            }
            let Some((_, index, rewrite, elapsed, trace)) = best else {
                return Ok(node);
            };
            if self.diagnostic {
                self.report.trace[trace].after = Some(rewrite.output);
                self.report.trace[trace].accepted = true;
            }
            if self.keep_steps {
                self.report.steps.push(SimplifyStep {
                    method: METHODS[index].name.into(),
                    subject: value,
                    output: rewrite.output,
                    theorems: rewrite.theorems,
                    conditions: rewrite.conditions,
                    elapsed,
                });
            }
            node = if guards.is_empty() {
                rewrite.output
            } else {
                ctx.guarded(rewrite.output, guards)?
            };
            if root_preflight_only || self.report.budget_exhausted {
                return Ok(node);
            }
        }
    }
}

impl Engine<'_, '_, '_> {
    /// [`Ctx::may_be_infinite`], memoized across the parts of one run so
    /// the bottom-up sweeps stay linear.
    fn may_be_infinite(&mut self, e: Expr) -> Result<bool, Error> {
        if let Some(&known) = self.infinite.get(&e) {
            return Ok(known);
        }
        let ctx = self.tools.ctx;
        let facts = ctx.facts(e)?;
        let result = if facts.is_finite_scalar() {
            false
        } else if facts.bits.0 & (FactBits::HAS_INFINITY | FactBits::SCALAR) != 0 {
            true
        } else {
            match ctx.view(e)? {
                NodeView::Call { arguments, .. } | NodeView::Apply { arguments, .. } => {
                    let mut any = false;
                    for &argument in arguments {
                        if self.may_be_infinite(argument)? {
                            any = true;
                            break;
                        }
                    }
                    any
                }
                NodeView::Guarded { value, .. } => self.may_be_infinite(value)?,
                _ => false,
            }
        };
        self.infinite.insert(e, result);
        Ok(result)
    }
}

/// Parts whose arguments are values to simplify: not `hold`, binders,
/// tuples, piecewise values (their branches keep their own conditions),
/// rules, or placeholders.
fn named_descriptor<'w>(
    ctx: &Ctx<'w>,
    function: verin_kernel::FunctionId,
) -> Option<&'w verin_kernel::FunctionDescriptor> {
    // Registered names have IDs after the kernel's built-ins.
    if function <= BuiltinFunction::Magnitude.id() {
        None
    } else {
        ctx.registry().function_descriptor(function)
    }
}

fn enters(ctx: &Ctx<'_>, function: verin_kernel::FunctionId) -> bool {
    enters_with_descriptor(ctx, function, named_descriptor(ctx, function))
}

fn enters_with_descriptor(
    ctx: &Ctx<'_>,
    function: verin_kernel::FunctionId,
    named: Option<&verin_kernel::FunctionDescriptor>,
) -> bool {
    let excluded = [
        BuiltinFunction::Hold,
        BuiltinFunction::ForAll,
        BuiltinFunction::Exists,
        BuiltinFunction::Piecewise,
    ];
    !excluded.iter().any(|b| function == b.id())
        && named.is_none_or(|descriptor| {
            !matches!(
                descriptor.name.as_str(),
                "rule" | "pattern_variable" | "sequence_pattern_variable"
            ) || Some(function) != ctx.registry().function(&descriptor.name)
        })
}

/// Novel trig chains and definition unfolding must pass the existing
/// independent checker before the engine can consider their cost. The
/// older built-in rules retain their existing guard and evidence paths.
fn checked_proposal(
    tools: &mut Tools<'_, '_>,
    equality: &mut EqualityCache,
    method: &crate::methods::Method,
    input: Expr,
    root: bool,
) -> Result<Option<crate::rewrite::Rewrite>, Error> {
    let proposal = (method.run)(tools, input, root);
    if method.family != "gamma"
        && !matches!(
            method.name,
            "trig"
                | "trig.fu"
                | "uncommon_trig"
                | "components"
                | "piecewise"
                | "radicals.denest"
                | "radicals.rationalize"
                | "kronecker"
                | "bessel"
        )
    {
        return proposal;
    }
    let Some(proposal) = (match proposal {
        Err(error) if matches!(error.kind, ErrorKind::Undefined { .. }) => return Ok(None),
        other => other?,
    }) else {
        return Ok(None);
    };
    use verin_kernel::EvidenceLevel as E;
    let minimum = if method.family == "gamma"
        || matches!(
            method.name,
            "trig"
                | "components"
                | "piecewise"
                | "radicals.denest"
                | "radicals.rationalize"
                | "kronecker"
                | "bessel"
        ) {
        E::VerinProved
    } else {
        E::NumericallyChecked
    };
    Ok((equality.check(tools.ctx, input, proposal.output)? <= minimum).then_some(proposal))
}

/// Evidence depends on the pair and the enclosing assumptions, not on
/// which strategy proposed it. Never reuse sampled evidence in reverse.
#[derive(Default)]
struct EqualityCache {
    pairs: IdMap<(Expr, Expr), EvidenceLevel>,
    exact: Option<ExactClasses>,
}

/// A separate union-find for exact facts. Search classes may also contain
/// numerically checked moves, so they cannot serve as proof of equality.
#[derive(Default)]
struct ExactClasses(IdMap<Expr, (Expr, u32)>);

impl ExactClasses {
    fn root(&self, mut expr: Expr) -> (Expr, u32) {
        while let Some(&(parent, rank)) = self.0.get(&expr) {
            if parent == expr {
                return (expr, rank);
            }
            expr = parent;
        }
        (expr, 0)
    }

    fn join(&mut self, left: Expr, right: Expr) {
        let ((mut a, mut ar), (mut b, mut br)) = (self.root(left), self.root(right));
        if a == b {
            return;
        }
        if ar < br {
            std::mem::swap(&mut a, &mut b);
            std::mem::swap(&mut ar, &mut br);
        }
        self.0.insert(b, (a, br));
        self.0.insert(a, (a, ar + u32::from(ar == br)));
    }
}

impl EqualityCache {
    /// Exact equality (including domain) is preserved in scalar arithmetic
    /// contexts. Reuse a proved child pair through identical surrounding
    /// syntax rather than sending the entire context to the normalizer.
    /// This does not reuse sampling and does not rely on what the rewrite
    /// author claims the surrounding expression was.
    fn in_arithmetic_context(
        &self,
        ctx: &Ctx<'_>,
        mut input: Expr,
        mut output: Expr,
    ) -> Result<bool, Error> {
        let Some(exact) = &self.exact else {
            return Ok(false);
        };
        if exact.0.is_empty() {
            return Ok(false);
        }
        loop {
            if input == output || exact.root(input).0 == exact.root(output).0 {
                return Ok(true);
            }
            let NodeView::Call {
                function,
                arguments: left,
            } = ctx.view(input)?
            else {
                return Ok(false);
            };
            let commutes = [BuiltinFunction::Add, BuiltinFunction::Multiply]
                .iter()
                .any(|head| head.id() == function);
            if !commutes && function != BuiltinFunction::Power.id() {
                return Ok(false);
            }
            let NodeView::Call {
                function: right_head,
                arguments: right,
            } = ctx.view(output)?
            else {
                return Ok(false);
            };
            if function != right_head || left.len() != right.len() {
                return Ok(false);
            }
            let mut different = left
                .iter()
                .copied()
                .zip(right.iter().copied())
                .filter(|(a, b)| a != b);
            let Some(first) = different.next() else {
                return Ok(true);
            };
            if different.next().is_none() {
                (input, output) = first;
            } else if commutes && let ([a, b], [c, d]) = (left, right) {
                // Canonical construction may move the changed argument.
                if a == d && scalar_arguments(ctx, left, right)? {
                    (input, output) = (*b, *c);
                } else if b == c && scalar_arguments(ctx, left, right)? {
                    (input, output) = (*a, *d);
                } else {
                    return Ok(false);
                }
            } else {
                return Ok(false);
            }
        }
    }

    fn check(&mut self, ctx: &Ctx<'_>, input: Expr, output: Expr) -> Result<EvidenceLevel, Error> {
        if let Some(exact) = &self.exact
            && exact.root(input).0 == exact.root(output).0
        {
            return Ok(EvidenceLevel::VerinProved);
        }
        if let Some(&level) = self.pairs.get(&(input, output)) {
            return Ok(level);
        }
        let level = independent_check(ctx, input, output)?;
        if level <= EvidenceLevel::VerinProved && self.exact.is_some() {
            // The exact class already records both directions of this
            // fact. Keep the pair table for other verdicts instead of
            // duplicating every proved edge there.
            self.join_exact(input, output);
        } else {
            self.pairs.insert((input, output), level);
            if level <= EvidenceLevel::VerinProved {
                self.pairs.insert((output, input), level);
            }
        }
        Ok(level)
    }

    fn join_exact(&mut self, input: Expr, output: Expr) {
        if let Some(exact) = &mut self.exact {
            exact.join(input, output);
        }
    }
}

fn scalar_arguments(ctx: &Ctx<'_>, left: &[Expr], right: &[Expr]) -> Result<bool, Error> {
    for &arg in left.iter().chain(right) {
        if !ctx.facts(arg)?.is_finite_scalar() {
            return Ok(false);
        }
    }
    Ok(true)
}

fn independent_check(
    ctx: &Ctx<'_>,
    input: Expr,
    output: Expr,
) -> Result<verin_kernel::EvidenceLevel, Error> {
    use verin_kernel::EvidenceLevel as E;
    let Some(operation) = ctx.operation("simplify") else {
        return Ok(E::Unsupported);
    };
    let mut evidence = E::Unsupported;
    for check in ctx.registry().checkers(operation) {
        match check(ctx, &[Value::Expr(input)], &Value::Expr(output)) {
            Ok(E::Failed)
            | Err(Error {
                kind: ErrorKind::ClaimRefuted { .. },
                ..
            }) => return Ok(E::Failed),
            Ok(level) => evidence = evidence.min(level),
            Err(error) => return Err(error),
        }
    }
    Ok(evidence)
}
