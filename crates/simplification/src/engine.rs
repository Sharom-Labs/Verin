//! The passes: bottom-up sweeps over the expression, each part rewritten
//! by the selected methods while one makes it strictly smaller, repeated
//! until a sweep no longer shrinks the whole. Deterministic: parts are
//! visited in argument order, methods in registry order, ties go to the
//! earlier method, and nothing depends on handle values or threads.

use std::time::Duration;

use verin_kernel::{
    BuiltinFunction, Ctx, Error, ErrorKind, Expr, FactBits, IdMap, Integer, NodeView, ReportStep,
    Value,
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
    simplify_impl(ctx, e, options, false, false)
}

pub(crate) fn simplify_impl(
    ctx: &Ctx<'_>,
    e: Expr,
    options: &Options,
    resumable: bool,
    diagnostic: bool,
) -> Result<(Expr, Report), Error> {
    let started = ctx.run().clock().elapsed();
    ctx.check()?;
    if options.time_budget == Some(Duration::ZERO) {
        return Ok((
            e,
            Report {
                budget: options.budget.unwrap_or(u64::MAX),
                budget_exhausted: true,
                time_exhausted: true,
                ..Report::default()
            },
        ));
    }
    let e = verin_conditions::refine_guarded(ctx, ctx.force(e)?)?;
    let (value, guards) = match ctx.view(e)? {
        NodeView::Guarded { value, conditions } => (value, conditions.to_vec()),
        _ => (e, Vec::new()),
    };
    if !matches!(
        ctx.view(value)?,
        NodeView::Call { .. } | NodeView::Apply { .. }
    ) {
        return Ok((
            e,
            Report {
                budget: options.budget.unwrap_or_else(|| {
                    if options.time_budget.is_some() {
                        u64::MAX
                    } else {
                        1_000
                    }
                }),
                elapsed: ctx.run().clock().elapsed().saturating_sub(started),
                ..Report::default()
            },
        ));
    }
    let mut engine = Engine {
        tools: Tools::new(ctx),
        work_measure: (!options.weights.is_empty() || options.cost_function.is_some())
            .then(|| crate::measure::Measure::new(ctx)),
        methods: &options.methods,
        report: Report::default(),
        memo: IdMap::default(),
        infinite: IdMap::default(),
        started,
        diagnostic,
        time_budget: options.time_budget,
        accepted: value,
    };
    if !options.weights.is_empty() {
        engine.tools.measure.set_weights(&options.weights);
    }
    if let Some(callback) = &options.cost_function {
        engine.tools.measure.set_callback(Some(callback.clone()));
    }
    engine.tools.matching_selected = options
        .methods
        .iter()
        .any(|&index| METHODS[index].name == "trig.matching");
    let size = engine.work_size(value)?;
    engine.report.budget = options.budget.unwrap_or_else(|| {
        if options.time_budget.is_some() {
            u64::MAX
        } else {
            1_000u64.saturating_add(size.saturating_mul(64))
        }
    });
    let mut start = value;
    if resumable
        && let Some(Value::List(state)) = ctx.load_checkpoint()?
        && let [Value::Expr(current), Value::Integer(work)] = state.as_slice()
        && let Some(work) = work.to_i128().and_then(|n| u64::try_from(n).ok())
        && work <= engine.report.budget
    {
        start = *current;
        engine.report.work = work;
    }
    engine.accepted = start;
    let attempt = (|| {
        let mut current = engine.passes(start, resumable)?;
        if options.strategy == Strategy::Search {
            current = engine.search(current)?;
        }
        engine.accepted = current;
        ctx.check()?;
        Ok(current)
    })();
    let current = attempt.map_err(|error| {
        if !resumable || engine.accepted == value {
            return error;
        }
        verin_incomplete::publish_partial(ctx, error, |ctx, reason| {
            let best = ctx.guarded(engine.accepted, &guards)?;
            let part = verin_incomplete::build(ctx, reason, "simplify", &[best])?;
            Ok((part, part))
        })
    })?;
    let result = if current == value {
        e
    } else if guards.is_empty() {
        current
    } else {
        ctx.guarded(current, &guards)?
    };
    engine.report.elapsed = ctx.run().clock().elapsed().saturating_sub(started);
    Ok((result, engine.report))
}

struct Engine<'c, 'w, 'o> {
    tools: Tools<'c, 'w>,
    work_measure: Option<crate::measure::Measure>,
    methods: &'o [usize],
    report: Report,
    /// Per sweep: each part's rewritten form, by (part, root).
    memo: IdMap<(Expr, bool), Expr>,
    /// Whether a part may be infinite, by part (facts never change).
    infinite: IdMap<Expr, bool>,
    started: Duration,
    diagnostic: bool,
    time_budget: Option<Duration>,
    /// The last accepted main pass, never a speculative expansion.
    accepted: Expr,
}

impl Engine<'_, '_, '_> {
    fn work_size(&mut self, value: Expr) -> Result<u64, Error> {
        match &mut self.work_measure {
            Some(measure) => measure.size(self.tools.ctx, value),
            None => self.tools.size(value),
        }
    }

    fn passes(&mut self, start: Expr, resumable: bool) -> Result<Expr, Error> {
        let mut current = start;
        let mut current_size = self.tools.size(current)?;
        loop {
            let mark = self.report.steps.len();
            let trace_mark = self.report.trace.len();
            self.memo.clear();
            let next = self.visit(current, true)?;
            let next_size = self.tools.size(next)?;
            if next == current || next_size >= current_size {
                self.report.steps.truncate(mark);
                self.reject_since(trace_mark);
                return Ok(current);
            }
            current = next;
            current_size = next_size;
            if resumable {
                self.accepted = current;
            }
            if self.report.budget_exhausted {
                return Ok(current);
            }
            if resumable {
                self.tools.ctx.checkpoint(|| {
                    Value::List(vec![
                        Value::Expr(current),
                        Value::Integer(Integer::from_u64(self.report.work)),
                    ])
                });
            }
        }
    }

    /// The bounded search: rewrites that may first grow the expression
    /// (multiplying out), each followed by the passes; the smallest form
    /// wins, and the passes' result is always a candidate.
    fn search(&mut self, start: Expr) -> Result<Expr, Error> {
        let ctx = self.tools.ctx;
        if !self.spend(1) {
            return Ok(start);
        }
        let mark = self.report.steps.len();
        let trace_mark = self.report.trace.len();
        let started = self.diagnostic.then(|| ctx.run().clock().elapsed());
        let expand = |ctx: &Ctx<'_>| match ctx.call_named("expand", &[Value::Expr(start)])? {
            Value::Expr(e) => ctx.force(e),
            _ => Ok(start),
        };
        let expanded = if let Some(remaining) = self.remaining() {
            let attempt = ctx.with_time_budget(remaining, |bounded| {
                let value = expand(bounded)?;
                bounded.check()?;
                Ok(value)
            });
            let Some(expanded) = self.completed(attempt)? else {
                return Ok(start);
            };
            expanded
        } else {
            expand(ctx)?
        };
        if expanded == start {
            return Ok(start);
        }
        let elapsed = started.map_or(Duration::ZERO, |start| {
            ctx.run().clock().elapsed().saturating_sub(start)
        });
        if self.diagnostic {
            self.report.trace.push(ReportStep {
                method: "search".to_owned(),
                rule: "expand".to_owned(),
                before: start,
                after: Some(expanded),
                size_before: self.tools.size(start)?,
                size_after: self.tools.size(expanded)?,
                elapsed,
                accepted: true,
                conditions: Vec::new(),
                evidence: None,
            });
        }
        self.report.steps.push(SimplifyStep {
            method: "search",
            subject: start,
            output: expanded,
            theorems: Vec::new(),
            conditions: Vec::new(),
            elapsed,
        });
        let candidate = self.passes(expanded, false)?;
        if self.tools.size(candidate)? < self.tools.size(start)? {
            Ok(candidate)
        } else {
            self.report.steps.truncate(mark);
            self.reject_since(trace_mark);
            Ok(start)
        }
    }

    fn reject_since(&mut self, mark: usize) {
        for step in &mut self.report.trace[mark..] {
            step.after = None;
            step.accepted = false;
        }
    }

    /// Spends `units` of the budget; false (and marks it exhausted) when
    /// not enough is left.
    fn spend(&mut self, units: u64) -> bool {
        let expired = self.remaining() == Some(Duration::ZERO);
        if self.report.budget_exhausted
            || expired
            || units > self.report.budget.saturating_sub(self.report.work)
        {
            self.report.budget_exhausted = true;
            self.report.time_exhausted |= expired;
            return false;
        }
        self.report.work += units;
        true
    }

    fn remaining(&self) -> Option<Duration> {
        let budget = self.time_budget?;
        let elapsed = self
            .tools
            .ctx
            .run()
            .clock()
            .elapsed()
            .saturating_sub(self.started);
        Some(budget.saturating_sub(elapsed))
    }

    /// A deadline in a speculative operation discards only that proposal.
    /// The enclosing workspace's own limits and cancellation still interrupt
    /// the call, preserving the usual pending-value resume behavior.
    fn completed<T>(&mut self, attempt: Result<T, Error>) -> Result<Option<T>, Error> {
        match attempt {
            Ok(value) => Ok(Some(value)),
            Err(error)
                if matches!(
                    &error.kind,
                    ErrorKind::Interrupted { interrupt, .. }
                        if matches!(interrupt.kind, verin_execution::InterruptKind::TimeLimit { .. })
                ) =>
            {
                self.tools.ctx.check()?;
                if self.remaining() == Some(Duration::ZERO) {
                    self.report.budget_exhausted = true;
                    self.report.time_exhausted = true;
                    Ok(None)
                } else {
                    Err(error)
                }
            }
            Err(error) => Err(error),
        }
    }

    fn visit(&mut self, e: Expr, root: bool) -> Result<Expr, Error> {
        let expired = self.remaining() == Some(Duration::ZERO);
        if self.report.budget_exhausted || expired {
            self.tools.ctx.check()?;
            self.report.budget_exhausted = true;
            self.report.time_exhausted |= expired;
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
                if !enters(ctx, function) {
                    e
                } else {
                    let arithmetic = function == BuiltinFunction::Add.id()
                        || function == BuiltinFunction::Multiply.id()
                        || function == BuiltinFunction::Power.id();
                    let mut changed = false;
                    let mut new = Vec::with_capacity(arguments.len());
                    for &argument in arguments {
                        let value = self.visit(argument, !arithmetic)?;
                        changed |= value != argument;
                        new.push(value);
                    }
                    let node = if changed {
                        ctx.construct(function, &new)?
                    } else {
                        e
                    };
                    self.local(node, root)?
                }
            }
            NodeView::Apply { head, arguments } => {
                let mut changed = false;
                let mut new = Vec::with_capacity(arguments.len());
                for &argument in arguments {
                    let value = self.visit(argument, true)?;
                    changed |= value != argument;
                    new.push(value);
                }
                if changed { ctx.apply(head, &new)? } else { e }
            }
            _ => e,
        };
        self.memo.insert((e, root), result);
        Ok(result)
    }

    /// Rewrites one part while some method makes it strictly smaller; the
    /// smallest proposal wins (the earlier method on ties).
    fn local(&mut self, mut node: Expr, root: bool) -> Result<Expr, Error> {
        let ctx = self.tools.ctx;
        loop {
            ctx.check()?;
            let (value, guards) = match ctx.view(node)? {
                NodeView::Guarded { value, conditions } => (value, conditions.to_vec()),
                _ => (node, Vec::new()),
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
            for &index in self.methods {
                let method = &METHODS[index];
                if let Some(applies) = method.applies
                    && !applies(&self.tools, function, arguments)?
                {
                    continue;
                }
                let units = if method.heavy {
                    1 + self.work_size(value)? / 16
                } else {
                    1
                };
                if !self.spend(units) {
                    break;
                }
                let started = self.diagnostic.then(|| ctx.run().clock().elapsed());
                let proposal = if let Some(remaining) = self.remaining() {
                    let attempt = ctx.with_time_budget(remaining, |bounded| {
                        // Reuse measured forms even in the bounded scope.
                        let mut tools = Tools::new(bounded);
                        std::mem::swap(&mut tools.measure, &mut self.tools.measure);
                        tools.matching_selected = self.tools.matching_selected;
                        let proposal = checked_proposal(&mut tools, method, value, root).and_then(
                            |proposal| {
                                bounded.check()?;
                                Ok(proposal)
                            },
                        );
                        std::mem::swap(&mut tools.measure, &mut self.tools.measure);
                        proposal
                    });
                    let Some(proposal) = self.completed(attempt)? else {
                        break;
                    };
                    proposal
                } else {
                    checked_proposal(&mut self.tools, method, value, root)?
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
                        best = Some((size, index, rewrite, elapsed, trace));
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
            self.report.steps.push(SimplifyStep {
                method: METHODS[index].name,
                subject: value,
                output: rewrite.output,
                theorems: rewrite.theorems,
                conditions: rewrite.conditions,
                elapsed,
            });
            node = if guards.is_empty() {
                rewrite.output
            } else {
                ctx.guarded(rewrite.output, &guards)?
            };
            if self.report.budget_exhausted {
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
fn enters(ctx: &Ctx<'_>, function: verin_kernel::FunctionId) -> bool {
    let excluded = [
        BuiltinFunction::Hold,
        BuiltinFunction::ForAll,
        BuiltinFunction::Exists,
        BuiltinFunction::Piecewise,
    ];
    if excluded.iter().any(|b| function == b.id()) {
        return false;
    }
    let registry = ctx.registry();
    Some(function) != registry.function("rule")
        && Some(function) != registry.function("pattern_variable")
}

/// Novel trig chains and definition unfolding must pass the existing
/// independent checker before the engine can consider their cost. The
/// older built-in rules retain their existing guard and evidence paths.
fn checked_proposal(
    tools: &mut Tools<'_, '_>,
    method: &crate::methods::Method,
    input: Expr,
    root: bool,
) -> Result<Option<crate::rewrite::Rewrite>, Error> {
    let proposal = (method.run)(tools, input, root);
    if !matches!(method.name, "trig" | "trig.fu" | "uncommon_trig") {
        return proposal;
    }
    let Some(proposal) = (match proposal {
        Err(error) if matches!(error.kind, ErrorKind::Undefined { .. }) => return Ok(None),
        other => other?,
    }) else {
        return Ok(None);
    };
    use verin_kernel::EvidenceLevel as E;
    let ctx = tools.ctx;
    let Some(operation) = ctx.operation("simplify") else {
        return Ok(None);
    };
    let minimum = if method.name == "trig" {
        E::VerinProved
    } else {
        E::NumericallyChecked
    };
    let mut evidence = E::Unsupported;
    for check in ctx.registry().checkers(operation) {
        match check(ctx, &[Value::Expr(input)], &Value::Expr(proposal.output)) {
            Ok(E::Failed)
            | Err(Error {
                kind: ErrorKind::ClaimRefuted { .. },
                ..
            }) => return Ok(None),
            Ok(level) => evidence = evidence.min(level),
            Err(error) => return Err(error),
        }
    }
    Ok((evidence <= minimum).then_some(proposal))
}
