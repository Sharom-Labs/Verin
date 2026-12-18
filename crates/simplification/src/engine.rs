//! The passes: bottom-up sweeps over the expression, each part rewritten
//! by the selected methods while one makes it strictly smaller, repeated
//! until a sweep no longer shrinks the whole. Deterministic: parts are
//! visited in argument order, methods in registry order, ties go to the
//! earlier method, and nothing depends on handle values or threads.

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, FactBits, IdMap, Integer, NodeView, Value};

use crate::methods::{METHODS, Tools};
use crate::options::{Options, Strategy};
use crate::report::{Report, SimplifyStep};

/// Simplifies `e` and reports the steps.
pub fn simplify_with_report(
    ctx: &Ctx<'_>,
    e: Expr,
    options: &Options,
) -> Result<(Expr, Report), Error> {
    simplify_impl(ctx, e, options, false)
}

pub(crate) fn simplify_impl(
    ctx: &Ctx<'_>,
    e: Expr,
    options: &Options,
    resumable: bool,
) -> Result<(Expr, Report), Error> {
    let e = verin_conditions::refine_guarded(ctx, ctx.force(e)?)?;
    let (value, guards) = match ctx.view(e)? {
        NodeView::Guarded { value, conditions } => (value, conditions.to_vec()),
        _ => (e, Vec::new()),
    };
    if !matches!(
        ctx.view(value)?,
        NodeView::Call { .. } | NodeView::Apply { .. }
    ) {
        return Ok((e, Report::default()));
    }
    let mut engine = Engine {
        tools: Tools::new(ctx),
        methods: &options.methods,
        report: Report::default(),
        memo: IdMap::default(),
        infinite: IdMap::default(),
    };
    let size = engine.tools.size(value)?;
    engine.report.budget = options
        .budget
        .unwrap_or_else(|| 1_000u64.saturating_add(size.saturating_mul(64)));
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
    let mut current = engine.passes(start, resumable)?;
    if options.strategy == Strategy::Search {
        current = engine.search(current)?;
    }
    let result = if current == value {
        e
    } else if guards.is_empty() {
        current
    } else {
        ctx.guarded(current, &guards)?
    };
    Ok((result, engine.report))
}

struct Engine<'c, 'w, 'o> {
    tools: Tools<'c, 'w>,
    methods: &'o [usize],
    report: Report,
    /// Per sweep: each part's rewritten form, by (part, root).
    memo: IdMap<(Expr, bool), Expr>,
    /// Whether a part may be infinite, by part (facts never change).
    infinite: IdMap<Expr, bool>,
}

impl Engine<'_, '_, '_> {
    fn passes(&mut self, start: Expr, resumable: bool) -> Result<Expr, Error> {
        let mut current = start;
        let mut current_size = self.tools.size(current)?;
        loop {
            let mark = self.report.steps.len();
            self.memo.clear();
            let next = self.visit(current, true)?;
            let next_size = self.tools.size(next)?;
            if next == current || next_size >= current_size {
                self.report.steps.truncate(mark);
                return Ok(current);
            }
            current = next;
            current_size = next_size;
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
        if self.report.budget_exhausted {
            return Ok(start);
        }
        let mark = self.report.steps.len();
        let expanded = match ctx.call_named("expand", &[Value::Expr(start)])? {
            Value::Expr(e) => ctx.force(e)?,
            _ => return Ok(start),
        };
        if !self.spend(1) || expanded == start {
            return Ok(start);
        }
        self.report.steps.push(SimplifyStep {
            method: "search",
            subject: start,
            output: expanded,
            theorems: Vec::new(),
            conditions: Vec::new(),
        });
        let candidate = self.passes(expanded, false)?;
        if self.tools.size(candidate)? < self.tools.size(start)? {
            Ok(candidate)
        } else {
            self.report.steps.truncate(mark);
            Ok(start)
        }
    }

    /// Spends `units` of the budget; false (and marks it exhausted) when
    /// not enough is left.
    fn spend(&mut self, units: u64) -> bool {
        if self.report.work.saturating_add(units) > self.report.budget {
            self.report.budget_exhausted = true;
            return false;
        }
        self.report.work += units;
        true
    }

    fn visit(&mut self, e: Expr, root: bool) -> Result<Expr, Error> {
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
            if !matches!(ctx.view(value)?, NodeView::Call { .. }) {
                return Ok(node);
            }
            // The methods use field laws (`a·x - a·x` is 0, `sin² + cos²`
            // is 1), which fail where a part may be infinite (a symbol in
            // `ExtendedReals`): such a part is left as it is.
            if self.may_be_infinite(value)? {
                return Ok(node);
            }
            let mut best: Option<(u64, usize, crate::rewrite::Rewrite)> = None;
            for &index in self.methods {
                let method = &METHODS[index];
                let units = if method.heavy {
                    1 + self.tools.size(value)? / 16
                } else {
                    1
                };
                if !self.spend(units) {
                    break;
                }
                if let Some(rewrite) = (method.run)(&mut self.tools, value, root)? {
                    let size = self.tools.size(rewrite.output)?;
                    if best.as_ref().is_none_or(|(s, _, _)| size < *s) {
                        best = Some((size, index, rewrite));
                    }
                }
            }
            let Some((_, index, rewrite)) = best else {
                return Ok(node);
            };
            self.report.steps.push(SimplifyStep {
                method: METHODS[index].name,
                subject: value,
                output: rewrite.output,
                theorems: rewrite.theorems,
                conditions: rewrite.conditions,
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
