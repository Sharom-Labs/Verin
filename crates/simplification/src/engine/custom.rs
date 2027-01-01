//! Per-call custom methods. Kept out of the e-graph: an unproved user rule
//! introduces a named assumption, not a built-in equality class.

use verin_kernel::{
    CostFunction, Ctx, Error, ErrorKind, EvidenceLevel, Expr, FunctionId, IdMap, IdSet, NodeView,
    ReportStep,
};
use verin_rewriting::RuleSet;

use super::{Engine, enters, independent_check};
use crate::options::{Custom, CustomEntry};
use crate::report::{SimplifyStep, assumption};

struct Method<'a> {
    name: &'a str,
    implementation: Implementation<'a>,
}

enum Implementation<'a> {
    Rules(RuleSet),
    Callable(&'a CostFunction),
}

impl Method<'_> {
    fn run(&self, ctx: &Ctx<'_>, input: Expr) -> Result<Option<Expr>, Error> {
        match &self.implementation {
            Implementation::Rules(rules) => Ok(rules.rewrite(ctx, input)?.map(|r| r.output)),
            Implementation::Callable(callback) => {
                let bits = callback.measure(ctx, input)?;
                if bits == 0 {
                    return Ok(None);
                }
                let output = Expr::from_bits(bits);
                ctx.view(output)?; // Reject stale or foreign native handles.
                Ok(Some(output))
            }
        }
    }
}

/// Whether a rule mentions a symbol that this call binds. The rule is about
/// the free symbol, so inside the call it would rewrite something else, or
/// put the free symbol where the call captures it.
fn clashes(
    ctx: &Ctx<'_>,
    function: FunctionId,
    arguments: &[Expr],
    mentioned: &IdSet<Expr>,
) -> Result<bool, Error> {
    Ok(!mentioned.is_empty()
        && ctx
            .symbol_scope(function, arguments)?
            .is_some_and(|scope| scope.bound().iter().any(|e| mentioned.contains(e))))
}

impl Engine<'_, '_, '_> {
    pub(super) fn apply_custom(
        &mut self,
        mut current: Expr,
        entries: &[CustomEntry],
        checked: bool,
    ) -> Result<Expr, Error> {
        let ctx = self.tools.ctx;
        let mut methods = Vec::with_capacity(entries.len());
        let mut mentioned = IdSet::default();
        for entry in entries {
            let implementation = match &entry.method {
                Custom::Callable(callback) => Implementation::Callable(callback),
                Custom::Rules(rules) => {
                    if !self.room() {
                        return Ok(current);
                    }
                    let compiled = if let Some(remaining) = self.remaining() {
                        let attempt = ctx.with_time_budget(remaining, |ctx| {
                            let rules = RuleSet::from_rules(ctx, rules)?;
                            ctx.check()?;
                            Ok(rules)
                        });
                        let Some(compiled) = self.completed(attempt)? else {
                            return Ok(current);
                        };
                        compiled
                    } else {
                        RuleSet::from_rules(ctx, rules)?
                    };
                    mentioned.extend(compiled.free_symbols(ctx)?);
                    Implementation::Rules(compiled)
                }
            };
            methods.push(Method {
                name: &entry.name,
                implementation,
            });
        }
        loop {
            let step_mark = self.report.steps.len();
            let trace_mark = self.report.trace.len();
            let assumption_mark = self.report.assumed.len();
            let mut equal = false;
            let next = self.custom_visit(
                current,
                &methods,
                &mentioned,
                checked,
                &mut IdMap::default(),
                &mut equal,
            )?;
            let before = self.tools.size(current)?;
            let after = self.tools.size(next)?;
            if next == current || after > before {
                self.report.steps.truncate(step_mark);
                self.reject_since(trace_mark);
                self.report.assumed.truncate(assumption_mark);
                return Ok(current);
            }
            current = next;
            // Equal-cost rewrites are allowed, but cannot start a new round.
            if equal || after == before || self.report.budget_exhausted {
                return Ok(current);
            }
        }
    }

    fn custom_visit(
        &mut self,
        input: Expr,
        methods: &[Method<'_>],
        mentioned: &IdSet<Expr>,
        checked: bool,
        memo: &mut IdMap<Expr, Expr>,
        equal: &mut bool,
    ) -> Result<Expr, Error> {
        if !self.room() {
            return Ok(input);
        }
        if let Some(&done) = memo.get(&input) {
            return Ok(done);
        }
        let ctx = self.tools.ctx;
        ctx.check()?;
        let view = ctx.view(input)?;
        let children = match view {
            NodeView::Call {
                function,
                arguments,
            } if enters(ctx, function) => {
                // Such a call is matched as a whole only.
                let inside = !clashes(ctx, function, arguments, mentioned)?;
                &arguments[..if inside { arguments.len() } else { 0 }]
            }
            NodeView::Call { .. } | NodeView::Guarded { .. } => return Ok(input),
            NodeView::Apply { arguments, .. } => arguments,
            _ => &[],
        };
        let mut new = Vec::with_capacity(children.len());
        for &child in children {
            new.push(self.custom_visit(child, methods, mentioned, checked, memo, equal)?);
        }
        let node = if children == new {
            input
        } else {
            match view {
                NodeView::Call { function, .. } => ctx.construct(function, &new)?,
                NodeView::Apply { head, .. } => ctx.apply(head, &new)?,
                _ => input,
            }
        };
        let before = self.tools.size(node)?;
        let mut best: Option<(Expr, u64, &str, usize, std::time::Duration)> = None;
        for method in methods {
            if !self.room() {
                break;
            }
            let started = self.diagnostic.then(|| ctx.run().clock().elapsed());
            let remaining = self.remaining();
            let mut attempt = |ctx: &Ctx<'_>| -> Result<_, Error> {
                let Some(out) = method.run(ctx, node)? else {
                    return Ok(None);
                };
                if out == node {
                    return Ok(None);
                }
                let cost = self.tools.measure.size(ctx, out)?;
                if checked
                    && cost <= before
                    && independent_check(ctx, node, out)? > EvidenceLevel::VerinProved
                {
                    return Err(Error::new(
                        ErrorKind::InsufficientEvidence,
                        format!("{} is not independently proved", method.name),
                    ));
                }
                ctx.check()?;
                Ok(Some((out, cost)))
            };
            let result = match remaining {
                Some(remaining) => ctx.with_time_budget(remaining, attempt),
                None => attempt(ctx),
            };
            let Some(Some((out, cost))) = self.completed(result)? else {
                continue;
            };
            let elapsed = started.map_or(std::time::Duration::ZERO, |started| {
                ctx.run().clock().elapsed().saturating_sub(started)
            });
            let trace = self.report.trace.len();
            if self.diagnostic {
                self.report.trace.push(ReportStep {
                    method: method.name.to_owned(),
                    rule: method.name.to_owned(),
                    before: node,
                    after: None,
                    size_before: before,
                    size_after: cost,
                    elapsed,
                    accepted: false,
                    conditions: Vec::new(),
                    evidence: None,
                });
            }
            if cost <= before && best.as_ref().is_none_or(|(_, n, ..)| cost < *n) {
                best = Some((out, cost, method.name, trace, elapsed));
            }
        }
        let out = if let Some((out, cost, name, trace, elapsed)) = best {
            *equal |= cost == before;
            if !checked && !self.report.assumed.iter().any(|old| old == name) {
                self.report.assumed.push(name.to_owned());
            }
            if self.diagnostic {
                let trace = &mut self.report.trace[trace];
                trace.accepted = true;
                trace.after = Some(out);
                if !checked {
                    trace.evidence = Some(assumption(name));
                }
            }
            if self.keep_steps {
                self.report.steps.push(SimplifyStep {
                    method: name.to_owned().into(),
                    subject: node,
                    output: out,
                    theorems: Vec::new(),
                    conditions: Vec::new(),
                    elapsed,
                });
            }
            out
        } else {
            node
        };
        memo.insert(input, out);
        Ok(out)
    }
}
