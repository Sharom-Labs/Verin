//! Rule sets: rules compiled for matching, tried in order, behind a
//! decision tree.

mod net;
pub(crate) mod signature;

use verin_kernel::{
    Ctx, Error, ErrorKind, Expr, IdSet, NodeView, RuleTheorem, Truth, bound_symbols,
};

use crate::conditions::decide;
use crate::functions::Functions;
use crate::matching::{Matcher, Pattern, Variable, pattern};
use crate::rule::{RuleParts, parts};
use crate::substitute::replace_placeholders;
use crate::variable;
use net::Net;
pub(crate) use signature::Signatures;

/// A rule and, for library rules, the theorem of Verin's Lean library that
/// proves it (`Verin.Rules.*`). Steps that apply a rule with a theorem cite
/// it; steps that apply a rule without one are conditional on the rule.
#[derive(Clone, Debug)]
pub struct RuleEntry {
    pub rule: Expr,
    pub theorem: Option<RuleTheorem>,
}

struct CompiledRule {
    entry: RuleEntry,
    /// The pattern as the rule states it, and compiled.
    source: Expr,
    pattern: Pattern,
    variables: Vec<Variable>,
    becomes: Expr,
    condition: Option<Expr>,
    signature: u128,
}

/// Rules compiled for matching, tried in order: the first rule that
/// matches (with its condition proved) wins.
///
/// Compiled rules hold handles into one workspace, so a rule set belongs
/// to the workspace it was compiled in.
pub struct RuleSet {
    functions: Functions,
    rules: Vec<CompiledRule>,
    net: Net,
}

/// One applied rewrite.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rewrite {
    /// The index of the rule that fired, in the rule set's order.
    pub rule: usize,
    pub output: Expr,
}

impl RuleSet {
    /// The symbols the rules mention outside their own binders.
    pub(crate) fn free_symbols(&self, ctx: &Ctx<'_>) -> Result<IdSet<Expr>, Error> {
        let mut found = IdSet::default();
        for rule in &self.rules {
            ctx.collect_free_symbols(rule.entry.rule, &mut found)?;
        }
        Ok(found)
    }

    /// Compiles `entries`, keeping their order.
    pub fn new(ctx: &Ctx<'_>, entries: &[RuleEntry]) -> Result<RuleSet, Error> {
        let functions = Functions::of(ctx)?;
        let mut rules = Vec::with_capacity(entries.len());
        let mut net = Net::new();
        for (index, entry) in entries.iter().enumerate() {
            ctx.check()?;
            let compiled = compile(ctx, functions, entry.clone())?;
            net.insert(&compiled.pattern, &compiled.variables, index as u32);
            rules.push(compiled);
        }
        Ok(RuleSet {
            functions,
            rules,
            net,
        })
    }

    /// Compiles user rules (no theorems).
    pub fn from_rules(ctx: &Ctx<'_>, rules: &[Expr]) -> Result<RuleSet, Error> {
        let entries: Vec<RuleEntry> = rules
            .iter()
            .map(|&rule| RuleEntry {
                rule,
                theorem: None,
            })
            .collect();
        RuleSet::new(ctx, &entries)
    }

    pub fn len(&self) -> usize {
        self.rules.len()
    }

    pub fn is_empty(&self) -> bool {
        self.rules.is_empty()
    }

    pub fn entry(&self, index: usize) -> &RuleEntry {
        &self.rules[index].entry
    }

    /// The first rule that rewrites `subject` itself (not its parts), found
    /// through the decision tree.
    pub fn rewrite(&self, ctx: &Ctx<'_>, subject: Expr) -> Result<Option<Rewrite>, Error> {
        let mut signatures = Signatures::default();
        let mut candidates = Vec::new();
        self.rewrite_with(ctx, subject, &mut signatures, &mut candidates)
    }

    pub(crate) fn rewrite_with(
        &self,
        ctx: &Ctx<'_>,
        subject: Expr,
        signatures: &mut Signatures,
        candidates: &mut Vec<u32>,
    ) -> Result<Option<Rewrite>, Error> {
        self.net.candidates(ctx, subject, candidates)?;
        if candidates.is_empty() {
            return Ok(None);
        }
        let signature = signatures.of(ctx, subject)?;
        for &index in candidates.iter() {
            let rule = &self.rules[index as usize];
            if rule.signature & !signature != 0 {
                continue;
            }
            if let Some(output) = self.try_rule(ctx, rule, subject)? {
                return Ok(Some(Rewrite {
                    rule: index as usize,
                    output,
                }));
            }
        }
        Ok(None)
    }

    /// The same as [`rewrite`](Self::rewrite), trying every rule in order
    /// without the decision tree: the reference the tree is tested and
    /// measured against.
    pub fn rewrite_linear(&self, ctx: &Ctx<'_>, subject: Expr) -> Result<Option<Rewrite>, Error> {
        for (index, rule) in self.rules.iter().enumerate() {
            if let Some(output) = self.try_rule(ctx, rule, subject)? {
                return Ok(Some(Rewrite {
                    rule: index,
                    output,
                }));
            }
        }
        Ok(None)
    }

    /// Every match of rule `index` against `subject`, as bindings by
    /// placeholder number, in matching order; at most `limit`. Conditions
    /// are not checked.
    pub fn matches(
        &self,
        ctx: &Ctx<'_>,
        index: usize,
        subject: Expr,
        limit: usize,
    ) -> Result<Vec<Vec<Expr>>, Error> {
        let rule = &self.rules[index];
        let mut found = Vec::new();
        let mut matcher = Matcher::new(ctx, &rule.variables);
        matcher.match_one(&rule.pattern, subject, &mut |m| {
            found.push(m.bindings().iter().map(|b| b.unwrap_or(subject)).collect());
            Ok(found.len() >= limit)
        })?;
        Ok(found)
    }

    /// The pattern of rule `index` with `bindings` put in.
    pub fn instantiate_pattern(
        &self,
        ctx: &Ctx<'_>,
        index: usize,
        bindings: &[Expr],
    ) -> Result<Expr, Error> {
        let parts = parts(ctx, self.functions, self.rules[index].entry.rule)?;
        instantiate(ctx, self.functions, parts.pattern, parts.pattern, bindings)
    }

    fn try_rule(
        &self,
        ctx: &Ctx<'_>,
        rule: &CompiledRule,
        subject: Expr,
    ) -> Result<Option<Expr>, Error> {
        let functions = self.functions;
        let mut output = None;
        let mut matcher = Matcher::new(ctx, &rule.variables);
        let mut bindings = Vec::with_capacity(rule.variables.len());
        matcher.match_one(&rule.pattern, subject, &mut |m| {
            bindings.clear();
            for binding in m.bindings() {
                bindings.push(binding.ok_or_else(|| {
                    Error::new(ErrorKind::Internal, "a placeholder was left unbound")
                })?);
            }
            if let Some(condition) = rule.condition {
                let condition = instantiate(ctx, functions, rule.source, condition, &bindings)?;
                if decide(ctx, condition)? != Truth::True {
                    return Ok(false);
                }
            }
            output = Some(instantiate(
                ctx,
                functions,
                rule.source,
                rule.becomes,
                &bindings,
            )?);
            Ok(true)
        })?;
        Ok(output)
    }
}

fn compile(ctx: &Ctx<'_>, functions: Functions, entry: RuleEntry) -> Result<CompiledRule, Error> {
    let RuleParts {
        arity,
        pattern,
        becomes,
        condition,
    } = parts(ctx, functions, entry.rule)?;
    let mut variables = vec![None; arity as usize];
    let source = pattern;
    let pattern = pattern::compile(ctx, functions, source, &mut variables)?;
    let variables: Vec<Variable> = variables
        .into_iter()
        .map(|v| {
            v.ok_or_else(|| {
                Error::new(
                    ErrorKind::Internal,
                    "a rule binds a placeholder its pattern lacks",
                )
            })
        })
        .collect::<Result<_, _>>()?;
    let signature = signature::of_pattern(ctx, &pattern, &variables);
    let truth = ctx.construct_builtin(verin_kernel::BuiltinFunction::True, &[])?;
    Ok(CompiledRule {
        entry,
        source,
        pattern,
        variables,
        becomes,
        condition: (condition != truth).then_some(condition),
        signature,
    })
}

/// `e`, a part of a rule with this `pattern`, with each bound placeholder
/// `#i` replaced by `bindings[i]`, which keeps its meaning under the
/// binders of `e`: free slots are lifted, and a quantifier that would
/// capture a symbol of the binding raises.
pub(crate) fn instantiate(
    ctx: &Ctx<'_>,
    functions: Functions,
    pattern: Expr,
    e: Expr,
    bindings: &[Expr],
) -> Result<Expr, Error> {
    replace_placeholders(ctx, functions, e, &mut |p, place| {
        let Some(index) = variable::read(ctx, functions, p).and_then(|p| p.slot(ctx)) else {
            return Ok(None);
        };
        let Some(&binding) = bindings.get(index as usize) else {
            return Ok(None);
        };
        if !place.bound.is_empty() {
            let mut free = IdSet::default();
            ctx.collect_free_symbols(binding, &mut free)?;
            for symbol in place.bound.iter().filter(|symbol| free.contains(symbol)) {
                if !binds_around(ctx, functions, pattern, p, *symbol, bindings)? {
                    return Err(Error::new(
                        ErrorKind::InvalidArgument {
                            parameter: "rules".into(),
                        },
                        "a rule would put a part that mentions a symbol under a for_all or exists that binds it; rename the bound symbol first",
                    ));
                }
            }
        }
        ctx.lift_slots(binding, place.depth).map(Some)
    })
}

/// Whether the pattern itself binds `symbol` around every occurrence of
/// `placeholder`. What it matched there is about the bound symbol, so the
/// rule may put it under a quantifier over the same symbol again.
fn binds_around(
    ctx: &Ctx<'_>,
    functions: Functions,
    pattern: Expr,
    placeholder: Expr,
    symbol: Expr,
    bindings: &[Expr],
) -> Result<bool, Error> {
    let mut stack = vec![pattern];
    while let Some(e) = stack.pop() {
        if e == placeholder {
            return Ok(false);
        }
        match ctx.view(e)? {
            NodeView::Call {
                function,
                arguments,
            } => {
                let binds = bound_symbols(function, arguments).is_some_and(|(_, bound)| {
                    bound.iter().any(|&bound| {
                        let slot = variable::read(ctx, functions, bound).and_then(|p| p.slot(ctx));
                        match slot {
                            Some(index) => bindings.get(index as usize) == Some(&symbol),
                            None => bound == symbol,
                        }
                    })
                });
                if !binds {
                    stack.extend_from_slice(arguments);
                }
            }
            NodeView::Apply { head, arguments } => {
                stack.push(head);
                stack.extend_from_slice(arguments);
            }
            _ => {}
        }
    }
    Ok(true)
}
