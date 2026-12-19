//! Report-only matching for the proof queue. No replacement is evaluated;
//! in particular, loading a catalogue never changes the integration tables.
use super::*;
use std::collections::{BTreeMap, BTreeSet};

/// Run the production integration path with a Rubi depth override, for
/// coverage measurements. `None` leaves the application and work budgets
/// as the limits. Applies to explicit Rubi and auto's Rubi fallback alike.
pub fn integrate_at_depth(
    ctx: &Ctx<'_>,
    f: Expr,
    variable: Expr,
    method: &str,
    depth: Option<u32>,
) -> Result<Expr, Error> {
    let args = [
        verin_kernel::Value::Expr(f),
        verin_kernel::Value::Expr(variable),
        verin_kernel::Value::Text(method.into()),
    ];
    let verin_kernel::Value::Expr(value) = crate::operation::integrate_at_depth(ctx, &args, depth)?
    else {
        unreachable!("integration returns an expression");
    };
    Ok(value)
}

/// Patterns from a local OSR file, including unproved and refuted rules.
pub struct Survey<'r>(Vec<(u32, CompiledRule<'r>)>);

impl<'r> Survey<'r> {
    pub fn new(data: &'r verin_osr::RuleSet) -> Self {
        Self(
            data.rules
                .iter()
                .filter_map(|r| {
                    let rule = compile(r, Domain::Real, None)?;
                    let mut symbols = BTreeSet::new();
                    rule.integrand.symbols(&mut symbols);
                    let calls = symbols
                        .iter()
                        .fold(0, |bits, s| bits | pattern::call_bits(&s.cd, &s.name));
                    Some((calls, rule))
                })
                .collect(),
        )
    }
    /// One entry per rule on any summand. True if a match requires the
    /// provisional power extension. Does not promise residuals are solvable.
    pub fn matches(
        &self,
        ctx: &Ctx<'_>,
        f: Expr,
        variable: Expr,
    ) -> Result<BTreeMap<&'r str, bool>, Error> {
        let i = Integrator {
            ctx,
            variable,
            method: crate::operation::Method::Rubi,
            rubi_depth: crate::rubi::SEARCH_DEPTH,
            citations: Default::default(),
            partial_guards: None,
        };
        let rubi = Rubi::new(&i, MOST_STEPS, Coordinates::Never)?;
        let mut hits = BTreeMap::new();
        let mut pending = vec![f];
        while let Some(mut f) = pending.pop() {
            if !rubi.mentions_variable(f)? {
                continue;
            }
            if let NodeView::Call {
                function,
                arguments,
            } = ctx.view(f)?
            {
                if function == BuiltinFunction::Add.id() {
                    pending.extend_from_slice(arguments);
                    continue;
                }
                if function == BuiltinFunction::Multiply.id() {
                    let mut rest = Vec::new();
                    for &a in arguments {
                        if rubi.mentions_variable(a)? {
                            rest.push(a)
                        }
                    }
                    if rest.len() != arguments.len() {
                        f = ctx.construct_builtin(BuiltinFunction::Multiply, &rest)?;
                        pending.push(f);
                        continue;
                    }
                }
            }
            let (present, _) = rubi.functions_in(f)?;
            let bits = pattern::FUNCTIONS
                .iter()
                .enumerate()
                .fold(0, |bits, (i, n)| {
                    if ctx
                        .registry()
                        .function(n)
                        .is_some_and(|id| present.contains(&id))
                    {
                        bits | (1 << i)
                    } else {
                        bits
                    }
                });
            for (calls, rule) in &self.0 {
                if calls & !bits != 0 {
                    continue;
                }
                let mut state = State {
                    ctx,
                    variable,
                    bindings: vec![None; rule.names.len()],
                    budget: MATCH_BUDGET,
                    allow_neutral: false,
                    used_neutral: false,
                };
                match_pattern(&mut state, &rule.pattern, f, &mut |s| {
                    let b = TermBuilder {
                        ctx,
                        variable,
                        bound: &rule.bound,
                        names: &rule.names,
                        bindings: &s.bindings,
                    };
                    if let Some((fractional, _)) = rubi.admissible(rule, f, &b, true)?
                        && region::conditions(&b, rubi.domain, rule.integrand, fractional, false)?
                            .is_some()
                    {
                        hits.entry(rule.rule.id.as_str())
                            .and_modify(|v| *v |= fractional)
                            .or_insert(fractional);
                        return Ok(true);
                    }
                    Ok(false)
                })?;
            }
        }
        Ok(hits)
    }
}
