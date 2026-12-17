//! `method="rubi"` (name proposed): Rubi's integration rules as
//! OpenSymbolicRules publishes them (OSR v1, `cedar-osr`'s pinned data),
//! restricted to the rules Lean certifies in the variable's domain.
//!
//! - **Which rules.** A real variable uses the rules certified over ℝ; a
//!   complex one those certified over ℂ. A Cedar proof can cover a
//!   specialization not proved by OSR; refuted rules are never used.
//! - **When a rule applies.** Its pattern matches the integrand modulo
//!   associativity and commutativity and the match rebuilds to the
//!   integrand exactly; each rule variable bound to a part is free of the
//!   variable where the rule says so (V1-R-005b), real-valued over ℝ, and
//!   an integer in exponents unless a separate Cedar proof covers this
//!   domain (`fractional`); every condition is checked (V1-R-005).
//! - **Order.** Rules in profile order; the first that applies wins.
//!   Sums are integrated term by term and factors free of the variable
//!   are pulled out first (Cedar's own linearity, checked like any step).
//! - **Residual integrals** are integrated by the same method, then
//!   evaluated at their argument; a rule whose residual integral is not
//!   found is not used.
//! - **Budgets:** depth 12 and 2,000 rule applications per call (300 when
//!   `auto` asks about what its algorithms left); an integrand met again
//!   inside its own residual integrals is refused (rules that rewrite into
//!   each other, as Rubi's `cos` to `sin` shifts). Answers and refusals are
//!   remembered within a call.
//!
//! Every applied rule's Lean theorem is recorded for the certificate. The
//! answer itself is certified like every antiderivative, by
//! differentiation.

mod build;
mod cases;
mod fractional;
mod matching;
mod pattern;
mod region;
pub mod survey;

use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::sync::OnceLock;

use cedar_kernel::{
    BuiltinFunction, Ctx, Error, Expr, FunctionId, NodeView, StandardDomain, Truth,
};
use cedar_osr::data::Entry;
use cedar_osr::{Domain, Rule, Term};

use crate::dependence::Dependence;
use crate::operation::Integrator;
use build::TermBuilder;
use matching::{State, match_pattern};
use pattern::Pattern;

const DEEPEST: u32 = 12;
/// Rule applications per call of `method="rubi"`.
pub(crate) const MOST_STEPS: u32 = 2_000;
/// Rule applications when `auto` asks Rubi about what the algorithms
/// left: an unevaluated answer should stay quick.
pub(crate) const MOST_STEPS_AFTER_ALGORITHMS: u32 = 300;
/// Candidate matches tried per rule and integrand.
const MATCH_BUDGET: u32 = 4_096;

/// A rule ready to match: process-wide, built once.
struct CompiledRule<'r> {
    rule: &'r Rule,
    /// The integrand pattern `F` of `int(λx. F)`.
    integrand: &'r Term,
    pattern: Pattern,
    bound: String,
    /// The rule's variables other than the bound one.
    names: Vec<String>,
    /// Indices into `names` that must be free of the variable.
    independent: Vec<usize>,
    /// Exponents of powers in the pattern that are not literal integers.
    exponents: Vec<&'r Term>,
    theorem: Option<String>,
    extension: Option<&'static str>,
}

fn compile<'r>(
    rule: &'r Rule,
    domain: Domain,
    extension: Option<&'static str>,
) -> Option<CompiledRule<'r>> {
    let Term::Apply(head, arguments) = &rule.pattern else {
        return None;
    };
    let [Term::Bind(binder, bound, integrand)] = arguments.as_slice() else {
        return None;
    };
    if !head.is("calculus1", "int") || !binder.is("fns1", "lambda") || bound.len() != 1 {
        return None;
    }
    let bound = bound[0].clone();
    let names: Vec<String> = rule
        .variables
        .iter()
        .filter(|v| **v != bound)
        .cloned()
        .collect();
    let pattern = pattern::compile(integrand, &bound, &names)?;
    let independent = rule
        .independent
        .iter()
        .filter(|c| c.of == bound)
        .filter_map(|c| names.iter().position(|n| *n == c.variable))
        .collect();
    let mut exponents = Vec::new();
    collect_exponents(integrand, &mut exponents);
    Some(CompiledRule {
        rule,
        integrand,
        pattern,
        bound,
        names,
        independent,
        exponents,
        theorem: rule
            .record(domain)
            .filter(|r| r.certified)
            .and_then(|r| r.theorem.clone()),
        extension,
    })
}

fn collect_exponents<'t>(term: &'t Term, out: &mut Vec<&'t Term>) {
    if let Term::Apply(head, arguments) = term {
        if head.is("arith1", "power")
            && let [_, exponent] = arguments.as_slice()
            && !matches!(exponent, Term::Integer(_))
        {
            out.push(exponent);
        }
        arguments.iter().for_each(|a| collect_exponents(a, out));
    }
}

/// A rule of the pinned data for one domain: indexed up front, compiled
/// the first time an integrand could match it.
struct Slot {
    entry: &'static Entry,
    /// The Cedar functions the pattern calls (all of them must be in the
    /// integrand, and when every rule variable is free of `x`, every call
    /// on `x` in the integrand must be one of them).
    calls: u32,
    extension: Option<&'static str>,
    compiled: OnceLock<Option<CompiledRule<'static>>>,
}

impl Slot {
    fn compiled(&self, domain: Domain) -> Option<&CompiledRule<'static>> {
        self.compiled
            .get_or_init(|| {
                let rule = self.entry.rule();
                if rule.is_refuted(domain) {
                    return None;
                }
                compile(rule, domain, self.extension)
            })
            .as_ref()
    }
}

/// The rules certified in `domain`, in profile order.
fn rules(domain: Domain) -> &'static [Slot] {
    static REAL: OnceLock<Vec<Slot>> = OnceLock::new();
    static COMPLEX: OnceLock<Vec<Slot>> = OnceLock::new();
    let cell = if domain == Domain::Real {
        &REAL
    } else {
        &COMPLEX
    };
    cell.get_or_init(|| {
        use cedar_osr::data::{integration_certified, integration_entries, integration_position};
        // Index extensions by profile position, not by testing every rule
        // ID against every extension. Merge the two sorted lists so an
        // extension neither repeats a certified rule nor changes its order.
        let mut extensions: Vec<_> = fractional::proofs(domain)
            .filter_map(|(id, theorem)| Some((integration_position(id)?, theorem)))
            .collect();
        extensions.sort_unstable_by_key(|&(position, _)| position);
        let mut extensions = extensions.into_iter().peekable();
        let entries = integration_entries();
        let certified = integration_certified(domain);
        let mut slots = Vec::with_capacity(certified.len() + extensions.len());
        let mut add = |position, extension| {
            let entry: &'static Entry = &entries[position];
            let calls = entry
                .pattern_symbols
                .iter()
                .fold(0, |bits, &(cd, name)| bits | pattern::call_bits(cd, name));
            slots.push(Slot {
                entry,
                calls,
                extension,
                compiled: OnceLock::new(),
            });
        };
        for &position in certified {
            while let Some((i, theorem)) = extensions.next_if(|&(i, _)| i < position) {
                add(i, Some(theorem));
            }
            add(
                position,
                extensions
                    .next_if(|&(i, _)| i == position)
                    .map(|(_, theorem)| theorem),
            );
        }
        for (position, theorem) in extensions {
            add(position, Some(theorem));
        }
        slots
    })
}

/// An integral already searched for: the answer with what it cites, or
/// `None` for a refusal.
type Remembered = Option<(Expr, Vec<Citation>)>;

/// A theorem an applied rule cites: the OSR rule id and its Lean theorem.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Citation {
    pub(crate) rule: String,
    pub(crate) theorem: String,
}

pub(crate) struct Rubi<'i, 'c, 'w> {
    integrator: &'i Integrator<'c, 'w>,
    domain: Domain,
    steps: Cell<u32>,
    most_steps: u32,
    /// The integrands being integrated, outermost first.
    active: RefCell<Vec<Expr>>,
    pub(crate) citations: RefCell<Vec<Citation>>,
    /// How many case splits enclose the current integrand.
    splits: Cell<u32>,
    /// Integrals already found (with their citations) or refused, by
    /// integrand and case depth.
    memo: RefCell<HashMap<(Expr, u32), Remembered>>,
    /// How many searches a budget or the loop check cut short.
    cutoffs: Cell<u32>,
}

impl<'i, 'c, 'w> Rubi<'i, 'c, 'w> {
    /// `None` when the variable's domain has no certified rules (neither
    /// real nor complex).
    pub(crate) fn new(
        integrator: &'i Integrator<'c, 'w>,
        most_steps: u32,
    ) -> Result<Rubi<'i, 'c, 'w>, Error> {
        let domain = if integrator.is_real(integrator.variable)? {
            Domain::Real
        } else {
            Domain::Complex
        };
        Ok(Rubi {
            integrator,
            domain,
            steps: Cell::new(0),
            most_steps,
            active: RefCell::new(Vec::new()),
            citations: RefCell::new(Vec::new()),
            splits: Cell::new(0),
            memo: RefCell::new(HashMap::new()),
            cutoffs: Cell::new(0),
        })
    }

    fn ctx(&self) -> &'c Ctx<'w> {
        self.integrator.ctx
    }

    fn variable(&self) -> Expr {
        self.integrator.variable
    }

    /// The functions called anywhere in `e` (other than sums, products, and
    /// powers), and those of them called on arguments that mention `x`.
    fn functions_in(&self, e: Expr) -> Result<(Vec<FunctionId>, Vec<FunctionId>), Error> {
        let ctx = self.ctx();
        let structural = [
            BuiltinFunction::Add.id(),
            BuiltinFunction::Multiply.id(),
            BuiltinFunction::Power.id(),
        ];
        let mut dependence = Dependence::new(self.variable());
        let mut found = Vec::new();
        let mut on_variable = Vec::new();
        let mut pending = vec![e];
        let mut seen = Vec::new();
        while let Some(e) = pending.pop() {
            if seen.contains(&e) {
                continue;
            }
            seen.push(e);
            if let NodeView::Call {
                function,
                arguments,
            } = ctx.view(e)?
            {
                if !structural.contains(&function) {
                    if !found.contains(&function) {
                        found.push(function);
                    }
                    if !on_variable.contains(&function) && dependence.mentions(ctx, e)? {
                        on_variable.push(function);
                    }
                }
                pending.extend_from_slice(arguments);
            }
        }
        Ok((found, on_variable))
    }

    fn mentions_variable(&self, e: Expr) -> Result<bool, Error> {
        Dependence::new(self.variable()).mentions(self.ctx(), e)
    }

    /// An antiderivative of `f`, or `None`.
    pub(crate) fn integrate(&self, f: Expr, depth: u32) -> Result<Option<Expr>, Error> {
        self.ctx().check()?;
        if depth > DEEPEST || self.steps.get() >= self.most_steps {
            self.cutoffs.set(self.cutoffs.get() + 1);
            return Ok(None);
        }
        // Rubi's search meets the same integrands again and again (by parts,
        // case branches): an answer is remembered with what it cites, and a
        // failure when no budget or loop check cut its search short.
        let key = (f, self.splits.get());
        if let Some(known) = self.memo.borrow().get(&key) {
            return Ok(known.as_ref().map(|(value, cited)| {
                self.citations.borrow_mut().extend(cited.iter().cloned());
                *value
            }));
        }
        let mark = self.citations.borrow().len();
        let cutoffs = self.cutoffs.get();
        let found = self.integrate_anew(f, depth)?;
        let remembered = match found {
            Some(value) => Some(Some((value, self.citations.borrow()[mark..].to_vec()))),
            None if self.cutoffs.get() == cutoffs => Some(None),
            None => None,
        };
        if let Some(remembered) = remembered {
            self.memo.borrow_mut().insert(key, remembered);
        }
        Ok(found)
    }

    fn integrate_anew(&self, f: Expr, depth: u32) -> Result<Option<Expr>, Error> {
        let ctx = self.ctx();
        // A guarded integrand (`b` where `x ≠ 0`, from a case's
        // substitution): its integral where the guards hold.
        if let NodeView::Guarded { value, conditions } = ctx.view(f)? {
            let conditions = conditions.to_vec();
            return match self.integrate(value, depth)? {
                Some(found) => ctx.guarded(found, &conditions).map(Some),
                None => Ok(None),
            };
        }
        let mut dependence = Dependence::new(self.variable());
        if !dependence.mentions(ctx, f)? {
            return ctx.multiply(f, self.variable()).map(Some);
        }
        if let NodeView::Call {
            function,
            arguments,
        } = ctx.view(f)?
        {
            if function == BuiltinFunction::Add.id() {
                let mut parts = Vec::with_capacity(arguments.len());
                for &term in arguments {
                    match self.integrate(term, depth + 1)? {
                        Some(part) => parts.push(part),
                        None => return Ok(None),
                    }
                }
                return ctx
                    .construct_builtin(BuiltinFunction::Add, &parts)
                    .map(Some);
            }
            if function == BuiltinFunction::Multiply.id() {
                let mut free = Vec::new();
                let mut rest = Vec::new();
                for &factor in arguments {
                    if dependence.mentions(ctx, factor)? {
                        rest.push(factor);
                    } else {
                        free.push(factor);
                    }
                }
                if !free.is_empty() {
                    let rest = ctx.construct_builtin(BuiltinFunction::Multiply, &rest)?;
                    return Ok(match self.integrate(rest, depth + 1)? {
                        Some(part) => {
                            free.push(part);
                            Some(ctx.construct_builtin(BuiltinFunction::Multiply, &free)?)
                        }
                        None => None,
                    });
                }
            }
        }
        if self.active.borrow().contains(&f) {
            self.cutoffs.set(self.cutoffs.get() + 1);
            return Ok(None);
        }
        self.active.borrow_mut().push(f);
        let found = self.by_rules(f, depth);
        self.active.borrow_mut().pop();
        found
    }

    fn by_rules(&self, f: Expr, depth: u32) -> Result<Option<Expr>, Error> {
        let ctx = self.ctx();
        let (present, on_variable) = self.functions_in(f)?;
        // Both as bits of the functions patterns call; a call on `x` to
        // any other function is in no pattern.
        let (mut present_bits, mut variable_bits) = (0u32, 0u32);
        let mut covered_calls = 0;
        for (index, name) in pattern::FUNCTIONS.iter().enumerate() {
            if let Some(f) = ctx.registry().function(name) {
                if present.contains(&f) {
                    present_bits |= 1 << index;
                }
                if on_variable.contains(&f) {
                    variable_bits |= 1 << index;
                    covered_calls += 1;
                }
            }
        }
        let foreign = covered_calls < on_variable.len();
        let mut partial = None;
        for slot in rules(self.domain) {
            // Cheap tests before the rule is read: the pattern's calls must
            // all be in the integrand, and when no rule variable can hold
            // `x`, the integrand's calls on `x` must all be in the pattern.
            let needed = slot.calls & !present_bits == 0;
            let covered = slot.entry.open || (!foreign && variable_bits & !slot.calls == 0);
            if !needed || !covered {
                continue;
            }
            let Some(rule) = slot.compiled(self.domain) else {
                continue;
            };
            // A case split with an unevaluated branch is kept only if no
            // later rule gives a complete answer.
            let mark = self.citations.borrow().len();
            match self.apply(rule, f, depth)? {
                Some(result) if cedar_rewriting::is_complete(ctx, result)? => {
                    return Ok(Some(result));
                }
                Some(result) => {
                    // Its citations come back only if it is the answer.
                    let cited: Vec<Citation> = self.citations.borrow_mut().drain(mark..).collect();
                    if partial.is_none() {
                        partial = Some((result, cited));
                    }
                }
                None => {}
            }
        }
        Ok(partial.map(|(result, cited)| {
            self.citations.borrow_mut().extend(cited);
            result
        }))
    }

    /// A residual integral: by the rules, else by Cedar's algorithms
    /// (`method="auto"` without Rubi), whose answer must be complete. The
    /// rule's theorem holds for any antiderivative of the residual
    /// integrand (V1-R-005c), whoever finds it.
    fn residual(&self, integrand: Expr, depth: u32) -> Result<Option<Expr>, Error> {
        match self.anything(integrand, depth)? {
            Some(found) if cedar_rewriting::is_complete(self.ctx(), found)? => Ok(Some(found)),
            _ => Ok(None),
        }
    }

    /// `∫ f` by the rules, else by the algorithms; possibly partial.
    fn anything(&self, f: Expr, depth: u32) -> Result<Option<Expr>, Error> {
        if let Some(found) = self.integrate(f, depth)? {
            return Ok(Some(found));
        }
        let algorithms = Integrator {
            ctx: self.ctx(),
            variable: self.variable(),
            method: crate::operation::Method::Algorithms,
            citations: Default::default(),
        };
        algorithms.solve(f, 0)
    }

    /// `rule` applied to `f`: the first match that passes every check.
    fn apply(&self, rule: &CompiledRule, f: Expr, depth: u32) -> Result<Option<Expr>, Error> {
        let ctx = self.ctx();
        let mut state = State {
            ctx,
            variable: self.variable(),
            bindings: vec![None; rule.names.len()],
            budget: MATCH_BUDGET,
        };
        let mut result = None;
        match_pattern(&mut state, &rule.pattern, f, &mut |s| {
            let bindings: Vec<Option<Expr>> = s.bindings.clone();
            match self.accept(rule, f, &bindings, depth)? {
                Some(value) => {
                    result = Some(value);
                    Ok(true)
                }
                None => Ok(false),
            }
        })?;
        if state.budget == 0 {
            self.cutoffs.set(self.cutoffs.get() + 1);
        }
        Ok(result)
    }

    // Shared by production and the report-only survey. Neither mode skips
    // reconstruction, independence, the domain of parameters or predicates.
    fn admissible(
        &self,
        rule: &CompiledRule,
        f: Expr,
        builder: &TermBuilder<'_, '_, '_>,
        allow_fractional: bool,
    ) -> Result<Option<(bool, Vec<Expr>)>, Error> {
        let ctx = self.ctx();
        let bindings = builder.bindings;
        let mut no_residuals = |_: Expr, _: Expr| Ok(None);
        // The match must be an instance: rebuilt, it is the integrand.
        if builder.build(rule.integrand, &mut no_residuals)? != Some(f) {
            return Ok(None);
        }
        let mut dependence = Dependence::new(self.variable());
        for &i in &rule.independent {
            if let Some(value) = bindings[i]
                && dependence.mentions(ctx, value)?
            {
                return Ok(None);
            }
        }
        if self.domain == Domain::Real {
            for value in bindings.iter().flatten() {
                if !ctx
                    .facts(*value)?
                    .domain
                    .standard
                    .contains(StandardDomain::REALS)
                {
                    return Ok(None);
                }
            }
        }
        let mut fractional = false;
        for exponent in &rule.exponents {
            let Some(value) = builder.build(exponent, &mut no_residuals)? else {
                return Ok(None);
            };
            if !ctx
                .facts(value)?
                .domain
                .standard
                .contains(StandardDomain::INTEGERS)
            {
                if !allow_fractional {
                    return Ok(None);
                }
                fractional = true;
            }
        }
        // An undecided `u ≠ 0` on the parameters splits the integral
        // (complete case splits); any other undecided condition refuses.
        let mut nonzero = Vec::new();
        for term in &rule.rule.conditions {
            let Some(condition) = builder.build(term, &mut no_residuals)? else {
                return Ok(None);
            };
            match cedar_rewriting::decide_condition(ctx, condition)? {
                Truth::True => {}
                Truth::False => return Ok(None),
                Truth::Unknown => match self.nonzero(condition)? {
                    Some(u) => nonzero.push(u),
                    None => return Ok(None),
                },
            }
        }
        Ok(Some((fractional, nonzero)))
    }

    fn accept(
        &self,
        rule: &CompiledRule,
        f: Expr,
        bindings: &[Option<Expr>],
        depth: u32,
    ) -> Result<Option<Expr>, Error> {
        let ctx = self.ctx();
        let builder = TermBuilder {
            ctx,
            variable: self.variable(),
            bound: &rule.bound,
            names: &rule.names,
            bindings,
        };
        let Some((fractional, nonzero)) =
            self.admissible(rule, f, &builder, rule.extension.is_some())?
        else {
            return Ok(None);
        };
        let Some(theorem) = (if fractional {
            rule.extension
        } else {
            rule.theorem.as_deref()
        }) else {
            return Ok(None);
        };
        // With the default scale c=1, r83 simply repeats the problem.
        // Do not spend the residual search budget on that identity.
        if fractional
            && rule.rule.id == "integration.rubi_1_1_3_2_r83_nondegenerate"
            && rule
                .names
                .iter()
                .position(|s| s == "c")
                .and_then(|i| bindings[i])
                == Some(ctx.integer(cedar_kernel::Integer::ONE)?)
        {
            return Ok(None);
        }
        // Only the p = 1 specialization is proved for complex log.
        let log_parts = fractional && rule.rule.id == fractional::LOG_PARTS;
        if log_parts {
            let p = rule
                .names
                .iter()
                .position(|s| s == "p")
                .and_then(|i| bindings[i]);
            if p != Some(ctx.integer(cedar_kernel::Integer::ONE)?) {
                return Ok(None);
            }
        }
        // Check before recursing: a residual should not be searched on a
        // region already known to be empty.
        let Some(conditions) =
            region::conditions(&builder, self.domain, rule.integrand, fractional, log_parts)?
        else {
            return Ok(None);
        };
        let Term::Bind(_, bound, body) = &rule.rule.replacement else {
            return Ok(None);
        };
        let [bound] = bound.as_slice() else {
            return Ok(None);
        };
        let replacement = TermBuilder { bound, ..builder };
        self.steps.set(self.steps.get() + 1);
        let mark = self.citations.borrow().len();
        self.citations.borrow_mut().push(Citation {
            rule: rule.rule.id.clone(),
            theorem: theorem.into(),
        });
        let mut residuals = |integrand: Expr, at: Expr| -> Result<Option<Expr>, Error> {
            // At p=1 the second factor of this residual is a power
            // of exponent zero. The outer slit-plane guard already covers
            // its logarithm, so use precisely the residual in the lemma.
            let integrand = if log_parts {
                let Term::Apply(_, factors) = rule.integrand else {
                    return Ok(None);
                };
                let Some(power) = builder.build(&factors[0], &mut |_, _| Ok(None))? else {
                    return Ok(None);
                };
                power
            } else {
                integrand
            };
            let Some(antiderivative) = self.residual(integrand, depth + 1)? else {
                return Ok(None);
            };
            if at == self.variable() {
                return Ok(Some(antiderivative));
            }
            cedar_rewriting::substitute(ctx, antiderivative, &[(self.variable(), at)]).map(Some)
        };
        let built = match replacement.build(body, &mut residuals)? {
            // The theorem speaks where the pattern is defined: the answer
            // carries that region as guards.
            Some(value) if nonzero.is_empty() => Some(ctx.guarded(value, &conditions)?),
            Some(value) => {
                let answer = ctx.guarded(value, &conditions)?;
                Some(self.split_nonzero(f, answer, &nonzero, depth)?)
            }
            None => None,
        };
        if built.is_none() {
            self.citations.borrow_mut().truncate(mark);
        }
        Ok(built)
    }
}
