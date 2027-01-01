//! `method="rubi"` (name proposed): Rubi's integration rules as
//! OpenSymbolicRules publishes them (OSR v1, `verin-osr`'s pinned data),
//! restricted to the rules Lean certifies in the variable's domain.
//!
//! - **Which rules.** A real variable uses the rules certified over ℝ; a
//!   complex one those certified over ℂ. A Verin proof can cover a
//!   specialization not proved by OSR; refuted rules are never used.
//! - **When a rule applies.** Its pattern matches the integrand modulo
//!   associativity and commutativity and the match rebuilds to the
//!   integrand exactly; each rule variable bound to a part is free of the
//!   variable where the rule says so (V1-R-005b), real-valued over ℝ, and
//!   an integer in exponents unless a separate Verin proof covers this
//!   domain (`fractional`); every condition is checked (V1-R-005).
//! - **Order.** Rules in profile order; the first that applies wins.
//!   Sums are integrated term by term and factors free of the variable
//!   are pulled out first (Verin's own linearity, checked like any step).
//! - **Residual integrals** are integrated by the same method, else by
//!   the algorithms, then evaluated at their argument; a rule whose
//!   residual integral is not found is not used. Only if that completes
//!   nothing is the search repeated with the algorithms' changes of
//!   coordinates (radicals rationalized, affine parts, pullbacks) also
//!   filling residuals.
//! - **Budgets:** a shallow search with the rules as written first; only
//!   without a complete answer, integer powers are searched again with
//!   neutral factors. Both passes share work and application budgets and
//!   have the same depth limit. An integrand met again inside its own
//!   residuals cannot run another rule. Subproblems are remembered within
//!   a call, in their scope.
//!
//! Every applied rule's Lean theorem is recorded for the certificate. The
//! answer itself is certified like every antiderivative, by
//! differentiation.

mod agenda;
mod build;
mod cases;
mod checked;
mod coordinate;
mod fractional;
mod matching;
mod pattern;
mod power_factors;
mod region;
pub mod survey;
mod trig_normalize;
mod wave;

use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::rc::Rc;
use std::sync::OnceLock;

use verin_kernel::{
    BuiltinFunction, Ctx, Error, ErrorKind, Expr, FunctionId, NodeView, StandardDomain, Truth,
};
use verin_osr::data::Entry;
use verin_osr::{Domain, Rule, Term};

use crate::dependence::Dependence;
use crate::operation::Integrator;
use agenda::Agenda;
use build::TermBuilder;
use matching::{State, match_pattern};
use pattern::Pattern;

/// Depth 64 matched uncapped coverage with fewer timeouts on the Rubi
/// sample (docs/design/osr.md). It bounds search, not the native stack.
pub(crate) const SEARCH_DEPTH: Option<u32> = Some(64);
/// Candidate rules per application in the shared work allowance.
const WORK_PER_STEP: u32 = 128;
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
    /// The Verin functions the pattern calls (all of them must be in the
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
        use verin_osr::data::{integration_certified, integration_entries, integration_position};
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
            if fractional::outside_search(entry.id) {
                return;
            }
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

fn real_extensions() -> &'static [&'static Slot] {
    static EXTENSIONS: OnceLock<Vec<&'static Slot>> = OnceLock::new();
    EXTENSIONS.get_or_init(|| {
        rules(Domain::Real)
            .iter()
            .filter(|slot| slot.extension.is_some())
            .collect()
    })
}

/// When the algorithms' changes of coordinates may fill residuals.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Coordinates {
    /// Never (`auto`, before its own changes of coordinates).
    Never,
    /// Only after the search without them completes nothing.
    Last,
    /// From the start (`auto`, after its own changes of coordinates).
    Only,
}

/// An integral already searched for: the answer with what it cites, or
/// `None` for a refusal.
type Remembered = Option<(Expr, Vec<Citation>)>;

/// A run fixes the variable, its domain, and the ambient assumptions. Within
/// it, the constructed (canonical, possibly guarded) integrand and the
/// parameter premises in force identify a subproblem. Case depth affects
/// whether the remaining conditions can be split.
#[derive(Clone, PartialEq, Eq, Hash)]
struct Goal {
    integrand: Expr,
    nonzero: Rc<[Expr]>,
    splits: u32,
}

/// A successful rule application, in first-use order (including residuals).
#[derive(Clone)]
pub(crate) struct Citation {
    pub theorem: &'static str,
    pub replay: Option<Rc<ReplayStep>>,
}

pub(crate) struct ReplayStep {
    pub rule: usize,
    pub fractional: bool,
    pub nonzero: Vec<Expr>,
    pub integrand: Expr,
    pub result: Expr,
    pub bindings: Vec<Expr>,
    /// (integrand in the residual coordinate, primitive, argument).
    pub residuals: Vec<[Expr; 3]>,
}

pub(crate) struct Rubi<'i, 'c, 'w> {
    integrator: &'i Integrator<'c, 'w>,
    domain: Domain,
    steps: Cell<u32>,
    most_steps: u32,
    step_limit: Cell<u32>,
    work_left: Cell<u32>,
    /// Expand missing neutral factors on the retry.
    neutral: Cell<bool>,
    /// With noninteger powers the retry only enables defaults for rules
    /// with a real extension, and only retries such rules at the root.
    extensions_only: Cell<bool>,
    /// At least one root could pass the real extension call filter.
    fractional_candidate: Cell<bool>,
    /// Do not preempt a replayable neutral-factor rule with a change of variable.
    last_pass: Cell<bool>,
    /// When the algorithms' changes of coordinates fill residuals.
    stages: Coordinates,
    /// The algorithms' changes of coordinates also fill residuals.
    coordinates: Cell<bool>,
    /// The integrands being integrated, outermost first.
    active: RefCell<Vec<Expr>>,
    pub(crate) citations: RefCell<Vec<Citation>>,
    /// How many case splits enclose the current integrand.
    splits: Cell<u32>,
    /// Canonical set of nonzero parameter expressions assumed by enclosing
    /// rules, only on their generic branches.
    nonzero: RefCell<Rc<[Expr]>>,
    memo: RefCell<HashMap<Goal, Remembered>>,
    /// Algorithms do not inspect the parameter premises of the rule search.
    algorithm_memo: RefCell<HashMap<Expr, Option<Expr>>>,
    /// Sums under non-integer powers and their repeated factors
    /// (`power_factors`).
    factored: RefCell<HashMap<Expr, Option<power_factors::Pieces>>>,
    /// How many searches a budget or the loop check cut short.
    cutoffs: Cell<u32>,
    /// Whether the step or work budget (or a root rule's slice of it) cut
    /// some search short.
    starved: Cell<bool>,
}

impl<'i, 'c, 'w> Rubi<'i, 'c, 'w> {
    /// `None` when the variable's domain has no certified rules (neither
    /// real nor complex).
    pub(crate) fn new(
        integrator: &'i Integrator<'c, 'w>,
        most_steps: u32,
        coordinates: Coordinates,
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
            step_limit: Cell::new(most_steps),
            work_left: Cell::new(most_steps * WORK_PER_STEP),
            neutral: Cell::new(false),
            extensions_only: Cell::new(false),
            fractional_candidate: Cell::new(false),
            last_pass: Cell::new(false),
            stages: coordinates,
            coordinates: Cell::new(coordinates == Coordinates::Only),
            active: RefCell::new(Vec::new()),
            citations: RefCell::new(Vec::new()),
            splits: Cell::new(0),
            nonzero: RefCell::default(),
            memo: RefCell::default(),
            algorithm_memo: RefCell::default(),
            factored: RefCell::default(),
            cutoffs: Cell::new(0),
            starved: Cell::new(false),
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

    fn integer_powers(&self, f: Expr) -> Result<bool, Error> {
        let ctx = self.ctx();
        let mut seen = verin_kernel::IdSet::default();
        let mut pending = vec![f];
        while let Some(e) = pending.pop() {
            if !seen.insert(e) {
                continue;
            }
            if seen.len() % 1024 == 0 {
                ctx.check()?;
            }
            match ctx.view(e)? {
                NodeView::Call {
                    function,
                    arguments,
                } => {
                    if function == BuiltinFunction::Power.id()
                        && !matches!(ctx.view(arguments[1])?, NodeView::Integer(_))
                    {
                        return Ok(false);
                    }
                    pending.extend_from_slice(arguments);
                }
                NodeView::Guarded { value, .. } => pending.push(value),
                _ => {}
            }
        }
        Ok(true)
    }

    /// Find a completed chain: the passes below with the algorithms as the
    /// residuals' fallback, then, only if they complete nothing, the same
    /// passes with the algorithms' changes of coordinates as well.
    pub(crate) fn search(&self, f: Expr) -> Result<Option<Expr>, Error> {
        let found = self.passes(f)?;
        if self.stages != Coordinates::Last
            || self.complete(found)?
            || self.steps.get() >= self.most_steps
            || self.work_left.get() == 0
        {
            return Ok(found);
        }
        // Changes of coordinates (radicals rationalized, affine parts,
        // pullbacks) are what `auto` tries last; for residuals they come
        // last too, so every chain found without them keeps its answer and
        // its cost. Complete answers stay valid; refusals may now succeed.
        let cited = self.citations.take();
        self.forget_incomplete()?;
        self.coordinates.set(true);
        self.neutral.set(false);
        self.extensions_only.set(false);
        let better = self.passes(f)?;
        if self.complete(better)? {
            return Ok(better);
        }
        self.citations.replace(cited);
        Ok(found)
    }

    fn complete(&self, found: Option<Expr>) -> Result<bool, Error> {
        match found {
            Some(value) => verin_rewriting::is_complete(self.ctx(), value),
            None => Ok(false),
        }
    }

    /// Keep only complete subproblems: refusals and partial answers may
    /// improve with more matches or more fallbacks.
    fn forget_incomplete(&self) -> Result<(), Error> {
        let mut kept = HashMap::new();
        for (key, entry) in self.memo.take() {
            if let Some((value, _)) = &entry
                && verin_rewriting::is_complete(self.ctx(), *value)?
            {
                kept.insert(key, entry);
            }
        }
        self.memo.replace(kept);
        let mut kept = HashMap::new();
        for (key, entry) in self.algorithm_memo.take() {
            if let Some(value) = entry
                && verin_rewriting::is_complete(self.ctx(), value)?
            {
                kept.insert(key, entry);
            }
        }
        self.algorithm_memo.replace(kept);
        Ok(())
    }

    /// The rules as written, then (without a complete answer) with neutral
    /// factors, keeping the first answer if matching with neutral factors
    /// does not improve it.
    fn passes(&self, f: Expr) -> Result<Option<Expr>, Error> {
        let complete = |found: Option<Expr>| self.complete(found);
        // First the plain search: rules as written, no neutral factors.
        // What it solves keeps its answer (and its cost). Expanded matching
        // is for the v1 integer-power fragment; there the plain search gets
        // a quarter of the applications, so a long fruitless plain search
        // cannot use up the run before neutral factors are tried.
        let integer = self.integer_powers(f)?;
        self.last_pass.set(!integer);
        if integer {
            self.step_limit.set(
                self.steps
                    .get()
                    .saturating_add(self.most_steps / 4)
                    .min(self.most_steps),
            );
        }
        let found = Agenda::search(self, f);
        self.step_limit.set(self.most_steps);
        let found = found?;
        // Defaults affect matching, not admissibility. Noninteger real
        // expressions get a bounded retry of the explicit extensions only.
        if complete(found)? || self.exhausted() || (!integer && !self.fractional_candidate.get()) {
            return Ok(found);
        }
        // Then neutral factors. Complete answers stay valid; refusals and
        // partial answers may improve with more matches, so they go.
        let cited = self.citations.take();
        let mut kept = HashMap::new();
        for (key, entry) in self.memo.take() {
            if let Some((value, _)) = &entry
                && verin_rewriting::is_complete(self.ctx(), *value)?
            {
                kept.insert(key, entry);
            }
        }
        self.memo.replace(kept);
        self.neutral.set(true);
        self.extensions_only.set(!integer);
        if !integer {
            self.step_limit.set(
                self.steps
                    .get()
                    .saturating_add(self.most_steps / 8)
                    .min(self.most_steps),
            );
        }
        self.last_pass.set(true);
        let better = Agenda::search(self, f)?;
        if better.is_some() && (found.is_none() || complete(better)?) {
            return Ok(better);
        }
        self.citations.replace(cited);
        Ok(found)
    }

    /// Whether the budget cut some search short, so a larger budget might
    /// find more.
    pub(crate) fn starved(&self) -> bool {
        self.starved.get()
    }

    fn exhausted(&self) -> bool {
        self.steps.get() >= self.step_limit.get() || self.work_left.get() == 0
    }

    fn starve(&self) {
        self.cutoffs.set(self.cutoffs.get() + 1);
        self.starved.set(true);
    }

    /// Charge even an unsuccessful rule match or an algorithm fallback. A
    /// single match separately has at most MATCH_BUDGET recursive visits.
    fn charge(&self) -> Result<bool, Error> {
        if self.exhausted() {
            self.starve();
            return Ok(false);
        }
        let work = self.work_left.get();
        self.work_left.set(work - 1);
        if work.is_multiple_of(256) {
            self.ctx().check()?;
        }
        Ok(true)
    }

    /// Install nonzero premises for a child or a replacement. The caller
    /// restores the previous scope when the agenda resumes it.
    fn assuming(&self, nonzero: &[Expr]) -> Rc<[Expr]> {
        if nonzero.is_empty() {
            return self.nonzero.borrow().clone();
        }
        let mut extended = self.nonzero.borrow().to_vec();
        extended.extend_from_slice(nonzero);
        extended.sort_unstable_by(|a, b| self.ctx().compare(*a, *b));
        extended.dedup();
        self.nonzero.replace(extended.into())
    }

    async fn integrate(&self, agenda: &Agenda, f: Expr, depth: u32) -> Result<Option<Expr>, Error> {
        self.ctx().check()?;
        let key = Goal {
            integrand: f,
            nonzero: self.nonzero.borrow().clone(),
            splits: self.splits.get(),
        };
        if let Some(known) = self.memo.borrow().get(&key) {
            return Ok(known.as_ref().map(|(value, cited)| {
                self.citations.borrow_mut().extend_from_slice(cited);
                *value
            }));
        }
        if self
            .integrator
            .rubi_depth
            .is_some_and(|limit| depth > limit)
        {
            self.cutoffs.set(self.cutoffs.get() + 1);
            return Ok(None);
        }
        if self.exhausted() {
            self.starve();
            return Ok(None);
        }
        let mark = self.citations.borrow().len();
        let cutoffs = self.cutoffs.get();
        let found = self.integrate_anew(agenda, f, depth).await?;
        let remembered = match found {
            Some(value)
                if self.cutoffs.get() == cutoffs
                    || verin_rewriting::is_complete(self.ctx(), value)? =>
            {
                Some(Some((value, self.citations.borrow()[mark..].to_vec())))
            }
            None if self.cutoffs.get() == cutoffs => Some(None),
            _ => None,
        };
        if found.is_none() {
            self.citations.borrow_mut().truncate(mark);
        }
        if let Some(remembered) = remembered {
            self.memo.borrow_mut().insert(key, remembered);
        }
        Ok(found)
    }

    async fn integrate_anew(
        &self,
        agenda: &Agenda,
        f: Expr,
        depth: u32,
    ) -> Result<Option<Expr>, Error> {
        let ctx = self.ctx();
        // A guarded integrand (`b` where `x ≠ 0`, from a case's
        // substitution): its integral where the guards hold.
        if let NodeView::Guarded { value, conditions } = ctx.view(f)? {
            let conditions = conditions.to_vec();
            let mut nonzero = Vec::new();
            for &condition in &conditions {
                if let Some(u) = self.nonzero_parameter(condition)? {
                    nonzero.push(u);
                }
            }
            let previous = self.assuming(&nonzero);
            let found = agenda.solve(value, depth).await;
            self.nonzero.replace(previous);
            return match found? {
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
                    match agenda.solve(term, depth + 1).await? {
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
                    return Ok(match agenda.solve(rest, depth + 1).await? {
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
        if let Some(answer) = self.by_power_factors(agenda, f, depth).await? {
            return Ok(Some(answer));
        }
        self.active.borrow_mut().push(f);
        let found = self.by_rules(agenda, f, depth).await;
        self.active.borrow_mut().pop();
        found
    }

    async fn by_rules(&self, agenda: &Agenda, f: Expr, depth: u32) -> Result<Option<Expr>, Error> {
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
        let share = self.active.borrow().len() == 1;
        let mut partial = None;
        // A fractional retry need not visit the ordinary profile at the
        // root. Use its small, ordered subset, with the same call filter.
        let extension_root = share && self.extensions_only.get();
        let slots = if extension_root {
            &[]
        } else {
            rules(self.domain)
        };
        let extensions = if extension_root {
            real_extensions()
        } else {
            &[]
        };
        let eligible = |slot: &Slot| {
            let needed = slot.calls & !present_bits == 0;
            let covered = slot.entry.open || (!foreign && variable_bits & !slot.calls == 0);
            needed && covered
        };
        for slot in slots.iter().chain(extensions.iter().copied()) {
            if !eligible(slot) {
                continue;
            }
            if !self.charge()? {
                break;
            }
            let Some(rule) = slot.compiled(self.domain) else {
                continue;
            };
            // A case split with an unevaluated branch is kept only if no
            // later rule gives a complete answer.
            let mark = self.citations.borrow().len();
            // One unproductive root rule must not consume the whole
            // pass before a simpler rule is considered. This slice still
            // spends the same global budget; spent steps are not refunded.
            let found = if share {
                let limit = self.step_limit.get();
                let slice = self.steps.get() + self.most_steps / 8;
                self.step_limit.set(limit.min(slice));
                let applied = self.apply(agenda, rule, f, depth).await;
                self.step_limit.set(limit);
                applied?
            } else {
                self.apply(agenda, rule, f, depth).await?
            };
            match found {
                Some(result) if verin_rewriting::is_complete(ctx, result)? => {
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
        // Once the original profile has failed, try a finite change of
        // coordinates. Never lose an earlier partial answer or record a
        // child rule as a replay of the whole change of variables.
        if share
            && !self.extensions_only.get()
            && self.domain == Domain::Real
            && !self.exhausted()
            && self.real_coordinate()?
        {
            let mark = self.citations.borrow().len();
            let mut answer = if variable_bits == 0 && !foreign {
                self.in_power_coordinate(agenda, f, depth).await
            } else if self.last_pass.get() {
                self.waves(agenda, f, depth).await
            } else {
                Ok(None)
            };
            if matches!(answer, Ok(None))
                && self.last_pass.get()
                && trig_normalize::has_circular_call(&on_variable)
                && !self.exhausted()
            {
                self.citations.borrow_mut().truncate(mark);
                answer = self.trig_normalized(agenda, f, depth).await;
            }
            match answer {
                Ok(Some(answer)) if verin_rewriting::is_complete(ctx, answer)? => {
                    for citation in &mut self.citations.borrow_mut()[mark..] {
                        citation.replay = None;
                    }
                    return Ok(Some(answer));
                }
                Ok(_)
                | Err(Error {
                    kind: ErrorKind::Undefined { .. },
                    ..
                }) => {
                    self.citations.borrow_mut().truncate(mark);
                }
                Err(error) => return Err(error),
            }
        }
        // Keep this move behind the original profile and its coordinate
        // retries. Inverse compositions are not identities on arbitrary
        // complex arguments and do not inherit a replay certificate.
        if share
            && self.last_pass.get()
            && self.domain == Domain::Real
            && !self.exhausted()
            && (self.integrator.method == crate::operation::Method::Rubi
                || matches!(ctx.view(f)?, NodeView::Call { function, .. } if function == BuiltinFunction::Multiply.id()))
            && ["arsinh", "artanh", "arcosh"].iter().any(|name| {
                ctx.registry()
                    .function(name)
                    .is_some_and(|head| on_variable.contains(&head))
            })
        {
            match self.inverse_wave_move(agenda, f, depth).await {
                Ok(Some(answer)) => return Ok(Some(answer)),
                Ok(None)
                | Err(Error {
                    kind: ErrorKind::Undefined { .. },
                    ..
                }) => {}
                Err(error) => return Err(error),
            }
        }
        if share
            && self.domain == Domain::Real
            && self.last_pass.get()
            && !self.neutral.get()
            && !self.fractional_candidate.get()
            && real_extensions().iter().any(|slot| eligible(slot))
        {
            self.fractional_candidate.set(true);
        }
        Ok(partial.map(|(result, cited)| {
            self.citations.borrow_mut().extend(cited);
            result
        }))
    }

    /// A residual is solved in its own coordinate, then evaluated at the
    /// argument by the caller; only a complete primitive can fill it.
    async fn residual(
        &self,
        agenda: &Agenda,
        f: Expr,
        at: Expr,
        depth: u32,
    ) -> Result<Option<Expr>, Error> {
        let ctx = self.ctx();
        // A substitution rule often turns its integrand into an ordinary
        // rational function. Try that exact algorithm before searching for
        // further reductions in the new coordinate.
        if at != self.variable() {
            let bare = match ctx.view(f)? {
                NodeView::Guarded { value, .. } => value,
                _ => f,
            };
            let mut dependence = Dependence::new(self.variable());
            if crate::reading::parameters(ctx, &mut dependence, bare)?.is_some()
                && let Some(value) = self.algorithms(f)?
                && verin_rewriting::is_complete(ctx, value)?
            {
                return Ok(Some(value));
            }
        }
        let mark = self.citations.borrow().len();
        if let Some(found) = agenda.solve(f, depth).await?
            && verin_rewriting::is_complete(self.ctx(), found)?
        {
            return Ok(Some(found));
        }
        self.citations.borrow_mut().truncate(mark);
        match self.algorithms(f)? {
            Some(found) if verin_rewriting::is_complete(self.ctx(), found)? => Ok(Some(found)),
            _ => Ok(None),
        }
    }

    /// `∫ f` by the rules, else by the algorithms; possibly partial. A rule
    /// that leaves an integral unevaluated does not preempt a complete
    /// answer from the algorithms; it is kept only if they have none.
    async fn anything(&self, agenda: &Agenda, f: Expr, depth: u32) -> Result<Option<Expr>, Error> {
        let ctx = self.ctx();
        let mark = self.citations.borrow().len();
        let found = agenda.solve(f, depth).await?;
        if let Some(value) = found
            && verin_rewriting::is_complete(ctx, value)?
        {
            return Ok(Some(value));
        }
        let cited: Vec<Citation> = self.citations.borrow_mut().drain(mark..).collect();
        let algorithm = self.algorithms(f)?;
        if let Some(value) = algorithm
            && verin_rewriting::is_complete(ctx, value)?
        {
            return Ok(Some(value));
        }
        if found.is_some() {
            self.citations.borrow_mut().extend(cited);
            return Ok(found);
        }
        Ok(algorithm)
    }

    fn algorithms(&self, f: Expr) -> Result<Option<Expr>, Error> {
        if let Some(&known) = self.algorithm_memo.borrow().get(&f) {
            return Ok(known);
        }
        if !self.charge()? {
            return Ok(None);
        }
        let algorithms = Integrator {
            ctx: self.ctx(),
            variable: self.variable(),
            method: crate::operation::Method::Algorithms,
            rubi_depth: crate::rubi::SEARCH_DEPTH,
            citations: Default::default(),
            partial_guards: None,
        };
        let (value, conditions) = match self.ctx().view(f)? {
            NodeView::Guarded { value, conditions } => (value, conditions.to_vec()),
            _ => (f, Vec::new()),
        };
        let mut found = algorithms.solve(value, 0)?;
        let complete = match found {
            Some(v) => verin_rewriting::is_complete(self.ctx(), v)?,
            None => false,
        };
        if !complete && self.coordinates.get() {
            match algorithms.change_coordinates(value, 0) {
                Ok(Some(answer)) if verin_rewriting::is_complete(self.ctx(), answer)? => {
                    found = Some(answer);
                }
                Ok(_)
                | Err(Error {
                    kind: ErrorKind::Undefined { .. },
                    ..
                }) => {}
                Err(error) => return Err(error),
            }
        }
        let found = if conditions.is_empty() {
            found
        } else {
            found
                .map(|answer| self.ctx().guarded(answer, &conditions))
                .transpose()?
        };
        self.algorithm_memo.borrow_mut().insert(f, found);
        Ok(found)
    }

    /// `rule` applied to `f`: the first match that passes every check.
    async fn apply(
        &self,
        agenda: &Agenda,
        rule: &'static CompiledRule<'static>,
        f: Expr,
        depth: u32,
    ) -> Result<Option<Expr>, Error> {
        let new_instances_only = self.extensions_only.get() && self.active.borrow().len() == 1;
        let mut state = State {
            ctx: self.ctx(),
            variable: self.variable(),
            bindings: vec![None; rule.names.len()],
            budget: MATCH_BUDGET,
            used_neutral: false,
            allow_neutral: self.neutral.get()
                && (!self.extensions_only.get() || rule.extension.is_some()),
        };
        let mut candidates = Vec::new();
        // Let the bounded matcher unwind before trying a child goal. Keep
        // its candidate order and the budget at each candidate: exhausting
        // the matcher after a successful candidate is not a search cutoff.
        let matched = match_pattern(&mut state, &rule.pattern, f, &mut |s| {
            if !new_instances_only || s.used_neutral {
                candidates.push((s.bindings.clone(), s.budget));
            }
            Ok(false)
        });
        for (bindings, remaining) in candidates {
            if self.exhausted() {
                self.starve();
                return Ok(None);
            }
            let mark = self.citations.borrow().len();
            match self.accept(agenda, rule, f, &bindings, depth).await {
                Ok(Some(value)) => {
                    if remaining == 0 {
                        self.cutoffs.set(self.cutoffs.get() + 1);
                    }
                    return Ok(Some(value));
                }
                // Specialization or substitution at the residual's
                // argument can make just this candidate undefined.
                Ok(None)
                | Err(Error {
                    kind: ErrorKind::Undefined { .. },
                    ..
                }) => {
                    self.citations.borrow_mut().truncate(mark);
                }
                Err(error) => return Err(error),
            }
        }
        // A later matching error matters only if no earlier candidate
        // was accepted, just as in the original continuation ordering.
        matched?;
        if state.budget == 0 {
            self.cutoffs.set(self.cutoffs.get() + 1);
        }
        Ok(None)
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
            match verin_rewriting::decide_condition(ctx, condition)?
                .where_defined(crate::DOMAIN_IS_ATTACHED)
            {
                Truth::True => {}
                Truth::False => return Ok(None),
                Truth::Unknown | Truth::UnknownWith(_) => {
                    match self.nonzero_parameter(condition)? {
                        Some(u) if self.nonzero.borrow().contains(&u) => {}
                        Some(u) if self.splits.get() < crate::operation::DEEPEST_CASE => {
                            nonzero.push(u)
                        }
                        _ => return Ok(None),
                    }
                }
            }
        }
        Ok(Some((fractional, nonzero)))
    }

    async fn accept(
        &self,
        agenda: &Agenda,
        rule: &'static CompiledRule<'static>,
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
                == Some(ctx.integer(verin_kernel::Integer::ONE)?)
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
            if p != Some(ctx.integer(verin_kernel::Integer::ONE)?) {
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
        let mut residuals = Vec::new();
        let previous = self.assuming(&nonzero);
        let value = self
            .replacement(
                agenda,
                replacement,
                body,
                log_parts.then_some(rule),
                depth,
                &mut residuals,
            )
            .await;
        self.nonzero.replace(previous);
        let Some(value) = value? else {
            return Ok(None);
        };
        // Both the pattern's region and every residual's guard travel
        // with the answer. Piecewise branches keep their own guards.
        let answer = ctx.guarded(value, &conditions)?;
        if self.domain == Domain::Real
            && let NodeView::Guarded { conditions, .. } = ctx.view(answer)?
            && region::incompatible_square_bounds(ctx, conditions)?
        {
            return Ok(None);
        }
        if ctx.recording() {
            let replay = (|| {
                if self.domain != Domain::Real {
                    return None;
                }
                Some(Rc::new(ReplayStep {
                    rule: verin_osr::data::integration_position(&rule.rule.id)?,
                    fractional,
                    nonzero: self
                        .nonzero
                        .borrow()
                        .iter()
                        .chain(&nonzero)
                        .copied()
                        .collect(),
                    integrand: f,
                    result: answer,
                    bindings: bindings.iter().copied().collect::<Option<Vec<_>>>()?,
                    residuals,
                }))
            })();
            self.citations
                .borrow_mut()
                .insert(mark, Citation { theorem, replay });
        }
        if nonzero.is_empty() {
            Ok(Some(answer))
        } else {
            self.split_nonzero(agenda, f, answer, &nonzero, depth)
                .await
                .map(Some)
        }
    }

    /// Build until the next unfilled residual. The static replacement can
    /// be walked again with that answer; the agenda never repeats a search
    /// merely to rebuild the term.
    async fn replacement(
        &self,
        agenda: &Agenda,
        replacement: TermBuilder<'_, '_, '_>,
        body: &Term,
        log_parts: Option<&CompiledRule<'_>>,
        depth: u32,
        residuals: &mut Vec<[Expr; 3]>,
    ) -> Result<Option<Expr>, Error> {
        let ctx = self.ctx();
        let mut answers = Vec::new();
        loop {
            let mut prior = answers.iter().copied();
            let mut next = None;
            let value = replacement.build(body, &mut |integrand, at| {
                if let Some(value) = prior.next() {
                    return Ok(Some(value));
                }
                // At p=1 the second factor is a power of exponent zero.
                // Use precisely the residual in the slit-plane lemma.
                let integrand = if let Some(rule) = log_parts {
                    let Term::Apply(_, factors) = rule.integrand else {
                        return Ok(None);
                    };
                    let pattern = TermBuilder {
                        bound: &rule.bound,
                        ..replacement
                    };
                    let Some(power) = pattern.build(&factors[0], &mut |_, _| Ok(None))? else {
                        return Ok(None);
                    };
                    power
                } else {
                    integrand
                };
                next = Some((integrand, at));
                Ok(None)
            })?;
            let Some((integrand, at)) = next else {
                return Ok(value);
            };
            let Some(primitive) = self.residual(agenda, integrand, at, depth + 1).await? else {
                return Ok(None);
            };
            if ctx.recording() {
                residuals.push([integrand, primitive, at]);
            }
            answers.push(if at == self.variable() {
                primitive
            } else {
                verin_rewriting::substitute(ctx, primitive, &[(self.variable(), at)])?
            });
        }
    }
}
