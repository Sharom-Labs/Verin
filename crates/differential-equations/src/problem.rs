//! Equations and their answers, as plain data.

use std::cell::Cell;

use verin_kernel::{BuiltinFunction as F, Ctx, Error, Expr, SymbolOptions, Truth};

use crate::build;
use crate::check::{self, Certificate, Verdict};
use crate::pieces;
use crate::reading::Constant;
use crate::services::Services;
use crate::special::NamedForm;

/// `left = 0` in the unknown function `y(x)`.
///
/// The derivatives are symbols: `jets[0]` stands for `y`, `jets[i]` for its
/// derivative of order `i`. Everything else in `left` is a parameter.
#[derive(Clone, Debug)]
pub struct Equation {
    pub x: Expr,
    pub jets: Vec<Expr>,
    pub left: Expr,
    /// Where `left` is defined, as conditions on `x` and the jets.
    pub conditions: Vec<Expr>,
}

impl Equation {
    pub fn new(ctx: &Ctx<'_>, x: Expr, jets: &[Expr], left: Expr) -> Result<Self, Error> {
        let mut conditions = Vec::new();
        let left = build::unguard(ctx, left, &mut conditions)?;
        let mut jets = jets.to_vec();
        while let [.., highest] = jets.as_slice()
            && jets.len() > 1
            && !build::mentions(ctx, left, *highest)?
        {
            jets.pop();
        }
        if jets.is_empty() {
            return Err(crate::internal(
                "an equation needs a symbol for the unknown",
            ));
        }
        Ok(Equation {
            x,
            jets,
            left,
            conditions,
        })
    }

    pub fn order(&self) -> usize {
        self.jets.len() - 1
    }

    pub fn y(&self) -> Expr {
        self.jets[0]
    }

    /// The symbol of the highest derivative.
    pub fn highest(&self) -> Expr {
        self.jets[self.jets.len() - 1]
    }

    /// `x` and the unknown function are real.
    pub fn is_real(&self, ctx: &Ctx<'_>) -> Result<bool, Error> {
        Ok(build::is_real(ctx, self.x)? && build::is_real(ctx, self.y())?)
    }

    /// Whether `e` is free of `y` and its derivatives.
    pub fn is_free_of_unknown(&self, ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
        for &jet in &self.jets {
            if build::mentions(ctx, e, jet)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Relation {
    /// `y = value`.
    Explicit(Expr),
    /// `e(x, y, constants) = 0`, which defines `y(x)` near each point
    /// where `∂e/∂y ≠ 0`.
    Implicit(Expr),
    /// The curve `(x, y)` of a parameter, a function of `x` near each
    /// point where the derivative of `x` is not zero.
    Parametric { parameter: Expr, x: Expr, y: Expr },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// As many independent constants as the order of the equation.
    General,
    /// Lost by a step to the general family, such as a division: a zero of
    /// the divisor, or an envelope.
    Singular,
    /// Fewer constants, without a claim how it relates to the others.
    Particular,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Method {
    Separable,
    LinearFirstOrder,
    Bernoulli,
    Exact,
    IntegratingFactor,
    Homogeneous,
    ShiftedHomogeneous,
    AffineArgument,
    /// Where two values of `y'` are equal, or a factor without `y'` is zero.
    Discriminant,
    Clairaut,
    Lagrange,
    Riccati,
    Symmetry,
    ConstantCoefficients,
    Euler,
    RationalCoefficients,
    Kovacic,
    VariationOfParameters,
    MissingUnknown,
    MissingVariable,
    FirstIntegral,
    Scaling,
    LinearSystem,
    PowerSeries,
}

/// A family of solutions.
#[derive(Clone, Debug)]
pub struct Family {
    pub relation: Relation,
    /// The symbols of its arbitrary constants.
    pub constants: Vec<Expr>,
    /// It solves the equation where all of these hold, on each connected
    /// part separately: the constants may differ from part to part.
    pub conditions: Vec<Expr>,
    /// The conditions among them that tell it from the other cases of its
    /// method, such as `a ≠ 0` beside `a = 0`. The cases together cover
    /// every value of the parameters.
    pub case: Vec<Expr>,
    pub kind: Kind,
    pub method: Method,
    /// What the check found; `None` before it.
    pub certificate: Option<Box<Certificate>>,
}

impl Family {
    pub fn new(relation: Relation, constants: &[Expr], kind: Kind, method: Method) -> Self {
        Family {
            relation,
            constants: constants.to_vec(),
            conditions: Vec::new(),
            case: Vec::new(),
            kind,
            method,
            certificate: None,
        }
    }

    pub fn explicit(value: Expr, constants: &[Expr], kind: Kind, method: Method) -> Self {
        Self::new(Relation::Explicit(value), constants, kind, method)
    }

    /// One case of a method that looks at all of them.
    pub(crate) fn in_case(mut self, case: &[Expr]) -> Self {
        self = self.with_conditions(case);
        self.case.extend_from_slice(case);
        self
    }

    pub fn with_conditions(mut self, conditions: &[Expr]) -> Self {
        for condition in conditions {
            if !self.conditions.contains(condition) {
                self.conditions.push(*condition);
            }
        }
        self
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Outcome {
    Solved,
    /// The equation does not have the form the method needs.
    NotApplicable,
    /// It has the form, and a step did not succeed.
    NotFound(&'static str),
    /// The method proves that there is no solution of its kind.
    NoneExists(&'static str),
    /// A candidate does not solve the equation.
    Refuted,
    /// A candidate that the check could not decide; it is in
    /// [`Answer::unproved`].
    NotProved,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Attempt {
    pub method: Method,
    pub outcome: Outcome,
}

/// Whether the families are all solutions.
#[derive(Clone, Debug, PartialEq)]
pub enum Completeness {
    /// Every solution, on an interval where the listed expressions do not
    /// vanish and the formulas are defined, is in one of the families
    /// there. The constants may differ between two such intervals.
    Complete { nonzero: Vec<Expr> },
    /// Others may exist.
    NotProved,
}

impl Completeness {
    /// Two parts of an answer together.
    pub fn and(self, other: Self) -> Self {
        match (self, other) {
            (Self::Complete { mut nonzero }, Self::Complete { nonzero: others }) => {
                for e in others {
                    if !nonzero.contains(&e) {
                        nonzero.push(e);
                    }
                }
                Self::Complete { nonzero }
            }
            _ => Self::NotProved,
        }
    }
}

/// Solutions of a linear equation in functions with a name, on a region.
///
/// The change of the variable `form` was checked as an identity between
/// rational functions. That the named functions solve their equations is a
/// theorem about them, which this check relies on.
#[derive(Clone, Debug)]
pub struct SpecialFamily {
    /// Solutions, not yet multiplied by constants.
    pub functions: Vec<Expr>,
    /// They are as many as the order and independent, so that every
    /// solution on an interval in the region is a combination of them.
    pub is_basis: bool,
    pub conditions: Vec<Expr>,
    /// Polynomials in the parameters that must not vanish.
    pub nonzero: Vec<Expr>,
    pub form: NamedForm<Constant>,
}

#[derive(Clone, Debug)]
pub struct Answer {
    /// Each one passed the check.
    pub families: Vec<Family>,
    /// Solutions in Airy, Bessel, and hypergeometric functions. They are
    /// looked for when no basis of Liouvillian ones was found.
    pub special: Vec<SpecialFamily>,
    /// Candidates that the check neither proved nor refuted.
    pub unproved: Vec<Family>,
    pub completeness: Completeness,
    /// What was tried, in order.
    pub attempts: Vec<Attempt>,
}

impl Default for Answer {
    fn default() -> Self {
        Answer {
            families: Vec::new(),
            special: Vec::new(),
            unproved: Vec::new(),
            completeness: Completeness::NotProved,
            attempts: Vec::new(),
        }
    }
}

impl Answer {
    pub fn is_solved(&self) -> bool {
        !self.families.is_empty()
    }

    /// Adds a checked family, unless one is there that is the same up to
    /// the names of the constants and has no condition that it lacks.
    pub(crate) fn add(&mut self, ctx: &Ctx<'_>, family: Family) -> Result<(), Error> {
        for known in &self.families {
            if known.constants.len() != family.constants.len() {
                continue;
            }
            let mut names: Vec<(Expr, Expr)> = Vec::new();
            for (own, other) in family.constants.iter().zip(&known.constants) {
                if own != other {
                    names.push((*own, *other));
                }
            }
            let renamed = |e: Expr| build::substitute(ctx, e, &names);
            let mut same = true;
            let pairs = pieces::formulas(family.relation)
                .into_iter()
                .zip(pieces::formulas(known.relation));
            for (own, other) in pairs {
                same = same && renamed(own)? == Some(other);
            }
            if !same
                || std::mem::discriminant(&family.relation)
                    != std::mem::discriminant(&known.relation)
            {
                continue;
            }
            let mut conditions = Vec::new();
            for condition in &family.conditions {
                conditions.extend(renamed(*condition)?);
            }
            if known.conditions.iter().all(|c| conditions.contains(c)) {
                return Ok(());
            }
        }
        self.families.push(family);
        Ok(())
    }

    pub fn has_general(&self) -> bool {
        self.families
            .iter()
            .any(|family| family.kind == Kind::General)
    }
}

/// Candidates of one method, before the check.
#[derive(Clone, Debug)]
pub struct Candidates {
    pub families: Vec<Family>,
    /// The method's argument that the families are all solutions, if each
    /// passes the check.
    pub completeness: Completeness,
}

impl Candidates {
    pub fn of(families: Vec<Family>) -> Self {
        Candidates {
            families,
            completeness: Completeness::NotProved,
        }
    }

    /// With the claim that there are no others where `nonzero` holds.
    pub fn complete(families: Vec<Family>, nonzero: Vec<Expr>) -> Self {
        Candidates {
            families,
            completeness: Completeness::Complete { nonzero },
        }
    }
}

/// What a method returns: candidates, or why there are none.
pub type Found = Result<Candidates, Outcome>;

/// What the methods share during one call.
pub struct Solver<'a, 'w> {
    pub ctx: &'a Ctx<'w>,
    pub services: &'a dyn Services,
    /// The index of the next fresh symbol.
    next: Cell<u32>,
    /// How deep a method has called the solver again.
    pub depth: Cell<u32>,
}

/// The most candidates kept that the check could not decide.
const UNPROVED: usize = 16;

/// The most nested calls of the solver for a transformed equation.
pub const DEPTH: u32 = 3;

impl<'a, 'w> Solver<'a, 'w> {
    /// `first_symbol` is the first local index free for fresh symbols in
    /// the running operation.
    pub fn new(ctx: &'a Ctx<'w>, services: &'a dyn Services, first_symbol: u32) -> Self {
        Solver {
            ctx,
            services,
            next: Cell::new(first_symbol),
            depth: Cell::new(0),
        }
    }

    /// A new symbol, real if `real` and complex otherwise.
    pub fn symbol(&self, real: bool) -> Result<Expr, Error> {
        let index = self.next.get();
        self.next.set(index + 1);
        let domain = if real {
            Some(build::call(self.ctx, "Reals", &[])?)
        } else {
            None
        };
        self.ctx.fresh_symbol(
            index,
            SymbolOptions {
                domain,
                ..SymbolOptions::default()
            },
        )
    }

    pub fn symbols(&self, count: usize, real: bool) -> Result<Vec<Expr>, Error> {
        (0..count).map(|_| self.symbol(real)).collect()
    }

    /// An antiderivative whose derivative the check can follow, or the
    /// unevaluated integral: a formula in many roots can be right and still
    /// keep a solution from being proved.
    pub fn antiderivative(&self, integrand: Expr, x: Expr) -> Result<Expr, Error> {
        let ctx = self.ctx;
        let found = self.services.integrate(ctx, integrand, x)?;
        if !build::piecewise_parts(ctx, found)?.is_empty()
            || build::is_call(ctx, found, "integral")?
        {
            return Ok(found);
        }
        let is_followed = || -> Result<bool, Error> {
            let value = build::unguard(ctx, found, &mut Vec::new())?;
            let rate = build::derivative(ctx, value, x)?;
            let rest =
                build::unguard(ctx, build::subtract(ctx, rate, integrand)?, &mut Vec::new())?;
            Ok(build::is_zero(ctx, rest)?
                || matches!(check::vanishing(ctx, rest)?, check::Vanishing::Under { .. }))
        };
        match is_followed() {
            Ok(true) => Ok(found),
            Ok(false) => build::call(ctx, "integral", &[integrand, x]),
            Err(error) if crate::is_recoverable(&error) => {
                build::call(ctx, "integral", &[integrand, x])
            }
            Err(error) => Err(error),
        }
    }

    /// Whether `e` is zero wherever it is defined, as far as this is
    /// proved.
    pub fn is_zero(&self, e: Expr) -> Result<bool, Error> {
        if build::is_zero(self.ctx, e)? {
            return Ok(true);
        }
        match check::vanishing(self.ctx, e) {
            Ok(check::Vanishing::Under { conditions, .. }) if conditions.is_empty() => {
                return Ok(true);
            }
            Ok(_) => {}
            Err(error) if crate::is_recoverable(&error) => {}
            Err(error) => return Err(error),
        }
        Ok(self.services.is_zero(self.ctx, e)? == Truth::True)
    }

    /// Runs `body` one level deeper, or returns `None` at the limit.
    pub fn deeper<R>(&self, body: impl FnOnce() -> Result<R, Error>) -> Result<Option<R>, Error> {
        if self.depth.get() >= DEPTH {
            return Ok(None);
        }
        self.depth.set(self.depth.get() + 1);
        let result = body();
        self.depth.set(self.depth.get() - 1);
        result.map(Some)
    }

    /// Checks the candidates of `method` and files them in `answer`.
    /// Returns whether something was proved.
    pub fn accept(
        &self,
        equation: &Equation,
        method: Method,
        found: Found,
        answer: &mut Answer,
    ) -> Result<bool, Error> {
        let candidates = match found {
            Ok(candidates) => candidates,
            Err(outcome) => {
                answer.attempts.push(Attempt { method, outcome });
                return Ok(false);
            }
        };
        let (mut proved, mut all) = (false, true);
        let mut exceptions = Vec::new();
        let mut cases = Vec::new();
        let mut outcome = Outcome::NotFound("no candidate");
        let pieces = match pieces::split(self, equation, candidates.families) {
            Ok(pieces) => pieces,
            Err(error) if crate::is_recoverable(&error) => {
                let outcome = Outcome::NotFound("the cases of a candidate are out of reach");
                answer.attempts.push(Attempt { method, outcome });
                return Ok(false);
            }
            Err(error) => return Err(error),
        };
        for mut family in pieces {
            match check::verify(self, equation, &family)? {
                Verdict::Holds(certificate) => {
                    family.conditions.clone_from(&certificate.conditions);
                    family.certificate = Some(certificate);
                    all &= self.add_exceptions(equation, &family, &mut exceptions, &mut cases)?;
                    answer.add(self.ctx, family)?;
                    proved = true;
                }
                Verdict::Fails => {
                    all = false;
                    outcome = Outcome::Refuted;
                }
                Verdict::NotProved => {
                    all = false;
                    outcome = Outcome::NotProved;
                    if answer.unproved.len() < UNPROVED {
                        answer.unproved.push(family);
                    }
                }
            }
        }
        if proved {
            outcome = Outcome::Solved;
            if all
                && answer.completeness == Completeness::NotProved
                && self.cases_cover_the_line(&cases)?
                && let Completeness::Complete { nonzero } = candidates.completeness
            {
                for e in nonzero {
                    build::add_nonzero(self.ctx, &mut exceptions, e)?;
                }
                answer.completeness = Completeness::Complete {
                    nonzero: exceptions,
                };
            }
        }
        answer.attempts.push(Attempt { method, outcome });
        Ok(proved)
    }

    /// Adds what depends on parameters alone and must not vanish for the
    /// formula of `family` to exist, such as `a - 1` for `x/(a - 1)`: the
    /// equation has other solutions there. The signs of parameters that a
    /// general family needs are a case in `cases`. Returns `false` when a
    /// condition on the parameters is of another form.
    fn add_exceptions(
        &self,
        equation: &Equation,
        family: &Family,
        exceptions: &mut Vec<Expr>,
        cases: &mut Vec<Vec<Expr>>,
    ) -> Result<bool, Error> {
        let ctx = self.ctx;
        let mut divisors = Vec::new();
        match family.relation {
            Relation::Explicit(e) | Relation::Implicit(e) => {
                build::divisors(ctx, e, &mut divisors)?;
            }
            Relation::Parametric { x, y, .. } => {
                build::divisors(ctx, x, &mut divisors)?;
                build::divisors(ctx, y, &mut divisors)?;
            }
        }
        let is_fixed = |e: Expr| -> Result<bool, Error> {
            for &constant in &family.constants {
                if build::mentions(ctx, e, constant)? {
                    return Ok(false);
                }
            }
            Ok(!pieces::moves(self, equation, family, e)?)
        };
        let mut all = true;
        let mut signs = Vec::new();
        for &condition in &family.conditions {
            // The other pieces have the other values of the parameters.
            if family.case.contains(&condition) || !is_fixed(condition)? {
                continue;
            }
            if let Some(&[a, b]) = build::arguments_of(ctx, condition, F::NotEqual)? {
                divisors.push(build::subtract(ctx, a, b)?);
                continue;
            }
            // `difference ≥ 0` or `difference > 0`.
            let mut sign = None;
            for (relation, is_above, is_strict) in [
                (F::GreaterOrEqual, true, false),
                (F::Greater, true, true),
                (F::LessOrEqual, false, false),
                (F::Less, false, true),
            ] {
                if let Some(&[a, b]) = build::arguments_of(ctx, condition, relation)? {
                    let (a, b) = if is_above { (a, b) } else { (b, a) };
                    sign = Some((build::subtract(ctx, a, b)?, is_strict));
                }
            }
            match sign {
                Some((difference, is_strict)) => {
                    if is_strict {
                        divisors.push(difference);
                    }
                    signs.push(difference);
                }
                None => all = false,
            }
        }
        if family.kind == Kind::General {
            cases.push(signs);
        }
        for e in divisors {
            if is_fixed(e)? {
                build::add_nonzero(ctx, exceptions, e)?;
            }
        }
        Ok(all)
    }

    /// Whether every value of the parameters is in one of the cases, each a
    /// list of expressions that are not negative there: one case without a
    /// condition, or two with opposite ones.
    fn cases_cover_the_line(&self, cases: &[Vec<Expr>]) -> Result<bool, Error> {
        if cases.is_empty() || cases.iter().any(Vec::is_empty) {
            return Ok(true);
        }
        for (index, case) in cases.iter().enumerate() {
            let &[sign] = case.as_slice() else { continue };
            for other in &cases[index + 1..] {
                if let &[other] = other.as_slice()
                    && self.is_zero(build::add(self.ctx, &[sign, other])?)?
                {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }
}
