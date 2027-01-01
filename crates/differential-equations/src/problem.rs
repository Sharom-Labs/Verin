//! Equations and their answers, as plain data.

use std::cell::Cell;

use verin_kernel::{BuiltinFunction as F, Ctx, Error, Expr, SymbolOptions, Truth};

use crate::build;
use crate::check::{self, Certificate, Verdict};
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
            kind,
            method,
            certificate: None,
        }
    }

    pub fn explicit(value: Expr, constants: &[Expr], kind: Kind, method: Method) -> Self {
        Self::new(Relation::Explicit(value), constants, kind, method)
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
        let mut outcome = Outcome::NotFound("no candidate");
        for mut family in candidates.families {
            match check::verify(self, equation, &family)? {
                Verdict::Holds(certificate) => {
                    family.conditions.clone_from(&certificate.conditions);
                    family.certificate = Some(certificate);
                    all &= self.add_exceptions(equation, &family, &mut exceptions)?;
                    let known = answer
                        .families
                        .iter()
                        .any(|other| other.relation == family.relation);
                    if !known {
                        answer.families.push(family);
                    }
                    proved = true;
                }
                Verdict::Fails => {
                    all = false;
                    outcome = Outcome::Refuted;
                }
                Verdict::NotProved => {
                    all = false;
                    outcome = Outcome::NotProved;
                    answer.unproved.push(family);
                }
            }
        }
        if proved {
            outcome = Outcome::Solved;
            if all && answer.completeness == Completeness::NotProved {
                answer.completeness = candidates.completeness;
                if let Completeness::Complete { nonzero } = &mut answer.completeness {
                    for e in exceptions {
                        if !nonzero.contains(&e) {
                            nonzero.push(e);
                        }
                    }
                }
            }
        }
        answer.attempts.push(Attempt { method, outcome });
        Ok(proved)
    }

    /// Adds what depends on parameters alone and must not vanish for the
    /// formula of `family` to exist, such as `a - 1` for `x/(a - 1)`: the
    /// equation has other solutions there. Returns `false` when a condition
    /// on the parameters is not of this form, or not the sign of something,
    /// for which there are other cases.
    fn add_exceptions(
        &self,
        equation: &Equation,
        family: &Family,
        exceptions: &mut Vec<Expr>,
    ) -> Result<bool, Error> {
        let ctx = self.ctx;
        let mut moving = family.constants.clone();
        moving.push(equation.x);
        moving.extend(&equation.jets);
        let mut divisors = Vec::new();
        match family.relation {
            Relation::Explicit(e) | Relation::Implicit(e) => {
                build::divisors(ctx, e, &mut divisors)?;
            }
            Relation::Parametric { parameter, x, y } => {
                moving.push(parameter);
                build::divisors(ctx, x, &mut divisors)?;
                build::divisors(ctx, y, &mut divisors)?;
            }
        }
        let is_fixed = |e: Expr| -> Result<bool, Error> {
            for &symbol in &moving {
                if build::mentions(ctx, e, symbol)? {
                    return Ok(false);
                }
            }
            Ok(true)
        };
        let mut all = true;
        for &condition in &family.conditions {
            if !is_fixed(condition)? {
                continue;
            }
            if let Some(&[a, b]) = build::arguments_of(ctx, condition, F::NotEqual)? {
                divisors.push(build::subtract(ctx, a, b)?);
            } else {
                let mut is_sign = false;
                for relation in [F::GreaterOrEqual, F::Greater, F::LessOrEqual, F::Less] {
                    is_sign = is_sign || build::arguments_of(ctx, condition, relation)?.is_some();
                }
                all &= is_sign;
            }
        }
        for e in divisors {
            if is_fixed(e)?
                && build::decide(ctx, build::nonzero(ctx, e)?)? != Truth::True
                && !exceptions.contains(&e)
            {
                exceptions.push(e);
            }
        }
        Ok(all)
    }
}
