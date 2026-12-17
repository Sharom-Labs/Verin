use crate::handles::Handles;
use crate::{Ctx, Expr, FunctionId};

/// What a construction rule sees: the context, the function, and the
/// arguments in generic canonical form with guards stripped.
pub struct Construction<'c, 'w> {
    pub(crate) ctx: &'c Ctx<'w>,
    pub(crate) function: FunctionId,
    pub(crate) arguments: Handles,
    pub(crate) guards: Handles,
    /// Whether citations are kept (recording is on); see [`Self::cite`].
    pub(crate) recording: bool,
    /// Behind a cell so a rule can cite while it borrows its arguments.
    pub(crate) cited: std::cell::RefCell<Vec<&'static str>>,
}

impl<'c, 'w> Construction<'c, 'w> {
    pub fn ctx(&self) -> &'c Ctx<'w> {
        self.ctx
    }

    pub fn function(&self) -> FunctionId {
        self.function
    }

    pub fn arguments(&self) -> &[Expr] {
        self.arguments.as_slice()
    }

    /// Records a condition the result needs to be defined, such as `x ≠ 0`
    /// when `x/x` becomes `1`. Attached to the result as a guard.
    pub fn require(&mut self, condition: Expr) {
        self.guards.push(condition);
    }

    /// Reports that this rule's decision relies on a theorem of Cedar's Lean
    /// library, by full name (`Cedar.Rules.exponentOne`). When recording is
    /// on, the construction is recorded as one step citing every theorem its
    /// rule cited; otherwise this is a single branch and nothing is kept.
    #[inline]
    pub fn cite(&self, theorem: &'static str) {
        if self.recording {
            self.cited.borrow_mut().push(theorem);
        }
    }

    /// Whether [`cite`](Self::cite) keeps citations, for rules that would do
    /// extra work only to describe a step.
    pub fn recording(&self) -> bool {
        self.recording
    }
}

/// A construction rule's decision.
#[derive(Clone, Debug)]
pub enum RuleOutcome {
    /// Intern the node as is.
    Keep,
    /// The result is this value (already constructed).
    Replace(Expr),
    /// Same function, new arguments: canonical form and the rule run again.
    Rebuild(Vec<Expr>),
}
