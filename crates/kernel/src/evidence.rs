use crate::{Expr, Facts, FunctionId, OperationId, Value};

/// How strongly a result is vouched for, strongest first.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum EvidenceLevel {
    /// Lean's kernel accepted the proof.
    LeanCertified,
    /// Verin's independent exact checker confirmed it for all values.
    VerinProved,
    /// Confirmed at sample points with guaranteed error bounds.
    NumericallyChecked,
    Inconclusive,
    Unsupported,
    Failed,
}

/// Identifies a registered certificate kind.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CertificateKindId(pub(crate) u16);

/// A certificate kind, registered by `verin-checking`: its exact name and
/// the format version of its payload.
#[derive(Clone, Debug)]
pub struct CertificateKindDescriptor {
    pub name: String,
    pub format_version: u32,
}

/// The name of a theorem in Verin's Lean library, such as
/// `Verin.Rules.exponentOne`. Borrowed when the name is a constant (as rules
/// cite them), so recording a citation never allocates.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct RuleTheorem(pub std::borrow::Cow<'static, str>);

/// Evidence for one claim. Not an Expression: a small record whose
/// mathematical payload is expressions, kept exactly as produced.
#[derive(Clone, Debug, PartialEq)]
pub struct Certificate {
    pub kind: CertificateKindId,
    /// What is claimed, as a condition (for example `F.derivative(x).equal_to(f)`).
    pub claim: Expr,
    /// Factors, cofactors, intervals, witnesses: whatever the kind needs.
    pub payload: Vec<Expr>,
    /// Rule theorems the claim relies on.
    pub cites: Vec<RuleTheorem>,
}

/// One recorded step of a computation.
#[derive(Clone, Debug, PartialEq)]
pub struct Step {
    pub operation: OperationId,
    pub inputs: Vec<Value>,
    pub output: Value,
    /// The rule applied, if this step is a rewrite.
    pub rule: Option<RuleTheorem>,
    pub certificate: Option<Certificate>,
}

/// A construction as the kernel reports it to a [`Recorder`](crate::Recorder):
/// [`ConstructionStep`] borrowed from the construction in progress, so
/// reporting one allocates nothing. A recorder keeps what it needs
/// (see [`to_step`](Self::to_step)).
#[derive(Clone, Copy, Debug)]
pub struct ConstructionRecord<'a> {
    pub function: FunctionId,
    pub arguments: &'a [Expr],
    pub output: Expr,
    pub conditions: &'a [Expr],
    pub assumed: &'a [(Expr, Facts)],
    pub theorems: &'a [RuleTheorem],
}

impl ConstructionRecord<'_> {
    /// The owned step.
    pub fn to_step(&self) -> ConstructionStep {
        ConstructionStep {
            function: self.function,
            arguments: self.arguments.to_vec(),
            output: self.output,
            conditions: self.conditions.to_vec(),
            assumed: self.assumed.to_vec(),
            theorems: self.theorems.to_vec(),
        }
    }
}

impl ConstructionStep {
    /// The step as a recorder receives it (to replay a kept step).
    pub fn as_record(&self) -> ConstructionRecord<'_> {
        ConstructionRecord {
            function: self.function,
            arguments: &self.arguments,
            output: self.output,
            conditions: &self.conditions,
            assumed: &self.assumed,
            theorems: &self.theorems,
        }
    }
}

/// One recorded construction: a rule turned `function(arguments)` into
/// `output`, citing `theorems`. Recorded only when the rule cited at least
/// one theorem (see [`Construction::cite`](crate::Construction::cite)).
///
/// The input is kept as the function and its arguments as given (guards
/// stripped), never as a node: an input such as `x * x` is not canonical, so
/// it is never interned. `function(arguments) = output` holds wherever the
/// input is defined, `conditions` hold, and the `assumed` facts hold.
#[derive(Clone, Debug, PartialEq)]
pub struct ConstructionStep {
    pub function: FunctionId,
    pub arguments: Vec<Expr>,
    pub output: Expr,
    /// Conditions the rule required (`x ≠ 0` for `x * x^-1 → 1`).
    pub conditions: Vec<Expr>,
    /// Facts the rule saw only because it ran inside
    /// [`Ctx::with_assumed_facts`](crate::Ctx::with_assumed_facts) (as
    /// `.assume` rebuilds), in canonical order of the expressions; empty
    /// outside such a scope.
    pub assumed: Vec<(Expr, Facts)>,
    pub theorems: Vec<RuleTheorem>,
}
