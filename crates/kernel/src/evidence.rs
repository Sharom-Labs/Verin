use crate::{Expr, OperationId, Value};

/// How strongly a result is vouched for, strongest first.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum EvidenceLevel {
    /// Lean's kernel accepted the proof.
    LeanCertified,
    /// Cedar's independent exact checker confirmed it for all values.
    CedarProved,
    /// Confirmed at sample points with guaranteed error bounds.
    NumericallyChecked,
    Inconclusive,
    Unsupported,
    Failed,
}

/// Identifies a registered certificate kind.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CertificateKindId(pub(crate) u16);

/// A certificate kind, registered by `cedar-checking`: its exact name and
/// the format version of its payload.
#[derive(Clone, Debug)]
pub struct CertificateKindDescriptor {
    pub name: String,
    pub format_version: u32,
}

/// The name of a theorem in Cedar's Lean library, such as
/// `Cedar.Rules.div_self`.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct RuleTheorem(pub String);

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
