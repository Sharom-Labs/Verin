//! The kernel: nodes and the workspace store, construction and guards, fact
//! slots, `Ctx` and its dispatch table, evidence levels, and the certificate
//! record. It holds no mathematics.
//!
//! # How the pieces fit
//!
//! - A [`Workspace`] owns every interned node, the symbol table, and the
//!   current generation. Values are [`Expr`] handles: plain 64-bit values
//!   (workspace, generation, index) that are `Copy` and never freed one by
//!   one. A handle from an older generation is rejected.
//! - A [`Registry`] is built once at startup. Every crate above the kernel
//!   contributes through a `register(&mut RegistryBuilder)` function:
//!   functions and their construction rules, operations, fact slots,
//!   function properties, certificate kinds, and checkers. Nothing above the
//!   kernel is compiled against another area: calls go through [`Ctx::call`].
//! - [`Ctx`] is the handle every engine function receives: the settings in
//!   effect, the [`Run`](verin_execution::Run) (limits, cancellation), the
//!   recording hook, and access to the workspace.
//! - Construction ([`Ctx::construct`]) runs the generic canonical forms
//!   (associative flattening, commutative sorting, identity removal), then the
//!   function's registered rule, computes build-time facts, interns the node,
//!   and floats guards up. Rules never see guards; facts implied by
//!   conditions reach them only inside [`Ctx::with_assumed_facts`], the
//!   scoped view `.assume` rebuilds under.
//! - A symbol's declared domain is interpreted by the domain-facts hook
//!   ([`RegistryBuilder::domain_facts`]) that the sets crate registers.
//!
//! Ordering and hashing depend only on structure, never on creation order, so
//! results are identical on any number of threads.

mod budget;
mod cache;
mod construction;
mod cost;
mod ctx;
mod decorations;
mod error;
mod evidence;
mod facts;
mod function;
mod handle;
mod handles;
mod hash;
mod id_map;
mod incomplete;
mod node;
mod pending;
mod registry;
mod report;
mod settings;
mod store;
pub use verin_execution::{
    MAX_CONTAINER_DEPTH, MAX_EXPRESSION_DEPTH, on_engine_stack, on_host_stack,
};
mod symbol;
mod value;
mod workspace;

pub use budget::Budget;
pub use cache::{Checkpoints, Compute, ResultCache};
pub use construction::{Construction, RuleOutcome};
pub use cost::{Cost, CostFunction};
pub use ctx::{
    ArgumentScope, BINDER_NAMES, CanonicalPolynomialCalls, ComplexProducts, Ctx, SymbolScope,
    UnitProducts,
};
pub use decorations::{Decorations, Mark};
pub use error::{Error, ErrorKind, IncompletePart};
pub use evidence::{
    Certificate, CertificateKindDescriptor, CertificateKindId, ConstructionRecord,
    ConstructionStep, EvidenceLevel, RuleTheorem, Step,
};
pub use facts::{
    ApplicationFactsHook, DomainFact, DomainFactsHook, FactBits, FactSlotDescriptor, FactSlotHook,
    FactSlotId, FactValue, Facts, Shape, StandardDomain,
};
pub use function::{
    BuiltinFunction, Commutativity, ConstructRule, DEFINED_WITH_ARGUMENTS, Definedness, FactsRule,
    FunctionDescriptor, FunctionId, FunctionProperties, Identity, SymbolBinding, TOTAL,
};
pub use handle::{Expr, WorkspaceId};
#[doc(hidden)]
pub use hash::SHORT_HASHES;
pub use id_map::{IdHash, IdHasher, IdMap, IdSet};
#[doc(hidden)]
pub use incomplete::{IncompleteBest, IncompleteLimit, register_incomplete_best};
pub use node::{NodeKind, NodeView};
pub use pending::{PendingId, PendingSpec};
pub use registry::{
    Checker, FormulaHook, GuardRewriteHead, Implementation, KeepDefinedness, NotationMetadata,
    OperationId, OperationRecording, PropertyKey, PropertyValue, Recorder, RegistrationError,
    Registry, RegistryBuilder, StaticCatalogueIndex, StaticNotation, StaticNotations,
    static_row_count,
};
pub use report::{Report, ReportEvidence, ReportStep};
pub use settings::{Rounding, Settings};
pub use symbol::{FreshOrigin, SymbolDefinition, SymbolId, SymbolOptions};
pub use value::{Truth, Value};
/// Re-exported so generated API code can name them without depending on
/// `verin-arithmetic` directly.
pub use verin_arithmetic::{Integer, ParseIntegerError, Rational};
pub use workspace::Workspace;
