use std::cmp::Ordering;
use std::sync::Arc;

use cedar_arithmetic::{Integer, Rational};
use cedar_execution::{Interrupt, Run};

use crate::{
    BuiltinFunction, Error, Expr, Facts, FactSlotId, FunctionId, NodeView, OperationId,
    PendingSpec, PropertyKey, PropertyValue, Recorder, Registry, Settings, Step, SymbolOptions,
    Value, Workspace,
};

/// The handle every engine function receives.
///
/// Carries the workspace, the settings in effect (immutable, shared), the
/// [`Run`] (limits and cancellation), and the recording hook. Engine code
/// never reads ambient state: everything comes through here.
pub struct Ctx<'w> {
    workspace: &'w Workspace,
    settings: Arc<Settings>,
    run: &'w Run,
    recorder: Option<Arc<dyn Recorder>>,
    /// Content key of the operation invocation in progress, from which fresh
    /// symbols derive their identity.
    invocation: u128,
}

impl<'w> Ctx<'w> {
    pub(crate) fn new(workspace: &'w Workspace, settings: Arc<Settings>, run: &'w Run) -> Ctx<'w> {
        Ctx { workspace, settings, run, recorder: None, invocation: 0 }
    }

    pub fn workspace(&self) -> &'w Workspace {
        self.workspace
    }

    pub fn registry(&self) -> &'w Registry {
        self.workspace.registry()
    }

    pub fn settings(&self) -> &Arc<Settings> {
        &self.settings
    }

    pub fn run(&self) -> &'w Run {
        self.run
    }

    /// Stops the computation if it was cancelled or hit a limit.
    pub fn check(&self) -> Result<(), Interrupt> {
        self.run.check()
    }

    /// Runs `body` with different settings (a nested scope).
    pub fn with_settings<R>(&self, settings: Arc<Settings>, body: impl FnOnce(&Ctx<'w>) -> R) -> R {
        let inner = Ctx {
            workspace: self.workspace,
            settings,
            run: self.run,
            recorder: self.recorder.clone(),
            invocation: self.invocation,
        };
        body(&inner)
    }

    // Reading nodes.

    pub fn view(&self, e: Expr) -> Result<NodeView<'w>, Error> {
        todo!("{e:?}")
    }

    pub fn facts(&self, e: Expr) -> Result<&'w Facts, Error> {
        todo!("{e:?}")
    }

    /// Canonical structural order: depends only on structure, never on
    /// creation order or thread scheduling.
    pub fn compare(&self, a: Expr, b: Expr) -> Ordering {
        todo!("{a:?} {b:?}")
    }

    /// A stable 128-bit hash of the structure: the same on every run and
    /// machine for the same engine build. Used for cache keys.
    pub fn content_hash(&self, e: Expr) -> u128 {
        todo!("{e:?}")
    }

    // Building leaves.

    pub fn integer(&self, value: Integer) -> Result<Expr, Error> {
        todo!("{value:?}")
    }

    pub fn rational(&self, value: Rational) -> Result<Expr, Error> {
        todo!("{value:?}")
    }

    /// Returns the symbol with this name and decorations, creating it if new.
    /// Raises `NameConflict` if it exists with a different domain.
    pub fn symbol(&self, name: &str, options: SymbolOptions) -> Result<Expr, Error> {
        todo!("{name} {options:?}")
    }

    /// A symbol whose identity derives from the current invocation and
    /// `local_index`: identical calls give identical fresh symbols anywhere,
    /// and no global counter exists.
    pub fn fresh_symbol(&self, local_index: u32, options: SymbolOptions) -> Result<Expr, Error> {
        todo!("{local_index} {options:?} {}", self.invocation)
    }

    pub fn function_value(&self, function: FunctionId) -> Result<Expr, Error> {
        todo!("{function:?}")
    }

    pub fn slot(&self, index: u32) -> Result<Expr, Error> {
        todo!("{index}")
    }

    pub fn lambda(&self, arity: u32, body: Expr) -> Result<Expr, Error> {
        todo!("{arity} {body:?}")
    }

    // Construction.

    /// Builds `function(arguments)`: generic canonical form, then the
    /// function's registered rule, then facts and fact slots, then interning,
    /// then guards floated up from the arguments.
    pub fn construct(&self, function: FunctionId, arguments: &[Expr]) -> Result<Expr, Error> {
        todo!("{function:?} {arguments:?}")
    }

    pub fn construct_builtin(&self, function: BuiltinFunction, arguments: &[Expr]) -> Result<Expr, Error> {
        self.construct(function.id(), arguments)
    }

    pub fn add(&self, a: Expr, b: Expr) -> Result<Expr, Error> {
        self.construct_builtin(BuiltinFunction::Add, &[a, b])
    }

    pub fn multiply(&self, a: Expr, b: Expr) -> Result<Expr, Error> {
        self.construct_builtin(BuiltinFunction::Multiply, &[a, b])
    }

    pub fn power(&self, base: Expr, exponent: Expr) -> Result<Expr, Error> {
        self.construct_builtin(BuiltinFunction::Power, &[base, exponent])
    }

    pub fn apply(&self, head: Expr, arguments: &[Expr]) -> Result<Expr, Error> {
        todo!("{head:?} {arguments:?}")
    }

    /// Attaches conditions to a value (the mechanism behind `.assume` and
    /// construction guards). Conditions already proved by facts are dropped
    /// by the rules that produce them, not here.
    pub fn guarded(&self, value: Expr, conditions: &[Expr]) -> Result<Expr, Error> {
        todo!("{value:?} {conditions:?}")
    }

    // Dispatch.

    pub fn operation(&self, name: &str) -> Option<OperationId> {
        self.registry().operation(name)
    }

    /// Calls an operation through the dispatch table. This is how areas call
    /// each other without compiling against each other.
    pub fn call(&self, operation: OperationId, arguments: &[Value]) -> Result<Value, Error> {
        todo!("{operation:?} {arguments:?}")
    }

    /// Calls an operation by exact name; unknown names raise with suggestions.
    pub fn call_named(&self, name: &str, arguments: &[Value]) -> Result<Value, Error> {
        todo!("{name} {arguments:?}")
    }

    pub fn property(&self, function: FunctionId, key: PropertyKey) -> Option<&'w PropertyValue> {
        self.registry().property(function, key)
    }

    pub fn fact_slot(&self, name: &str) -> Option<FactSlotId> {
        self.registry().fact_slot(name)
    }

    // Pending values.

    /// Creates a deferred value. Its facts are available at once.
    pub fn pending(&self, spec: PendingSpec) -> Result<Expr, Error> {
        todo!("{spec:?}")
    }

    /// Computes a pending value (with the settings it captured) and returns
    /// the result; other values are returned unchanged.
    pub fn force(&self, e: Expr) -> Result<Expr, Error> {
        todo!("{e:?}")
    }

    // Recording.

    pub fn recording(&self) -> bool {
        self.settings.recording && self.recorder.is_some()
    }

    /// Records a step if recording is on; costs nothing otherwise.
    pub fn record(&self, step: impl FnOnce() -> Step) {
        if let (true, Some(recorder)) = (self.settings.recording, &self.recorder) {
            recorder.record(step());
        }
    }
}

/// What a construction rule sees: the context, the function, and the
/// arguments in generic canonical form with guards stripped.
pub struct Construction<'c, 'w> {
    pub(crate) ctx: &'c Ctx<'w>,
    pub(crate) function: FunctionId,
    pub(crate) arguments: Vec<Expr>,
    pub(crate) guards: Vec<Expr>,
}

impl<'c, 'w> Construction<'c, 'w> {
    pub fn ctx(&self) -> &'c Ctx<'w> {
        self.ctx
    }

    pub fn function(&self) -> FunctionId {
        self.function
    }

    pub fn arguments(&self) -> &[Expr] {
        &self.arguments
    }

    /// Records a condition the result needs to be defined, such as `x ≠ 0`
    /// when `x/x` becomes `1`. Attached to the result as a guard.
    pub fn require(&mut self, condition: Expr) {
        self.guards.push(condition);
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
