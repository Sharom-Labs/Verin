use crate::handles::Handles;
use std::borrow::Cow;

use crate::{Ctx, Expr, FunctionId, RuleTheorem};

/// What a construction rule sees: the context, the function, and the
/// arguments in generic canonical form with guards stripped (kept for a
/// function whose properties say
/// [`keeps_argument_guards`](crate::FunctionProperties::keeps_argument_guards)).
pub struct Construction<'c, 'w> {
    pub(crate) ctx: &'c Ctx<'w>,
    pub(crate) function: FunctionId,
    pub(crate) arguments: Handles,
    pub(crate) guards: Handles,
    /// `Some` only while recording (see [`Self::cite`]): one word, nothing
    /// to initialize or drop otherwise.
    pub(crate) cited: Option<&'c Cited>,
    /// See [`Self::added_to_settled`]: a reference, so that a construction
    /// without one costs one word.
    pub(crate) added: Option<&'c Added>,
}

/// The most arguments [`Construction::added_to_settled`] reports.
pub(crate) const MAX_ADDED: usize = 4;

/// Positions of the arguments added to a settled call's arguments, in
/// increasing order.
#[derive(Clone, Copy)]
pub(crate) struct Added {
    pub(crate) positions: [usize; MAX_ADDED],
    pub(crate) len: usize,
}

/// What one construction's rules cited, while recording.
/// Behind a cell so a rule can cite while it borrows its arguments.
pub(crate) type Cited = std::cell::RefCell<Citations>;

/// Kept on the stack: a recorded construction allocates nothing in the
/// kernel unless its rules cite more than eight theorems.
pub(crate) struct Citations {
    pub(crate) theorems: Theorems,
}

impl Default for Citations {
    fn default() -> Citations {
        Citations {
            theorems: Theorems::Inline {
                len: 0,
                names: [const { RuleTheorem(Cow::Borrowed("")) }; INLINE_THEOREMS],
            },
        }
    }
}

/// Merging powers cites up to seven theorems; most constructions cite one
/// to three.
const INLINE_THEOREMS: usize = 8;

/// Theorem names a construction cited, in order: a few inline, more on
/// the heap.
pub(crate) enum Theorems {
    Inline {
        len: usize,
        names: [RuleTheorem; INLINE_THEOREMS],
    },
    Heap(Vec<RuleTheorem>),
}

impl Theorems {
    fn push(&mut self, name: &'static str) {
        let name = RuleTheorem(Cow::Borrowed(name));
        match self {
            Theorems::Inline { len, names } if *len < INLINE_THEOREMS => {
                names[*len] = name;
                *len += 1;
            }
            Theorems::Inline { names, .. } => {
                let mut heap = Vec::with_capacity(4 * INLINE_THEOREMS);
                heap.extend_from_slice(names);
                heap.push(name);
                *self = Theorems::Heap(heap);
            }
            Theorems::Heap(heap) => heap.push(name),
        }
    }

    pub(crate) fn truncate(&mut self, length: usize) {
        match self {
            Theorems::Inline { len, .. } => *len = (*len).min(length),
            Theorems::Heap(heap) => heap.truncate(length),
        }
    }

    pub(crate) fn as_slice(&self) -> &[RuleTheorem] {
        match self {
            Theorems::Inline { len, names } => &names[..*len],
            Theorems::Heap(heap) => heap,
        }
    }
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

    /// `Some(positions)` when the arguments are exactly the arguments of
    /// one *settled* call of this function (a call whose construction is
    /// known to give it back unchanged, requiring nothing), in their order,
    /// with at most a few others added at `positions` (increasing). As in
    /// `s + t` for a long sum `s`: the rule is known to keep the settled
    /// call's arguments alone, so it may look at how the added ones combine
    /// with them instead of at every pair. Only for functions whose
    /// arguments the kernel sorts (commuting, all scalars when only scalars
    /// commute), never inside an assumed-facts scope.
    pub fn added_to_settled(&self) -> Option<&[usize]> {
        self.added.map(|added| &added.positions[..added.len])
    }

    /// Records a condition the result needs to be defined, such as `x ≠ 0`
    /// when `x/x` becomes `1`. Attached to the result as a guard.
    pub fn require(&mut self, condition: Expr) {
        self.guards.push(condition);
    }

    /// The conditions required so far.
    pub fn required(&self) -> &[Expr] {
        self.guards.as_slice()
    }

    /// Whether this construction has cited a theorem, so that a condition
    /// added to its result needs one too.
    pub fn has_citations(&self) -> bool {
        self.cited
            .is_some_and(|cited| !cited.borrow().theorems.as_slice().is_empty())
    }

    /// Reports that this rule's decision relies on a theorem of Verin's Lean
    /// library, by full name (`Verin.Rules.exponentOne`). When recording is
    /// on, the construction is recorded as one step citing every theorem its
    /// rule cited; otherwise this is a single branch and nothing is kept.
    #[inline]
    pub fn cite(&self, theorem: &'static str) {
        if let Some(cited) = self.cited {
            push_citation(cited, theorem);
        }
    }

    /// Whether [`cite`](Self::cite) keeps citations, for rules that would do
    /// extra work only to describe a step.
    pub fn recording(&self) -> bool {
        self.cited.is_some()
    }
}

/// A construction rule's decision.
#[derive(Clone, Debug)]
pub enum RuleOutcome {
    /// Intern the node as is.
    Keep,
    /// The result is this value (already constructed).
    Replace(Expr),
    /// As `Replace`, by a rule that vouches that each part of the outcome is
    /// defined exactly where the part it came from is: `|u^r| = |u|^r`,
    /// where `u^r` itself is gone. The kernel does not compare the outcome
    /// with the arguments.
    ReplaceMatched(Expr),
    /// Same function, new arguments: canonical form and the rule run again.
    Rebuild(Vec<Expr>),
    /// Same function, new arguments already in the kernel's canonical form
    /// (no guards, no nested calls of an associative function, no identity
    /// element, in canonical order) on which this rule would return `Keep`,
    /// requiring and citing nothing: interned without running the rule
    /// again. The result must be exactly what `Rebuild` with the same
    /// arguments would give; a rule that cannot vouch for that returns
    /// `Rebuild`.
    Canonical(Vec<Expr>),
}

/// Out of line, so a citation costs rules one branch and no code size.
#[cold]
#[inline(never)]
fn push_citation(cited: &Cited, theorem: &'static str) {
    cited.borrow_mut().theorems.push(theorem);
}
