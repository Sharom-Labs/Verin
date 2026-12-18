//! The method registry. Each method looks at one part (a call) and may
//! propose a [`Rewrite`]; the engine keeps a proposal only when it is
//! strictly smaller by the size measure. Later algorithms plug in by adding
//! a module and a line to [`METHODS`].
//!
//! Names follow the approved symrs page where one exists (`trig.matching`,
//! `powers.combine`, `powers.denest`, `logs`, `rational`); `terms` is a
//! proposal.

mod fu;
mod fu_chains;
mod logs;
mod powers;
mod rational;
pub(crate) mod search;
mod terms;
mod trig;
mod trig_checked;
mod uncommon;

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, FunctionId};

use crate::measure::Measure;
use crate::rewrite::Rewrite;

type Applicability = fn(&Tools<'_, '_>, FunctionId, &[Expr]) -> Result<bool, Error>;

/// One method: its exact name, its family, and what it does.
pub struct Method {
    /// The dotted name (`trig.matching`), or the family's name for a family
    /// with one method (`logs`).
    pub name: &'static str,
    pub family: &'static str,
    pub description: &'static str,
    /// Proposes a rewrite of a part. `root` is true when the part is not
    /// directly inside a sum, product, or power (the root of an arithmetic
    /// tree), where the whole-tree algorithms run.
    pub(crate) run: fn(&mut Tools<'_, '_>, Expr, bool) -> Result<Option<Rewrite>, Error>,
    /// A cheap head filter before constructing proposal state. Methods
    /// with dynamic applicability use the predicate below instead.
    heads: &'static [B],
    pub(crate) applies: Option<Applicability>,
}

impl Method {
    pub(crate) fn has_head(&self, head: FunctionId) -> bool {
        self.heads.is_empty() || self.heads.iter().any(|b| b.id() == head)
    }
}

/// The families, in the order their methods run.
pub const FAMILIES: &[&str] = &[
    "trig",
    "powers",
    "logs",
    "rational",
    "terms",
    "uncommon_trig",
];

/// Every built-in method, in the order they run (the order of a selection
/// never matters).
pub static METHODS: &[Method] = &[
    Method {
        name: "trig.matching",
        family: "trig",
        description: "Pythagorean identities (also hyperbolic), power reduction to double angles, sin·cos to a double angle, sin/cos to tan.",
        run: trig::matching,
        heads: &[B::Add, B::Multiply],
        applies: None,
    },
    Method {
        name: "trig",
        family: "trig",
        description: "Checked angle contractions supplied by the trig umbrella.",
        run: trig_checked::simplify,
        heads: &[B::Add],
        applies: Some(trig_checked::applies),
    },
    Method {
        name: "trig.fu",
        family: "trig",
        description: "Circular trigonometric transformations, including angle addition and multiple angles.",
        run: fu::simplify,
        heads: &[],
        applies: Some(fu::applies),
    },
    Method {
        name: "uncommon_trig",
        family: "uncommon_trig",
        description: "Unfold haversine-family definitions if the matching result is smaller.",
        run: uncommon::simplify,
        heads: &[],
        applies: Some(uncommon::applies),
    },
    Method {
        name: "powers.combine",
        family: "powers",
        description: "exp(a)·exp(b) to exp(a + b); x^a·y^a to (x·y)^a for nonnegative real x and y.",
        run: powers::combine,
        heads: &[B::Multiply],
        applies: None,
    },
    Method {
        name: "powers.denest",
        family: "powers",
        description: "(x^a)^b to x^(a·b) for positive real x and real a; sqrt(x²) to |x| for real x.",
        run: powers::denest,
        heads: &[B::Power],
        applies: None,
    },
    Method {
        name: "logs",
        family: "logs",
        description: "c·log(a) + c·log(b) to c·log(a·b) when a is positive; exp(c·log(x)) to x^c.",
        run: logs::logs,
        heads: &[B::Add, B::Exp],
        applies: None,
    },
    Method {
        name: "rational",
        family: "rational",
        description: "Rational normalization of a whole arithmetic tree: cancel common factors (keeping holes as guards), or factor a polynomial.",
        run: rational::rational,
        heads: &[B::Add, B::Multiply, B::Power],
        applies: None,
    },
    Method {
        name: "terms",
        family: "terms",
        description: "Collect terms with a common factor: a·x + b·x to (a + b)·x.",
        run: terms::collect,
        heads: &[B::Add],
        applies: None,
    },
];

/// What methods read: the context, the measure (to compare candidates),
/// and functions that are not kernel built-ins.
pub(crate) struct Tools<'c, 'w> {
    pub(crate) ctx: &'c Ctx<'w>,
    pub(crate) measure: Measure,
    pub(crate) sinh: Option<FunctionId>,
    pub(crate) cosh: Option<FunctionId>,
    pub(crate) matching_selected: bool,
    pub(crate) exploring: bool,
}

impl<'c, 'w> Tools<'c, 'w> {
    pub(crate) fn new(ctx: &'c Ctx<'w>) -> Tools<'c, 'w> {
        let registry = ctx.registry();
        Tools {
            ctx,
            measure: Measure::new(ctx),
            sinh: registry.function("sinh"),
            cosh: registry.function("cosh"),
            matching_selected: false,
            exploring: false,
        }
    }

    pub(crate) fn size(&mut self, e: Expr) -> Result<u64, Error> {
        self.measure.size(self.ctx, e)
    }

    /// The smallest of `candidates` (the first on ties), if it is strictly
    /// smaller than `than`.
    pub(crate) fn best(
        &mut self,
        than: Expr,
        candidates: Vec<Rewrite>,
    ) -> Result<Option<Rewrite>, Error> {
        if candidates.is_empty() {
            return Ok(None);
        }
        let limit = if self.exploring {
            u64::MAX
        } else {
            self.size(than)?
        };
        let mut best: Option<(u64, Rewrite)> = None;
        for candidate in candidates {
            if candidate.output == than {
                continue;
            }
            let size = self.size(candidate.output)?;
            if size < limit && best.as_ref().is_none_or(|(s, _)| size < *s) {
                best = Some((size, candidate));
            }
        }
        Ok(best.map(|(_, rewrite)| rewrite))
    }
}
