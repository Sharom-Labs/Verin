//! The method registry. Each method looks at one part (a call) and may
//! propose a [`Rewrite`]; the engine keeps a proposal only when it is
//! strictly smaller by the size measure. Later algorithms plug in by adding
//! a module and a line to [`METHODS`].
//!
//! Names follow the approved symrs page where one exists (`trig.matching`,
//! `powers.combine`, `powers.denest`, `logs`, `rational`); `terms` is a
//! proposal.

mod bessel;
mod components;
mod fu;
mod fu_chains;
mod gamma;
mod hyperbolic;
mod kronecker;
mod logs;
pub(crate) mod osr;
mod piecewise;
mod powers;
mod radicals;
pub(crate) mod rational;
pub(crate) mod search;
mod terms;
mod trig;
mod trig_checked;
mod uncommon;

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, FunctionId, NodeView};

use crate::measure::Measure;
use crate::rewrite::Rewrite;

// The pass checks on entry. Wide scans also have to observe the same Run
// from inside a single proposal, including the shared RSS limit.
fn checkpoint(ctx: &Ctx<'_>, index: usize) -> Result<(), Error> {
    if index != 0 && index.is_multiple_of(64) {
        ctx.check()?;
    }
    Ok(())
}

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
    /// A named function which is also accepted as the head or (for Power) the base.
    named: bool,
    /// When present, the Power base must have this head.
    base_head: Option<B>,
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
    "components",
    "piecewise",
    "radicals",
    "kronecker",
    "gamma",
    "bessel",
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
        named: false,
        base_head: None,
        applies: None,
    },
    Method {
        name: "trig",
        family: "trig",
        description: "Checked angle contractions supplied by the trig umbrella.",
        run: trig_checked::simplify,
        heads: &[B::Add],
        named: false,
        base_head: None,
        applies: Some(trig_checked::applies),
    },
    Method {
        name: "trig.fu",
        family: "trig",
        description: "Circular trigonometric transformations, including angle addition and multiple angles.",
        run: fu::simplify,
        heads: &[],
        named: false,
        base_head: None,
        applies: Some(fu::applies),
    },
    Method {
        name: "uncommon_trig",
        family: "uncommon_trig",
        description: "Unfold haversine-family definitions if the matching result is smaller.",
        run: uncommon::simplify,
        heads: &[],
        named: false,
        base_head: None,
        applies: Some(uncommon::applies),
    },
    Method {
        name: "powers.combine",
        family: "powers",
        description: "Combine exponential products and factor shifted exponential sums; combine like powers of nonnegative real bases.",
        run: powers::combine,
        heads: &[B::Multiply, B::Add],
        named: false,
        base_head: None,
        applies: None,
    },
    Method {
        name: "powers.denest",
        family: "powers",
        description: "(x^a)^b to x^(a·b) for positive real x and real a; sqrt(x²) to |x| for real x.",
        run: powers::denest,
        heads: &[B::Power],
        named: false,
        base_head: Some(B::Power),
        applies: None,
    },
    Method {
        name: "logs",
        family: "logs",
        description: "c·log(a) + c·log(b) to c·log(a·b) when a is positive; exp(c·log(x)) to x^c.",
        run: logs::logs,
        heads: &[B::Add, B::Exp],
        named: false,
        base_head: None,
        applies: None,
    },
    Method {
        name: "rational",
        family: "rational",
        description: "Rational normalization of a whole arithmetic tree: cancel common factors (keeping holes as guards), or factor a polynomial.",
        run: rational::rational,
        heads: &[B::Add, B::Multiply, B::Power],
        named: false,
        base_head: None,
        applies: None,
    },
    Method {
        name: "components",
        family: "components",
        description: "Contract a conjugate norm or a magnitude times its matching complex sign.",
        run: components::simplify,
        heads: &[B::Power, B::Multiply],
        named: false,
        base_head: Some(B::Multiply),
        applies: None,
    },
    Method {
        name: "piecewise",
        family: "piecewise",
        description: "Zip sums and products of piecewise values with identical ordered tests.",
        run: piecewise::simplify,
        heads: &[B::Add, B::Multiply],
        named: false,
        base_head: None,
        applies: Some(piecewise::applies),
    },
    Method {
        name: "radicals.closed",
        family: "radicals",
        description: "Reduce closed real products and sums in a bounded multiquadratic field.",
        run: radicals::closed,
        heads: &[B::Add, B::Multiply],
        named: false,
        base_head: None,
        applies: None,
    },
    Method {
        name: "radicals.denest",
        family: "radicals",
        description: "Denest a real quadratic surd with a square discriminant.",
        run: radicals::denest,
        heads: &[B::Power],
        named: false,
        base_head: Some(B::Add),
        applies: Some(radicals::applies),
    },
    Method {
        name: "radicals.rationalize",
        family: "radicals",
        description: "Use the conjugate and nonzero rational norm of a closed quadratic denominator.",
        run: radicals::rationalize,
        heads: &[B::Power],
        named: false,
        base_head: Some(B::Add),
        applies: Some(radicals::reciprocal),
    },
    Method {
        name: "kronecker",
        family: "kronecker",
        description: "Reduce the Kronecker delta on the diagonal or under a positive integer power.",
        run: kronecker::simplify,
        heads: &[B::Power],
        named: true,
        base_head: None,
        applies: None,
    },
    Method {
        name: "gamma.recurrence",
        family: "gamma",
        description: "Contract consecutive Gamma arguments and exact factorial ratios, preserving the poles.",
        run: gamma::recurrence,
        heads: &[B::Multiply],
        named: false,
        base_head: None,
        applies: Some(gamma::recurrence_applies),
    },
    Method {
        name: "gamma.reflection",
        family: "gamma",
        description: "Contract the Gamma reflection product on the open real unit interval.",
        run: gamma::reflection,
        heads: &[B::Multiply],
        named: false,
        base_head: None,
        applies: Some(gamma::applies),
    },
    Method {
        name: "gamma.duplication",
        family: "gamma",
        description: "Contract a scaled Gamma at twice its positive real argument by duplication.",
        run: gamma::duplication,
        heads: &[B::Multiply],
        named: false,
        base_head: None,
        applies: Some(gamma::applies),
    },
    Method {
        name: "bessel",
        family: "bessel",
        description: "Contract Bessel J parity and adjacent-order recurrences at integer order.",
        run: bessel::simplify,
        heads: &[B::Add],
        named: false,
        base_head: None,
        applies: None,
    },
    Method {
        name: "terms",
        family: "terms",
        description: "Collect terms with a common factor: a·x + b·x to (a + b)·x.",
        run: terms::collect,
        heads: &[B::Add],
        named: false,
        base_head: None,
        applies: None,
    },
];

pub(crate) const fn method_index(name: &str) -> usize {
    let mut i = 0;
    while i < METHODS.len() {
        if const_str_eq(METHODS[i].name, name) {
            return i;
        }
        i += 1;
    }
    panic!("unknown method")
}

const fn const_str_eq(a: &str, b: &str) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if a.as_bytes()[i] != b.as_bytes()[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// Compile the head filters once. Iterating just the selected, applicable
/// bits keeps adding methods on unrelated heads off the hot pass path.
const fn head_mask(head: Option<B>) -> u64 {
    assert!(METHODS.len() <= u64::BITS as usize);
    let mut mask = 0;
    let mut index = 0;
    while index < METHODS.len() {
        let heads = METHODS[index].heads;
        if heads.is_empty() {
            mask |= 1 << index;
        } else if let Some(head) = head {
            let mut j = 0;
            while j < heads.len() {
                assert!(
                    matches!(
                        heads[j],
                        B::Add | B::Multiply | B::Power | B::Exp | B::Piecewise
                    ),
                    "add the new fixed head to applicable()"
                );
                if heads[j] as u32 == head as u32 {
                    mask |= 1 << index;
                }
                j += 1;
            }
        }
        index += 1;
    }
    mask
}

pub(crate) fn base_head(
    ctx: &Ctx<'_>,
    head: FunctionId,
    arguments: &[Expr],
) -> Result<Option<FunctionId>, Error> {
    if head == B::Power.id()
        && let [base, _] = arguments
        && let NodeView::Call { function, .. } = ctx.view(*base)?
    {
        return Ok(Some(function));
    }
    Ok(None)
}

const fn base_mask(base: Option<B>) -> u64 {
    let mut mask = 0;
    let mut index = 0;
    while index < METHODS.len() {
        if !METHODS[index].named
            && match (METHODS[index].base_head, base) {
                (None, _) => true,
                (Some(a), Some(b)) => a as u32 == b as u32,
                _ => false,
            }
        {
            mask |= 1 << index;
        }
        index += 1;
    }
    mask
}

pub(crate) fn applicable(
    head: FunctionId,
    base: Option<FunctionId>,
    kronecker: Option<FunctionId>,
    bessel: Option<FunctionId>,
    selected: u64,
) -> impl Iterator<Item = usize> {
    const ADD: u64 = head_mask(Some(B::Add));
    const MULTIPLY: u64 = head_mask(Some(B::Multiply));
    const POWER: u64 = head_mask(Some(B::Power));
    const EXP: u64 = head_mask(Some(B::Exp));
    const PIECEWISE: u64 = head_mask(Some(B::Piecewise));
    const NAMED: u64 = {
        let mut mask = 0;
        let mut i = 0;
        while i < METHODS.len() {
            if METHODS[i].named {
                mask |= 1 << i;
            }
            i += 1;
        }
        mask
    };
    const ALL_HEADS: u64 = head_mask(None);
    let static_mask = match head {
        head if head == B::Add.id() => ADD,
        head if head == B::Multiply.id() => MULTIPLY,
        head if head == B::Power.id() => {
            const ORDINARY: u64 = base_mask(None);
            const TOWER: u64 = base_mask(Some(B::Power));
            const PRODUCT: u64 = base_mask(Some(B::Multiply));
            const SUM: u64 = base_mask(Some(B::Add));
            POWER
                & match base {
                    Some(f) if f == B::Power.id() => TOWER,
                    Some(f) if f == B::Multiply.id() => PRODUCT,
                    Some(f) if f == B::Add.id() => SUM,
                    Some(f) if Some(f) == kronecker => ORDINARY | NAMED,
                    _ => ORDINARY,
                }
        }
        head if head == B::Exp.id() => EXP,
        head if head == B::Piecewise.id() => PIECEWISE,
        head if Some(head) == kronecker => ALL_HEADS | NAMED,
        head if Some(head) == bessel => ALL_HEADS | SpecialHeads::BESSEL,
        _ => ALL_HEADS,
    };
    let mut mask = selected & static_mask;
    std::iter::from_fn(move || {
        if mask == 0 {
            return None;
        }
        let index = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        Some(index)
    })
}

/// Function IDs are recorded as the bottom-up pass sees them. On inputs
/// without special functions we neither look up their registered names at
/// start-up nor schedule their local rules at arithmetic nodes.
#[derive(Clone, Copy, Default)]
pub(crate) struct SpecialHeads {
    pub(crate) bessel: Option<FunctionId>,
    pub(crate) gamma: Option<FunctionId>,
    pub(crate) factorial: Option<FunctionId>,
    pub(crate) kronecker: Option<FunctionId>,
    seen: u64,
}

impl SpecialHeads {
    const GAMMA: u64 = (1 << method_index("gamma.recurrence"))
        | (1 << method_index("gamma.reflection"))
        | (1 << method_index("gamma.duplication"));
    const BESSEL: u64 = 1 << method_index("bessel");
    const KRONECKER: u64 = 1 << method_index("kronecker");
    const COMPONENTS: u64 = 1 << method_index("components");
    const PIECEWISE: u64 = 1 << method_index("piecewise");
    const SPECIAL: u64 =
        Self::GAMMA | Self::BESSEL | Self::KRONECKER | Self::COMPONENTS | Self::PIECEWISE;

    pub(crate) fn observe_piecewise(&mut self) {
        self.seen |= Self::PIECEWISE;
    }

    pub(crate) fn observe(&mut self, ctx: &Ctx<'_>, head: FunctionId, name: &str) {
        let (id, mask) = match name {
            "gamma" => (&mut self.gamma, Self::GAMMA),
            "factorial" => (&mut self.factorial, 1 << method_index("gamma.recurrence")),
            "bessel_j" => (&mut self.bessel, Self::BESSEL),
            "kronecker_delta" => (&mut self.kronecker, Self::KRONECKER),
            "conjugate" | "sign" => {
                self.seen |= Self::COMPONENTS;
                return;
            }
            _ => return,
        };
        if id.is_none() && ctx.registry().function(name) == Some(head) {
            *id = Some(head);
            self.seen |= mask;
        }
    }

    pub(crate) fn selected(self, mask: u64) -> u64 {
        mask & (!Self::SPECIAL | self.seen)
    }
}

/// What methods read: the context, the measure (to compare candidates),
/// and functions that are not kernel built-ins.
pub(crate) struct Tools<'c, 'w> {
    pub(crate) ctx: &'c Ctx<'w>,
    pub(crate) measure: Measure,
    pub(crate) sinh: Option<FunctionId>,
    pub(crate) cosh: Option<FunctionId>,
    pub(crate) tanh: Option<FunctionId>,
    pub(crate) special: SpecialHeads,
    pub(crate) matching_selected: bool,
    pub(crate) exploring: bool,
}

impl<'c, 'w> Tools<'c, 'w> {
    pub(crate) fn new(ctx: &'c Ctx<'w>, methods: u64) -> Tools<'c, 'w> {
        const MATCHING: u64 = 1 << method_index("trig.matching");
        const CHECKED_TRIG: u64 = 1 << method_index("trig");
        let (sinh, cosh) = if methods & (MATCHING | CHECKED_TRIG) != 0 {
            let registry = ctx.registry();
            (registry.function("sinh"), registry.function("cosh"))
        } else {
            (None, None)
        };
        Tools {
            ctx,
            measure: Measure::new(ctx),
            sinh,
            cosh,
            tanh: if methods & CHECKED_TRIG != 0 {
                ctx.registry().function("tanh")
            } else {
                None
            },
            special: SpecialHeads::default(),
            matching_selected: methods & MATCHING != 0,
            exploring: false,
        }
    }

    pub(crate) fn with_context<'b>(&self, ctx: &'b Ctx<'w>) -> Tools<'b, 'w> {
        Tools {
            ctx,
            measure: Measure::new(ctx),
            sinh: self.sinh,
            cosh: self.cosh,
            tanh: self.tanh,
            special: self.special,
            matching_selected: self.matching_selected,
            exploring: self.exploring,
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
