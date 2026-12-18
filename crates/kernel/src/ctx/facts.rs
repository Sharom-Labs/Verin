use cedar_arithmetic::Integer;

use crate::node::Node;
use crate::store::NodeRecord;
use crate::{Ctx, DomainFact, Error, Expr, FactBits, Facts, IdSet, NodeView, StandardDomain};

/// Bits that say what a node contains; they propagate from children to
/// parents whatever the function's facts rule says.
const CONTAINS: u32 = FactBits::HAS_PATTERN_VARIABLE
    | FactBits::HAS_PENDING
    | FactBits::HAS_HOLD
    | FactBits::HAS_SLOT_VALUE
    | FactBits::HAS_INFINITY;

const NUMBER_DOMAINS: u16 = StandardDomain::RATIONALS
    | StandardDomain::REALS
    | StandardDomain::COMPLEXES
    | StandardDomain::EXTENDED_REALS
    | StandardDomain::EXTENDED_COMPLEXES;

impl<'w> Ctx<'w> {
    /// Interns `node`. Its facts are computed by `facts` (then the registered
    /// fact slots, if `slots` is set) only when the node is new.
    pub(crate) fn intern(
        &self,
        node: Node,
        slots: bool,
        facts: impl FnOnce(&Ctx<'w>, &Node) -> Result<Facts, Error>,
    ) -> Result<Expr, Error> {
        let hash = self.node_hash(&node)?;
        if let Some(index) = self.store().find_node(&node, hash) {
            return Ok(self.workspace.handle(index));
        }
        self.intern_new(node, hash, slots, facts)
    }

    /// Interns `node`, known not to be stored yet unless another thread
    /// stores it first (then that node's handle is returned).
    pub(crate) fn intern_new(
        &self,
        node: Node,
        hash: u128,
        slots: bool,
        facts: impl FnOnce(&Ctx<'w>, &Node) -> Result<Facts, Error>,
    ) -> Result<Expr, Error> {
        self.intern_new_call(node, hash, slots, |ctx, node| {
            Ok((facts(ctx, node)?, false))
        })
    }

    /// [`intern_new`](Self::intern_new), where `facts` also says whether
    /// the node is a call whose arguments are all scalars.
    pub(crate) fn intern_new_call(
        &self,
        node: Node,
        hash: u128,
        slots: bool,
        facts: impl FnOnce(&Ctx<'w>, &Node) -> Result<(Facts, bool), Error>,
    ) -> Result<Expr, Error> {
        let store = self.store();
        // Stored facts hold unconditionally, so they are computed without
        // any facts assumed by an enclosing `.assume`.
        let (computed, scalar_arguments) =
            self.unassumed(|ctx| -> Result<(Facts, bool), Error> {
                let (mut computed, scalar_arguments) = facts(ctx, &node)?;
                if slots && needs_slot_hooks(&node, &computed) {
                    ctx.compute_fact_slots(&node, &mut computed)?;
                }
                Ok((computed, scalar_arguments))
            })?;
        let record = NodeRecord::new(node, computed, hash, scalar_arguments);
        let index = store.insert_node(record)?;
        Ok(self.workspace.handle(index))
    }

    /// Runs every registered slot hook; a hook's value replaces any value
    /// the facts rule gave. Slots end sorted by slot.
    fn compute_fact_slots(&self, node: &Node, facts: &mut Facts) -> Result<(), Error> {
        for (index, slot) in self.registry().fact_slots().iter().enumerate() {
            if let Some(value) = (slot.hook)(self, node.view())? {
                let id = crate::FactSlotId(index as u16);
                match facts.slots.iter_mut().find(|(existing, _)| *existing == id) {
                    Some(entry) => entry.1 = value,
                    None => facts.slots.push((id, value)),
                }
            }
        }
        facts.slots.sort_by_key(|(id, _)| id.0);
        if !facts.slots.is_empty() {
            facts.bits.0 |= FactBits::HAS_SLOT_VALUE;
        }
        Ok(())
    }

    /// The union of the "contains" bits of `children`, and whether they
    /// are all scalars.
    pub(crate) fn contained_bits_and_scalar(
        &self,
        children: &[Expr],
    ) -> Result<(u32, bool), Error> {
        let mut bits = 0;
        let mut scalar = FactBits::SCALAR;
        for &child in children {
            let child = self.record_of(child)?.facts.bits.0;
            bits |= child & CONTAINS;
            scalar &= child;
        }
        Ok((bits, scalar != 0))
    }

    /// The union of the "contains" bits of `children`.
    pub(crate) fn contained_bits(
        &self,
        children: impl Iterator<Item = Expr>,
    ) -> Result<u32, Error> {
        let mut bits = 0;
        for child in children {
            bits |= self.record_of(child)?.facts.bits.0 & CONTAINS;
        }
        Ok(bits)
    }
}

impl<'w> Ctx<'w> {
    /// Whether some part of `e` may be infinite: an infinity, or a scalar
    /// not proved finite ([`Facts::is_finite_scalar`]), such as a symbol in
    /// `ExtendedReals` or a call of a function with an extended codomain.
    /// Parts proved finite scalars are not entered, so a finite value costs
    /// one lookup. Operations that use the laws of a field on the parts
    /// (`a - a = 0`, distributing) test this first: those laws fail at `∞`.
    pub fn may_be_infinite(&self, e: Expr) -> Result<bool, Error> {
        // The common case, a finite value, allocates nothing.
        if self.facts(e)?.is_finite_scalar() {
            return Ok(false);
        }
        let mut seen: IdSet<Expr> = IdSet::default();
        let mut pending = vec![e];
        while let Some(e) = pending.pop() {
            let facts = self.facts(e)?;
            if facts.is_finite_scalar() {
                continue;
            }
            if facts.bits.0 & (FactBits::HAS_INFINITY | FactBits::SCALAR) != 0 {
                return Ok(true);
            }
            match self.view(e)? {
                NodeView::Call { arguments, .. } | NodeView::Apply { arguments, .. } => {
                    pending.extend(arguments.iter().filter(|&&a| seen.insert(a)));
                }
                NodeView::Guarded { value, .. } if seen.insert(value) => pending.push(value),
                _ => {}
            }
        }
        Ok(false)
    }
}

/// Slot hooks run on symbols, and on other nodes only where a slot value
/// can come from: a child that carries one, or the facts rule.
#[inline]
fn needs_slot_hooks(node: &Node, facts: &Facts) -> bool {
    matches!(node, Node::Symbol { .. })
        || facts.bits.contains(FactBits::HAS_SLOT_VALUE)
        || !facts.slots.is_empty()
}

/// Facts of an integer: its sign, and membership in every number set that
/// contains it.
pub(crate) fn integer_facts(value: &Integer) -> Facts {
    let sign = value.signum() as i64;
    let mut standard = NUMBER_DOMAINS | StandardDomain::INTEGERS;
    if sign >= 0 {
        standard |= StandardDomain::NATURALS;
    }
    number_facts(sign, standard)
}

/// Facts of a rational that is not an integer.
pub(crate) fn rational_facts(numerator: &Integer) -> Facts {
    let sign = numerator.signum() as i64;
    number_facts(sign, NUMBER_DOMAINS)
}

fn number_facts(sign: i64, standard: u16) -> Facts {
    let sign_bits = match sign {
        1 => FactBits::POSITIVE | FactBits::NONZERO | FactBits::NONNEGATIVE,
        -1 => FactBits::NEGATIVE | FactBits::NONZERO | FactBits::NONPOSITIVE,
        _ => FactBits::ZERO | FactBits::NONNEGATIVE | FactBits::NONPOSITIVE,
    };
    Facts {
        domain: DomainFact {
            standard: StandardDomain(standard),
            shape: None,
            custom: None,
        },
        bits: FactBits(sign_bits | FactBits::SCALAR),
        slots: Vec::new(),
    }
}

impl<'w> Ctx<'w> {
    /// The facts every member of `set` has, from the domain-facts hook the
    /// sets crate registers; `None` if no hook is registered. Raises if the
    /// hook rejects `set` (for example, it is not a set).
    pub fn domain_facts(&self, set: Expr) -> Result<Option<Facts>, Error> {
        match self.registry().domain_facts_hook() {
            Some(hook) => self.unassumed(|ctx| hook(ctx, set)).map(Some),
            None => Ok(None),
        }
    }

    /// Facts of a new symbol. Without a domain it is a finite complex
    /// number. A declared domain is interpreted by the domain-facts hook and
    /// also kept as `custom`; without a hook the kernel proves nothing
    /// from it.
    pub(crate) fn symbol_facts(&self, domain: Option<Expr>) -> Result<Facts, Error> {
        let Some(set) = domain else {
            return Ok(symbol_facts(None));
        };
        Ok(match self.domain_facts(set)? {
            Some(mut facts) => {
                facts.domain.custom = Some(set);
                facts
            }
            None => symbol_facts(domain),
        })
    }
}

/// Facts of a symbol without a domain-facts hook.
fn symbol_facts(domain: Option<Expr>) -> Facts {
    match domain {
        None => Facts {
            domain: DomainFact {
                standard: StandardDomain(
                    StandardDomain::COMPLEXES | StandardDomain::EXTENDED_COMPLEXES,
                ),
                shape: None,
                custom: None,
            },
            bits: FactBits(FactBits::SCALAR),
            slots: Vec::new(),
        },
        Some(domain) => Facts {
            domain: DomainFact {
                standard: StandardDomain(0),
                shape: None,
                custom: Some(domain),
            },
            bits: FactBits(0),
            slots: Vec::new(),
        },
    }
}
