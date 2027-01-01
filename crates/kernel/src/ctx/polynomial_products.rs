//! Prepared products for large expansions over ordinary complex factors.

#[cfg(debug_assertions)]
use crate::NodeView;
use crate::hash::{ContentHasher, Words};
use crate::node::Node;
use crate::{
    BuiltinFunction, CanonicalPolynomialCalls, Ctx, DomainFact, Error, ErrorKind, Expr, FactBits,
    Facts, Integer, StandardDomain,
};

// The two possible stored membership masks for unsigned ordinary complex
// factors: complex symbols also carry extended-complex membership.
const COMPLEX: u16 = StandardDomain::COMPLEXES;
const EXTENDED: u16 = StandardDomain::EXTENDED_COMPLEXES;

type Factor = (Expr, u128);

impl<'a, 'w> CanonicalPolynomialCalls<'a, 'w> {
    /// Prepare hashes for all nonconstant factors of a canonical polynomial.
    /// A table entry is indexed by the generator and its positive power.
    /// A product with any of these factors and a nonzero integer has exactly
    /// the ordinary unsigned complex facts, so no slot hook can apply.
    pub fn complex_products(
        &self,
        powers: &[Vec<Option<Expr>>],
    ) -> Result<Option<ComplexProducts<'a, 'w>>, Error> {
        let ctx = self.0;
        let mut factors = Vec::with_capacity(powers.len());
        for axis in powers {
            let mut table = Vec::with_capacity(axis.len());
            for &factor in axis {
                let Some(factor) = factor else {
                    table.push(None);
                    continue;
                };
                let record = ctx.record_of(factor)?;
                let facts = &record.facts;
                let supported = match &record.node {
                    Node::Symbol { .. } => true,
                    Node::Call { function, .. } => *function == BuiltinFunction::Power.id(),
                    _ => false,
                };
                if facts.bits.0 != FactBits::SCALAR
                    || facts.domain.standard.0 & !EXTENDED != COMPLEX
                    || facts.domain.shape.is_some()
                    || facts.domain.custom.is_some()
                    || !facts.slots.is_empty()
                    || !supported
                {
                    return Ok(None);
                }
                table.push(Some((factor, record.hash())));
            }
            factors.push(table);
        }
        let entry = ctx.registered_entry(BuiltinFunction::Multiply.id())?;
        let prefix = std::array::from_fn(|len| {
            let mut hash = ContentHasher::resume(entry.call_prefix);
            hash.length(len);
            hash.state()
        });
        Ok(Some(ComplexProducts {
            ctx,
            factors,
            prefix,
            facts: Facts {
                domain: DomainFact {
                    standard: StandardDomain(COMPLEX),
                    ..DomainFact::default()
                },
                bits: FactBits(FactBits::SCALAR),
                slots: Vec::new(),
            },
        }))
    }
}

/// A per-expansion table of prepared inputs. Like the canonical polynomial
/// constructor, its caller supplies distinct factors in canonical order.
#[doc(hidden)]
pub struct ComplexProducts<'a, 'w> {
    ctx: &'a Ctx<'w>,
    factors: Vec<Vec<Option<Factor>>>,
    prefix: [u128; 9],
    facts: Facts,
}

impl ComplexProducts<'_, '_> {
    /// Construct a monomial with the given factor indices and coefficient.
    /// Coefficient one is represented by `None`.
    pub fn product(
        &self,
        coefficient: Option<Expr>,
        powers: &[(usize, u32)],
    ) -> Result<Expr, Error> {
        let len = powers.len() + usize::from(coefficient.is_some());
        if len == 0 {
            return self.ctx.integer(Integer::ONE);
        }
        let internal = || Error::new(ErrorKind::Internal, "invalid prepared product");
        let mut hash = ContentHasher::resume(*self.prefix.get(len).ok_or_else(internal)?);
        let mut arguments = [Expr::from_bits(0); 8];
        let mut i = 0;
        if let Some(coefficient) = coefficient {
            let record = self.ctx.record_of(coefficient)?;
            if !matches!(&record.node, Node::Integer(n) if !n.is_zero() && *n != Integer::ONE) {
                return Err(internal());
            }
            arguments[0] = coefficient;
            hash.u128(record.hash());
            i = 1;
        }
        for &(axis, power) in powers {
            let (factor, digest) = self
                .factors
                .get(axis)
                .and_then(|table| table.get(power as usize))
                .and_then(|&entry| entry)
                .ok_or_else(internal)?;
            arguments[i] = factor;
            hash.u128(digest);
            i += 1;
        }
        if len == 1 {
            return Ok(arguments[0]);
        }
        let hash = hash.finish();
        let arguments = &arguments[..len];
        let multiply = BuiltinFunction::Multiply.id();
        #[cfg(debug_assertions)]
        {
            let ordinary = self.ctx.construct(multiply, arguments)?;
            debug_assert!(
                matches!(self.ctx.view(ordinary)?, NodeView::Call { function, arguments: a }
                if function == multiply && a == arguments)
            );
            debug_assert_eq!(self.ctx.record_of(ordinary)?.hash(), hash);
            debug_assert_eq!(*self.ctx.stored_facts(ordinary)?, self.facts);
        }
        let index = self
            .ctx
            .store()
            .intern_quiet_call(multiply, arguments, hash, &self.facts)?;
        Ok(self.ctx.workspace.handle(index))
    }
}
