//! Batch construction for homogeneous square-free polynomials with unit
//! coefficients. A support bit set represents each term until it is interned.

#[cfg(debug_assertions)]
use crate::NodeView;
use crate::hash::{ContentHasher, Words};
use crate::node::Node;
use crate::{
    BuiltinFunction, CanonicalPolynomialCalls, Ctx, DomainFact, Error, ErrorKind, Expr, FactBits,
    Facts, Integer, StandardDomain,
};

impl<'a, 'w> CanonicalPolynomialCalls<'a, 'w> {
    /// Prepare repeated square-free products of ordinary complex symbols
    /// of one degree, with coefficient +1 or −1. `symbols` is in structural
    /// order, so a bit set is enough to describe the complete product.
    pub fn unit_products(
        &self,
        symbols: &[Expr],
        degree: u32,
    ) -> Result<Option<UnitProducts<'a, 'w>>, Error> {
        if !(2..=128).contains(&degree) || symbols.len() > 128 || degree as usize > symbols.len() {
            return Ok(None);
        }
        let ctx = self.0;
        let mut factors = Vec::with_capacity(symbols.len());
        for &symbol in symbols {
            let record = ctx.record_of(symbol)?;
            if !matches!(record.node, Node::Symbol { .. })
                || record.facts.bits.0 != FactBits::SCALAR
                || record.facts.domain.standard.0
                    != (StandardDomain::COMPLEXES | StandardDomain::EXTENDED_COMPLEXES)
                || record.facts.domain.custom.is_some()
                || record.facts.domain.shape.is_some()
                || !record.facts.slots.is_empty()
            {
                return Ok(None);
            }
            factors.push((symbol, record.hash()));
        }
        if !symbols
            .windows(2)
            .all(|pair| ctx.compare(pair[0], pair[1]).is_lt())
        {
            return Ok(None);
        }
        let minus = ctx.integer(Integer::from_i64(-1))?;
        let function = BuiltinFunction::Multiply.id();
        let entry = ctx.registered_entry(function)?;
        let mut positive = ContentHasher::resume(entry.call_prefix);
        positive.length(degree as usize);
        let mut negative = ContentHasher::resume(entry.call_prefix);
        negative.length(degree as usize + 1);
        negative.u128(ctx.record_of(minus)?.hash());
        Ok(Some(UnitProducts {
            ctx,
            factors,
            degree,
            minus,
            prefixes: [positive.state(), negative.state()],
            facts: Facts {
                domain: DomainFact {
                    standard: StandardDomain(StandardDomain::COMPLEXES),
                    ..DomainFact::default()
                },
                bits: FactBits(FactBits::SCALAR),
                slots: Vec::new(),
            },
        }))
    }
}

/// Prepared products from the standard arithmetic rules. Every accepted
/// symbol has only the scalar bit and ordinary finite complex membership:
/// multiplying distinct such symbols (with either unit sign) gives exactly
/// the same scalar, unsigned, finite-complex facts and cannot trigger slots.
#[doc(hidden)]
pub struct UnitProducts<'a, 'w> {
    ctx: &'a Ctx<'w>,
    factors: Vec<(Expr, u128)>,
    degree: u32,
    minus: Expr,
    prefixes: [u128; 2],
    facts: Facts,
}

impl UnitProducts<'_, '_> {
    /// Interns the expanded sum. Each sign group contains ascending distinct
    /// masks with structural rank zero in the most significant bit. A support
    /// must not appear under both signs; the caller already collected terms.
    pub fn sum(&self, negative: &[u128], positive: &[u128]) -> Result<Expr, Error> {
        let ctx = self.ctx;
        let add = BuiltinFunction::Add.id();
        let multiply = BuiltinFunction::Multiply.id();
        let entry = ctx.registered_entry(add)?;
        let len = negative.len() + positive.len();
        let mut digest = ContentHasher::resume(entry.call_prefix);
        digest.length(len);
        let mut terms = Vec::with_capacity(len);
        let mut arguments = Vec::with_capacity(self.degree as usize + 1);
        let mut prefixes = vec![0; self.degree as usize + 1];
        let valid_bits = u128::MAX << (128 - self.factors.len());
        for (negative, supports) in [(true, negative), (false, positive)] {
            let mut previous = 0;
            arguments.clear();
            if negative {
                arguments.push(self.minus);
            }
            let coefficient = arguments.len();
            prefixes[0] = self.prefixes[coefficient];
            for block in supports.rchunks(256) {
                ctx.check()?;
                for &support in block.iter().rev() {
                    if support.count_ones() != self.degree
                        || support & !valid_bits != 0
                        || (previous != 0 && support >= previous)
                    {
                        return Err(Error::new(
                            ErrorKind::Internal,
                            "invalid ordered unit product support",
                        ));
                    }
                    // Equal prefix factors have equal arguments and hash
                    // states. Only scan the new suffix of adjacent terms.
                    let suffix_bits = (support ^ previous).ilog2() + 1;
                    let common =
                        (support.checked_shr(suffix_bits).unwrap_or(0)).count_ones() as usize;
                    let mut suffix = support & (u128::MAX >> (128 - suffix_bits));
                    let mut hash = ContentHasher::resume(prefixes[common]);
                    arguments.truncate(coefficient + common);
                    let mut depth = common;
                    while suffix != 0 {
                        let rank = suffix.leading_zeros();
                        let (factor, child_hash) = self.factors[rank as usize];
                        hash.u128(child_hash);
                        depth += 1;
                        prefixes[depth] = hash.state();
                        arguments.push(factor);
                        suffix ^= 1u128 << (127 - rank);
                    }
                    let hash = hash.finish();
                    #[cfg(debug_assertions)]
                    self.check(multiply, &arguments, hash)?;
                    let index =
                        ctx.store()
                            .intern_quiet_call(multiply, &arguments, hash, &self.facts)?;
                    terms.push(ctx.workspace.handle(index));
                    digest.u128(hash);
                    previous = support;
                }
            }
        }
        // Two-term sums can invoke a slotted-sum rule. The normal
        // constructor also handles empty and single-term sums.
        if len < 3 {
            return ctx.construct(add, &terms);
        }
        let hash = digest.finish();
        #[cfg(debug_assertions)]
        self.check(add, &terms, hash)?;
        let index = ctx
            .store()
            .intern_quiet_call(add, &terms, hash, &self.facts)?;
        Ok(ctx.workspace.handle(index))
    }

    #[cfg(debug_assertions)]
    fn check(
        &self,
        function: crate::FunctionId,
        arguments: &[Expr],
        hash: u128,
    ) -> Result<(), Error> {
        let result = self.ctx.construct(function, arguments)?;
        debug_assert!(
            matches!(self.ctx.view(result)?, NodeView::Call { function: f, arguments: a }
            if f == function && a == arguments)
        );
        debug_assert_eq!(self.ctx.record_of(result)?.hash(), hash);
        debug_assert_eq!(*self.ctx.stored_facts(result)?, self.facts);
        Ok(())
    }
}
