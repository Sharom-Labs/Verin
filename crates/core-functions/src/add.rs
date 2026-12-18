use crate::buffer::Buffer;
use crate::{INLINE_KEYS, KEY_START, exact, facts, finish, guards, has_duplicate, mix_key};
use std::cmp::Ordering;
use verin_arithmetic::{Integer, Rational};
use verin_kernel::{
    BuiltinFunction, Construction, Ctx, Error, Expr, FactBits, NodeKind, NodeView, RuleOutcome,
};

/// The most terms `Construction::added_to_settled` reports.
const MAX_ADDED: usize = 4;

/// A summand as coefficient times factors, read off the node without
/// copying: `single`, or `factors` minus the entry at `skip` (the
/// coefficient's place).
#[derive(Clone, Copy)]
struct Term<'w> {
    original: Expr,
    /// The numeric coefficient's node; `None` is 1.
    coefficient: Option<Expr>,
    single: Option<Expr>,
    factors: &'w [Expr],
    skip: usize,
}

const NO_SKIP: usize = usize::MAX;

impl<'w> Term<'w> {
    fn factors(&self) -> impl Iterator<Item = Expr> + '_ {
        self.single.into_iter().chain(
            self.factors
                .iter()
                .enumerate()
                .filter(|&(index, _)| index != self.skip)
                .map(|(_, &factor)| factor),
        )
    }

    fn coefficient(&self, ctx: &Ctx<'_>) -> Result<Rational, Error> {
        Ok(match self.coefficient {
            Some(number) => exact::number(ctx, number)?.unwrap_or_else(|| exact::integer(1)),
            None => exact::integer(1),
        })
    }
}

/// Splits a summand into coefficient and factors; `None` when it has two
/// numeric factors or one too large to combine. (A stored product holds at
/// most one number, never 1, so one coefficient slot suffices.)
#[inline]
fn split<'w>(ctx: &Ctx<'w>, expression: Expr) -> Result<Option<Term<'w>>, Error> {
    let mut term = Term {
        original: expression,
        coefficient: None,
        single: None,
        factors: &[],
        skip: NO_SKIP,
    };
    match ctx.view(expression)? {
        NodeView::Call {
            function,
            arguments,
        } if function == BuiltinFunction::Multiply.id() => {
            term.factors = arguments;
            for (index, &factor) in arguments.iter().enumerate() {
                if let Some((fits, _)) = exact::number_shape(ctx, factor)? {
                    if !fits || term.coefficient.is_some() {
                        return Ok(None);
                    }
                    term.coefficient = Some(factor);
                    term.skip = index;
                }
            }
        }
        NodeView::Integer(_) | NodeView::Rational(_) => {
            match exact::number_shape(ctx, expression)? {
                Some((true, _)) => term.coefficient = Some(expression),
                _ => return Ok(None),
            }
        }
        _ => {
            // The single factor is the summand itself.
            term.single = Some(expression);
        }
    }
    Ok(Some(term))
}

/// The key of `split`'s factors, without allocating: `None` exactly when
/// `split` gives `None`.
fn term_key(ctx: &Ctx<'_>, expression: Expr) -> Result<Option<u64>, Error> {
    let factors = match ctx.view(expression)? {
        NodeView::Call {
            function,
            arguments,
        } if function == BuiltinFunction::Multiply.id() => arguments,
        // A lone number is a coefficient with no factors.
        NodeView::Integer(value) => {
            return Ok((value.bit_length() <= exact::LIMIT).then_some(KEY_START));
        }
        NodeView::Rational(value) => {
            let size = value
                .numerator()
                .bit_length()
                .max(value.denominator().bit_length());
            return Ok((size <= exact::LIMIT).then_some(KEY_START));
        }
        _ => return Ok(Some(mix_key(KEY_START, expression.to_bits()))),
    };
    let mut key = KEY_START;
    let mut coefficient = false;
    for &factor in factors {
        match exact::number_shape(ctx, factor)? {
            Some((fits, one)) => {
                if !fits || coefficient {
                    return Ok(None);
                }
                coefficient = !one;
            }
            None => key = mix_key(key, factor.to_bits()),
        }
    }
    Ok(Some(key))
}

/// Whether two terms have equal factors (otherwise the collection changes
/// nothing), or `None` when a term contains an infinity.
fn may_combine(ctx: &Ctx<'_>, arguments: &[Expr]) -> Result<(Option<bool>, bool, bool), Error> {
    let mut inline = [0u64; INLINE_KEYS];
    let mut heap = Vec::new();
    let keys: &mut [u64] = if arguments.len() <= INLINE_KEYS {
        &mut inline
    } else {
        heap.resize(arguments.len(), 0);
        &mut heap
    };
    let mut count = 0;
    let mut slotted_pair = arguments.len() == 2;
    let mut ineligible = false;
    for &argument in arguments {
        let facts = ctx.facts(argument)?;
        slotted_pair &= facts.bits.contains(FactBits::HAS_SLOT_VALUE);
        if !facts::eligible(&facts) {
            ineligible = true;
            if facts.bits.contains(FactBits::HAS_INFINITY) {
                return Ok((None, false, false));
            }
        } else if let Some(key) = term_key(ctx, argument)? {
            keys[count] = key;
            count += 1;
        }
    }
    Ok((
        Some(has_duplicate(&mut keys[..count])),
        slotted_pair,
        ineligible,
    ))
}

pub fn construct(construction: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    if let Some(added) = construction.added_to_settled()
        && added.len() <= MAX_ADDED
    {
        let mut positions = [0; MAX_ADDED];
        positions[..added.len()].copy_from_slice(added);
        return add_to_settled(construction, &positions[..added.len()]);
    }
    let (combine, slotted_pair, ineligible) =
        may_combine(construction.ctx(), construction.arguments())?;
    if ineligible
        && let Some(result) =
            crate::rounded::arithmetic(construction.ctx(), "add", construction.arguments())?
    {
        return Ok(RuleOutcome::Replace(result));
    }
    if slotted_pair
        && let Some(result) = combine_slotted_pair(construction.ctx(), construction.arguments())?
    {
        return Ok(RuleOutcome::Replace(result));
    }
    match combine {
        None => crate::infinite::sum(construction),
        Some(false) => Ok(RuleOutcome::Keep),
        Some(true) => collect_all(construction),
    }
}

#[cold]
fn combine_slotted_pair(ctx: &Ctx<'_>, arguments: &[Expr]) -> Result<Option<Expr>, Error> {
    use verin_kernel::{PropertyValue, Value};
    let Some(key) = ctx.registry().property_key("combine_slotted_sum") else {
        return Ok(None);
    };
    if let Some(PropertyValue::Native(combine)) = ctx.property(BuiltinFunction::Add.id(), key)
        && let [left, right] = arguments
        && let Value::Expr(result) = combine(ctx, &[Value::Expr(*left), Value::Expr(*right)])?
    {
        return Ok(Some(result));
    }
    Ok(None)
}

/// The rule's collection of like terms over all the arguments; terms with
/// an infinity pass through untouched.
pub(crate) fn collect_all(construction: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = construction.ctx();
    let mut terms = Vec::new();
    let mut result: Buffer<Expr, 8> = Buffer::new(construction.arguments()[0]);
    for &argument in construction.arguments() {
        if facts::eligible(&*ctx.facts(argument)?)
            && let Some(term) = split(ctx, argument)?
        {
            terms.push(term)
        } else {
            result.push(argument)
        }
    }
    // Sort only to group equal keys. Rebuild restores kernel order.
    terms.sort_by(|left, right| factor_order(left, right));
    let mut changed = false;
    for group in terms.chunk_by(|left, right| left.factors().eq(right.factors())) {
        ctx.check()?;
        if group.len() == 1 {
            result.push(group[0].original);
            continue;
        }
        match collect(construction, group)? {
            Collected::Kept => {
                for term in group {
                    result.push(term.original);
                }
            }
            Collected::Into(term) => {
                changed = true;
                if let Some(term) = term {
                    result.push(term);
                }
            }
        }
    }
    if result.is_empty() {
        construction.cite("Verin.Rules.emptySum");
        return Ok(RuleOutcome::Replace(ctx.integer(Integer::ZERO)?));
    }
    finish(result.as_slice(), changed)
}

/// The order the rule groups terms in (and so the order it collects the
/// groups in, which fixes the order of its citations and requirements).
fn factor_order(left: &Term<'_>, right: &Term<'_>) -> Ordering {
    left.factors()
        .map(|factor| factor.to_bits())
        .cmp(right.factors().map(|factor| factor.to_bits()))
}

/// What became of a group of two or more terms with equal factors.
enum Collected {
    /// Left as it was: the coefficients' sum is too large, or it vanishes
    /// and the factors' domain cannot be kept.
    Kept,
    /// Collected into one term, or into nothing when it vanished.
    Into(Option<Expr>),
}

/// Collects a group of terms with equal factors, given in argument order.
#[inline]
fn collect(
    construction: &mut Construction<'_, '_>,
    group: &[Term<'_>],
) -> Result<Collected, Error> {
    let ctx = construction.ctx();
    let mut sum = group[0].coefficient(ctx)?;
    for term in &group[1..] {
        sum = sum.add(&term.coefficient(ctx)?, ctx.run())?;
        if !exact::fits(&sum) {
            break;
        }
    }
    let mut factors: Buffer<Expr, 8> = Buffer::new(group[0].original);
    for factor in group[0].factors() {
        factors.push(factor);
    }
    if !exact::fits(&sum)
        || (sum.numerator().is_zero() && !guards::preserve(construction, factors.as_slice())?)
    {
        return Ok(Collected::Kept);
    }
    if !factors.is_empty() {
        construction.cite("Verin.Rules.collectTerms");
        construction.cite("Verin.Rules.implicitCoefficient");
    }
    construction.cite("Verin.Rules.rationalAdd");
    if sum.numerator().is_zero() {
        construction.cite("Verin.Rules.eraseTerms");
        return Ok(Collected::Into(None));
    }
    factors.push(exact::leaf(ctx, sum)?);
    Ok(Collected::Into(Some(match factors.as_slice() {
        [only] => *only,
        several => ctx.construct_builtin(BuiltinFunction::Multiply, several)?,
    })))
}

/// The rule when the arguments are a settled sum's with a few terms added
/// at `added` (see `Construction::added_to_settled`): the same result,
/// citations, and requirements as the rule on all of them, at the cost of
/// one pass over the arguments.
///
/// Why it is the same: the settled sum's terms are kept by this rule, so
/// every group of its terms with equal factors is left alone (a single
/// term, or a group whose coefficients overflow or vanish on a domain that
/// cannot be kept), and whether a group is collected depends only on its
/// own terms. Adding terms changes only the groups they join. So only
/// those groups are collected, here with the same code, in the same order
/// (`factor_order`), each with its terms in argument order; every other
/// term stays. When each collected term is a plain scalar term that groups
/// with nothing else, the rule run again on the result would keep it: the
/// result is final (`Canonical`). Otherwise it is rebuilt, as the rule on
/// all the terms would rebuild it.
fn add_to_settled(
    construction: &mut Construction<'_, '_>,
    added: &[usize],
) -> Result<RuleOutcome, Error> {
    let ctx = construction.ctx();
    let arguments = construction.arguments();
    // The groups the added terms start (each one's first term as its key),
    // and every term in them: (group, position, term).
    let mut keys: Buffer<Key<'_>, MAX_ADDED> = Buffer::new(Key::EMPTY);
    let mut members: Buffer<(usize, usize, Term<'_>), 16> = Buffer::new((0, 0, Key::EMPTY.term));
    for &position in added {
        let argument = arguments[position];
        let facts = ctx.facts(argument)?;
        if !facts::eligible(&facts) {
            if facts.bits.contains(FactBits::HAS_INFINITY) {
                return crate::infinite::sum(construction);
            }
            continue;
        }
        let Some(term) = split(ctx, argument)? else {
            continue;
        };
        let group = match keys
            .as_slice()
            .iter()
            .position(|key| key.term.factors().eq(term.factors()))
        {
            Some(group) => group,
            None => {
                keys.push(Key::new(term));
                keys.as_slice().len() - 1
            }
        };
        members.push((group, position, term));
    }
    if keys.is_empty() {
        return Ok(RuleOutcome::Keep);
    }
    // The settled sum's terms that may join them, found through the
    // canonical order (by kind, calls by function): numbers, each group's
    // only factor, and products. Only products are visited one by one.
    let mut candidates: Buffer<usize, 16> = Buffer::new(0);
    let keys_slice = keys.as_slice();
    if keys_slice.iter().any(|key| key.count == 0) {
        let integers = ctx.kind_range(arguments, NodeKind::Integer);
        let rationals = ctx.kind_range(&arguments[integers.end..], NodeKind::Rational);
        for position in integers.start..integers.end + rationals.end {
            candidates.push(position);
        }
    }
    for key in keys_slice {
        if let (1, Some(factor)) = (key.count, key.last) {
            let start = arguments.partition_point(|&e| ctx.compare(e, factor).is_lt());
            let len = arguments[start..].partition_point(|&e| e == factor);
            for position in start..start + len {
                candidates.push(position);
            }
        }
    }
    let multiply = BuiltinFunction::Multiply.id();
    for position in ctx.kind_range(arguments, NodeKind::Call(multiply)) {
        if let NodeView::Call {
            arguments: factors, ..
        } = ctx.view(arguments[position])?
            && keys_slice.iter().any(|key| {
                key.last == factors.last().copied()
                    && (key.count == factors.len() || key.count + 1 == factors.len())
            })
        {
            candidates.push(position);
        }
    }
    for &position in candidates.as_slice() {
        if added.contains(&position) {
            continue;
        }
        let argument = arguments[position];
        if !facts::eligible(&*ctx.facts(argument)?) {
            continue;
        }
        let Some(term) = split(ctx, argument)? else {
            continue;
        };
        // Factors differ between groups, so a term joins at most one.
        if let Some(group) = keys_slice
            .iter()
            .position(|key| key.term.factors().eq(term.factors()))
        {
            members.push((group, position, term));
        }
    }
    // Collect the groups of two or more terms in the rule's order.
    let mut order: Buffer<usize, MAX_ADDED> = Buffer::new(0);
    for group in 0..keys.as_slice().len() {
        let count = members.as_slice().iter().filter(|m| m.0 == group).count();
        if count > 1 {
            order.push(group);
        }
    }
    let keys = keys.as_slice();
    order
        .as_mut_slice()
        .sort_by(|&left, &right| factor_order(&keys[left].term, &keys[right].term));
    members.as_mut_slice().sort_unstable_by_key(|m| m.1);
    let mut removed: Buffer<usize, 16> = Buffer::new(0);
    let mut collected: Buffer<(usize, Expr), MAX_ADDED> = Buffer::new((0, arguments[0]));
    for &group in order.as_slice() {
        ctx.check()?;
        let mut terms: Buffer<Term<'_>, 8> = Buffer::new(keys[group].term);
        for member in members.as_slice().iter().filter(|m| m.0 == group) {
            terms.push(member.2);
        }
        if let Collected::Into(term) = collect(construction, terms.as_slice())? {
            for member in members.as_slice().iter().filter(|m| m.0 == group) {
                removed.push(member.1);
            }
            if let Some(term) = term {
                collected.push((group, term));
            }
        }
    }
    if removed.is_empty() {
        return Ok(RuleOutcome::Keep);
    }
    let arguments = construction.arguments();
    let removed = removed.as_mut_slice();
    removed.sort_unstable();
    let count = arguments.len() - removed.len() + collected.as_slice().len();
    if count == 0 {
        construction.cite("Verin.Rules.emptySum");
        return Ok(RuleOutcome::Replace(ctx.integer(Integer::ZERO)?));
    }
    let mut result = Vec::with_capacity(count);
    let mut skip = 0;
    for (position, &argument) in arguments.iter().enumerate() {
        if skip < removed.len() && removed[skip] == position {
            skip += 1;
        } else {
            result.push(argument);
        }
    }
    let mut canonical = true;
    for &(group, term) in collected.as_slice() {
        canonical = canonical && settles_alone(ctx, term, &keys[group].term)?;
        let at = result.partition_point(|&e| ctx.compare(e, term) != Ordering::Greater);
        result.insert(at, term);
    }
    // An infinity kept beside a term that was just collected away may now
    // absorb the rest: the full rule decides.
    canonical = canonical && !has_infinite_atom(ctx, arguments);
    Ok(match result.as_slice() {
        [only] => RuleOutcome::Replace(*only),
        _ if canonical => RuleOutcome::Canonical(result),
        _ => RuleOutcome::Rebuild(result),
    })
}

/// Whether sorted arguments include an infinite value (a few binary
/// searches over the canonical order, which groups calls by function).
fn has_infinite_atom(ctx: &Ctx<'_>, arguments: &[Expr]) -> bool {
    [
        BuiltinFunction::Infinity,
        BuiltinFunction::NegativeInfinity,
        BuiltinFunction::ComplexInfinity,
    ]
    .into_iter()
    .any(|atom| {
        !ctx.kind_range(arguments, NodeKind::Call(atom.id()))
            .is_empty()
    })
}

/// A group's first term, with what a cheap test of another term needs.
#[derive(Clone, Copy)]
struct Key<'w> {
    term: Term<'w>,
    /// The number of factors and the last one (in a product, a number is
    /// never last: it sorts first).
    count: usize,
    last: Option<Expr>,
}

impl<'w> Key<'w> {
    const EMPTY: Key<'static> = Key {
        term: Term {
            original: Expr::from_bits(0),
            coefficient: None,
            single: None,
            factors: &[],
            skip: NO_SKIP,
        },
        count: 0,
        last: None,
    };

    fn new(term: Term<'w>) -> Key<'w> {
        Key {
            term,
            count: term.factors().count(),
            last: term.factors().last(),
        }
    }
}

/// Whether a collected term would be left alone by the rule run again: a
/// plain scalar term (not guarded, not a sum, not zero) that, if it groups
/// at all, groups only with terms of its own factors, which were all
/// collected into it.
fn settles_alone(ctx: &Ctx<'_>, term: Expr, key: &Term<'_>) -> Result<bool, Error> {
    match ctx.view(term)? {
        NodeView::Guarded { .. } => return Ok(false),
        NodeView::Integer(value) if value.is_zero() => return Ok(false),
        NodeView::Call { function, .. } if function == BuiltinFunction::Add.id() => {
            return Ok(false);
        }
        _ => {}
    }
    let facts = ctx.facts(term)?;
    if !facts.bits.contains(FactBits::SCALAR) {
        return Ok(false);
    }
    if !facts::eligible(&facts) {
        return Ok(true);
    }
    Ok(match split(ctx, term)? {
        None => true,
        Some(split) => split.factors().eq(key.factors()),
    })
}
