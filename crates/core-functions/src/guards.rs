use crate::buffer::Buffer;
use crate::facts;
use verin_arithmetic::Integer;
use verin_kernel::{
    BuiltinFunction, Construction, Ctx, Definedness, Error, ErrorKind, Expr, FactBits, FunctionId,
    IdSet, NodeView, PropertyKey, PropertyValue, StandardDomain, Value,
};

pub fn require_nonzero(construction: &mut Construction<'_, '_>, base: Expr) -> Result<(), Error> {
    let ctx = construction.ctx();
    let bits = ctx.facts(base)?.bits;
    if facts::nonzero(bits) {
        return Ok(());
    }
    let condition = ctx.construct_builtin(
        BuiltinFunction::NotEqual,
        &[base, ctx.integer(Integer::ZERO)?],
    )?;
    if bits.contains(FactBits::ZERO) {
        return Err(Error::new(
            ErrorKind::Undefined {
                condition: Some(condition),
            },
            "zero cannot be raised to a negative exponent",
        ));
    }
    construction.require(condition);
    Ok(())
}

/// Before dropping an entire subtree, recover domains implicit in its syntax.
/// Stage requirements: an unknown domain vetoes the whole erasure, and must
/// not leave a speculative guard behind. Visit shared subexpressions once.
pub fn preserve(
    construction: &mut Construction<'_, '_>,
    expressions: &[Expr],
) -> Result<bool, Error> {
    let ctx = construction.ctx();
    let Some((&first, rest)) = expressions.split_first() else {
        return Ok(true);
    };
    let Some(domain) = domain(ctx, first, rest, false, None, &Kept::default())? else {
        return Ok(false);
    };
    domain.cite(construction);
    for base in domain.requirements {
        require_nonzero(construction, base)?;
    }
    Ok(true)
}

/// The registered [`KeepDefinedness`](verin_kernel::KeepDefinedness) hook:
/// requires the conditions under which every part of the arguments missing
/// from `outcome` was defined, unless the outcome or its conditions already
/// say so. `false` when they cannot be read off the syntax.
pub(crate) fn keep_definedness(
    construction: &mut Construction<'_, '_>,
    outcome: &[Expr],
) -> Result<bool, Error> {
    let ctx = construction.ctx();
    let Some((&first, rest)) = construction.arguments().split_first() else {
        return Ok(true);
    };
    // Most rules only move an argument, so its parts are near the top of
    // the outcome; the whole outcome is read only when that does not settle
    // the question.
    let mut parts = strict_parts(ctx, outcome, NEAR_TOP)?;
    let mut missing = domain(ctx, first, rest, false, None, &Kept(Some(&parts.seen)))?;
    if parts.truncated && !missing.as_ref().is_some_and(Domain::is_everywhere) {
        parts = strict_parts(ctx, outcome, usize::MAX)?;
        missing = domain(ctx, first, rest, false, None, &Kept(Some(&parts.seen)))?;
    }
    let Some(missing) = missing else {
        return Ok(false);
    };
    if missing.is_everywhere() {
        return Ok(true);
    }
    let zero = ctx.integer(Integer::ZERO)?;
    let cites = construction.has_citations();
    let before = construction.required().len();
    for &base in &missing.requirements {
        if parts.nonzero.contains(&base) {
            continue;
        }
        let condition = ctx.construct_builtin(BuiltinFunction::NotEqual, &[base, zero])?;
        if construction.required().contains(&condition) || parts.conditions.contains(&condition) {
            continue;
        }
        require_nonzero(construction, base)?;
    }
    for &condition in &missing.conditions {
        if !parts.conditions.contains(&condition) {
            construction.require(condition);
        }
    }
    // A rule that cites nothing records no step, and conditions alone
    // would not prove its outcome.
    if cites && construction.required().len() > before {
        missing.cite(construction);
    }
    Ok(true)
}

/// How many parts of an outcome are read before its arguments.
const NEAR_TOP: usize = 16;

/// A set of a few expressions, or of many.
struct Seen {
    few: Buffer<Expr, NEAR_TOP>,
    many: IdSet<Expr>,
}

impl Seen {
    fn new(filler: Expr) -> Seen {
        Seen {
            few: Buffer::new(filler),
            many: IdSet::default(),
        }
    }

    fn contains(&self, e: Expr) -> bool {
        self.few.as_slice().contains(&e) || (!self.many.is_empty() && self.many.contains(&e))
    }

    /// Whether `e` is new.
    fn insert(&mut self, e: Expr) -> bool {
        if self.few.as_slice().contains(&e) {
            return false;
        }
        if self.few.as_slice().len() < NEAR_TOP {
            self.few.push(e);
            return true;
        }
        self.many.insert(e)
    }

    fn len(&self) -> usize {
        self.few.as_slice().len() + self.many.len()
    }
}

/// Whether some part of `e` may be undefined: without one, neither `e` nor
/// anything in it has a condition.
#[inline]
fn may_be_undefined(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    let bits = ctx.stored_facts(e)?.bits;
    Ok(bits.contains(FactBits::HAS_PARTIAL | FactBits::HAS_PENDING))
}

/// The expressions a value cannot be defined without, among those that may
/// be undefined.
struct StrictParts {
    seen: Seen,
    /// Bases of negative powers and arguments of logarithms.
    nonzero: Vec<Expr>,
    conditions: Vec<Expr>,
    truncated: bool,
}

/// How many arguments a strict call always reads. A connective asks its
/// later operands only where the earlier ones leave it open.
pub(crate) fn asked(function: FunctionId, arguments: &[Expr]) -> usize {
    use BuiltinFunction as F;
    if [F::And, F::Or, F::Implies]
        .iter()
        .any(|connective| connective.id() == function)
    {
        arguments.len().min(1)
    } else {
        arguments.len()
    }
}

/// The parts of `outcome` it is undefined without, breadth first, at most
/// `limit` of them.
fn strict_parts(ctx: &Ctx<'_>, outcome: &[Expr], limit: usize) -> Result<StrictParts, Error> {
    let mut parts = StrictParts {
        seen: Seen::new(outcome[0]),
        nonzero: Vec::new(),
        conditions: Vec::new(),
        truncated: false,
    };
    let mut nonzero_key = None;
    let mut pending: Buffer<Expr, 32> = Buffer::new(outcome[0]);
    pending.extend_from_slice(outcome);
    let mut next = 0;
    while let Some(&expression) = pending.as_slice().get(next) {
        next += 1;
        if !may_be_undefined(ctx, expression)? {
            continue;
        }
        if parts.seen.len() == limit {
            parts.truncated = true;
            break;
        }
        if !parts.seen.insert(expression) {
            continue;
        }
        ctx.check()?;
        match ctx.view(expression)? {
            NodeView::Call {
                function,
                arguments,
            } => {
                if function == BuiltinFunction::Power.id() {
                    if ctx.facts(arguments[1])?.bits.contains(FactBits::NEGATIVE) {
                        parts.nonzero.push(arguments[0]);
                    }
                } else if function == BuiltinFunction::Log.id() && arguments.len() == 1 {
                    parts.nonzero.push(arguments[0]);
                }
                if function == BuiltinFunction::Tuple.id()
                    || ctx
                        .registry()
                        .function_descriptor(function)
                        .is_some_and(|descriptor| descriptor.properties.strict())
                {
                    pending.extend_from_slice(&arguments[..asked(function, arguments)]);
                }
            }
            NodeView::Apply { arguments, .. } => pending.extend_from_slice(arguments),
            NodeView::Guarded { value, conditions } => {
                parts.conditions.extend_from_slice(conditions);
                pending.push(value);
            }
            _ => {}
        }
    }
    // |u| ≠ 0 also says u ≠ 0, and uv ≠ 0 says both.
    let mut next = 0;
    while let Some(&base) = parts.nonzero.get(next) {
        next += 1;
        if let NodeView::Call {
            function,
            arguments,
        } = ctx.view(base)?
        {
            if function == BuiltinFunction::Multiply.id() {
                parts.nonzero.extend_from_slice(arguments);
            } else if has_domain_property(ctx, function, crate::ZERO_AT_ZERO, &mut nonzero_key) {
                parts.nonzero.push(arguments[0]);
            }
        }
    }
    Ok(parts)
}

/// Whether `values` are defined wherever all of `others` are, as `1/x` is
/// wherever `f(1/x)` is. `false` when that cannot be read off the syntax.
pub fn defined_with(ctx: &Ctx<'_>, values: &[Expr], others: &[Expr]) -> Result<bool, Error> {
    let Some((&first, rest)) = values.split_first() else {
        return Ok(true);
    };
    if others.is_empty() {
        return Ok(domain(ctx, first, rest, false, None, &Kept::default())?
            .is_some_and(|domain| domain.is_everywhere()));
    }
    let parts = strict_parts(ctx, others, usize::MAX)?;
    let Some(missing) = domain(ctx, first, rest, false, None, &Kept(Some(&parts.seen)))? else {
        return Ok(false);
    };
    let zero = ctx.integer(Integer::ZERO)?;
    for &base in &missing.requirements {
        if parts.nonzero.contains(&base) {
            continue;
        }
        let condition = ctx.construct_builtin(BuiltinFunction::NotEqual, &[base, zero])?;
        if !parts.conditions.contains(&condition) {
            return Ok(false);
        }
    }
    Ok(missing
        .conditions
        .iter()
        .all(|condition| parts.conditions.contains(condition)))
}

/// What a walk need not enter because a rule's outcome accounts for it.
/// `None` when no outcome is compared. With one, constants and function
/// values count as defined, and guarded parts give their conditions.
#[derive(Default)]
struct Kept<'a>(Option<&'a Seen>);

impl Kept<'_> {
    #[inline]
    fn accounts_for(&self, expression: Expr, view: &NodeView<'_>) -> bool {
        self.0.is_some_and(|parts| {
            matches!(
                view,
                NodeView::Function(_)
                    | NodeView::Lambda { .. }
                    | NodeView::Operator { .. }
                    | NodeView::Call { arguments: [], .. }
            ) || parts.contains(expression)
        })
    }
}

/// Whether dropping this value needs no additional definedness conditions.
pub(crate) fn defined(ctx: &Ctx<'_>, expression: Expr) -> Result<bool, Error> {
    defined_under(ctx, expression, &[])
}

/// Defined after preceding ordered tests have proved some bases nonzero.
pub(crate) fn defined_under(
    ctx: &Ctx<'_>,
    expression: Expr,
    nonzero: &[Expr],
) -> Result<bool, Error> {
    if matches!(
        ctx.view(expression)?,
        NodeView::Symbol(_) | NodeView::Slot(_) | NodeView::Integer(_) | NodeView::Rational(_)
    ) {
        return Ok(true);
    }
    Ok(domain(ctx, expression, &[], false, Some(nonzero), &Kept::default())?.is_some())
}

struct Domain {
    requirements: Vec<Expr>,
    opaque: Vec<Expr>,
    conditions: Vec<Expr>,
    applications: bool,
    logarithms: bool,
    /// Of the other functions whose calls were read.
    theorems: Vec<&'static str>,
}

impl Domain {
    /// Whether nothing is asked of the values read.
    fn is_everywhere(&self) -> bool {
        self.requirements.is_empty() && self.opaque.is_empty() && self.conditions.is_empty()
    }

    /// D(t) composes the local domain steps over the erased trees.
    fn cite(&self, construction: &Construction<'_, '_>) {
        if !self.requirements.is_empty() {
            construction.cite("Verin.Rules.nonpositiveDomain");
        }
        if self.applications {
            construction.cite("Verin.Rules.applicationDomain");
        }
        if self.logarithms {
            construction.cite("Verin.Rules.logDomain");
        }
        for (index, theorem) in self.theorems.iter().enumerate() {
            if !self.theorems[..index].contains(theorem) {
                construction.cite(theorem);
            }
        }
        construction.cite("Verin.Rules.binaryDomain");
        construction.cite("Verin.Rules.powerDomain");
    }
}

fn domain(
    ctx: &Ctx<'_>,
    first: Expr,
    expressions: &[Expr],
    retain_opaque: bool,
    known_nonzero: Option<&[Expr]>,
    kept: &Kept<'_>,
) -> Result<Option<Domain>, Error> {
    let mut pending: Buffer<Expr, 16> = Buffer::new(first);
    pending.push(first);
    pending.extend_from_slice(expressions);
    let mut seen = IdSet::default();
    let mut inline_seen = Buffer::<Expr, 8>::new(first);
    let mut use_inline_seen = known_nonzero.is_some() || kept.0.is_some();
    // Recorded steps cite the domain theorem of every call read.
    let prune = !ctx.recording();
    let mut requirements = Vec::new();
    let mut opaque = Vec::new();
    let mut conditions = Vec::new();
    let mut applications = false;
    let mut logarithms = false;
    let mut theorems = Vec::new();
    let mut total_key = None;
    let mut total_on_reals_key = None;
    let mut constant_key = None;
    while let Some(expression) = pending.pop() {
        let partial = may_be_undefined(ctx, expression)?;
        if prune && !partial {
            continue;
        }
        let view = ctx.view(expression)?;
        // Leaves need no visit record: they add nothing.
        if matches!(
            view,
            NodeView::Symbol(_) | NodeView::Slot(_) | NodeView::Integer(_) | NodeView::Rational(_)
        ) || kept.accounts_for(expression, &view)
        {
            continue;
        }
        if use_inline_seen && inline_seen.as_slice().len() < 8 {
            if inline_seen.as_slice().contains(&expression) {
                continue;
            }
            inline_seen.push(expression);
        } else {
            if use_inline_seen {
                use_inline_seen = false;
                while let Some(visited) = inline_seen.pop() {
                    seen.insert(visited);
                }
            }
            if !seen.insert(expression) {
                continue;
            }
        }
        ctx.check()?;
        match view {
            NodeView::Symbol(_)
            | NodeView::Slot(_)
            | NodeView::Integer(_)
            | NodeView::Rational(_) => {}
            NodeView::Call {
                function,
                arguments,
            } => {
                if function == BuiltinFunction::Power.id() {
                    let base = arguments[0];
                    let exponent = ctx.facts(arguments[1])?.bits;
                    if !facts::nonnegative(exponent)
                        && !facts::nonzero(ctx.facts(base)?.bits)
                        && !known_nonzero.is_some_and(|known| known.contains(&base))
                    {
                        if known_nonzero.is_some() {
                            return Ok(None);
                        }
                        if !exponent.contains(FactBits::NEGATIVE) {
                            if !retain_opaque {
                                return Ok(None);
                            }
                            opaque.push(expression);
                            continue;
                        }
                        requirements.push(base);
                    }
                } else if function == BuiltinFunction::Log.id() && arguments.len() == 1 {
                    // The unary principal logarithm is defined exactly
                    // where its argument is defined and is not zero.
                    let argument = arguments[0];
                    if !facts::nonzero(ctx.facts(argument)?.bits)
                        && !known_nonzero.is_some_and(|known| known.contains(&argument))
                    {
                        if known_nonzero.is_some() {
                            return Ok(None);
                        }
                        requirements.push(argument);
                    }
                    logarithms = true;
                } else if function != BuiltinFunction::Add.id()
                    && function != BuiltinFunction::Multiply.id()
                {
                    // A finite constant such as a canonical indexed root
                    // does not depend on the definedness of its data arguments.
                    let key = *constant_key
                        .get_or_insert_with(|| ctx.registry().property_key("constant_enclosure"));
                    if key.is_some_and(|key| {
                        matches!(ctx.property(function, key), Some(PropertyValue::Native(_)))
                    }) && ctx.facts(expression)?.is_finite_scalar()
                    {
                        continue;
                    }
                    // A total function's call, as a declared function's
                    // below: defined wherever its arguments are.
                    let total = has_domain_property(ctx, function, crate::TOTAL, &mut total_key)
                        || (has_domain_property(
                            ctx,
                            function,
                            crate::TOTAL_ON_REALS,
                            &mut total_on_reals_key,
                        ) && match arguments {
                            [argument] => {
                                let source = ctx.facts(*argument)?;
                                facts::eligible(&source) && facts::real(&source)
                            }
                            _ => false,
                        });
                    if !total
                        || !ctx
                            .facts(expression)?
                            .domain
                            .standard
                            .contains(StandardDomain::COMPLEXES)
                    {
                        let container = ctx.registry().function_descriptor(function).is_some_and(
                            |descriptor| {
                                descriptor.properties.definedness == Definedness::WithArguments
                            },
                        );
                        if container {
                            applications = true;
                            pending.extend_from_slice(arguments);
                            continue;
                        }
                        if !retain_opaque
                            && let &[argument] = arguments
                            && let Some(base) = nonzero_base(ctx, function, argument)?
                        {
                            let nonzero = facts::nonzero(ctx.facts(base)?.bits);
                            match known_nonzero {
                                Some(known) if !nonzero && !known.contains(&base) => {
                                    return Ok(None);
                                }
                                None if !nonzero => requirements.push(base),
                                _ => {}
                            }
                            theorems.extend(domain_theorem(ctx, function));
                            pending.push(argument);
                            continue;
                        }
                        if !retain_opaque {
                            return Ok(None);
                        }
                        // `Γ(1/3)` exists: only the argument can say more.
                        if let &[argument] = arguments
                            && let Some(base) = nonzero_base(ctx, function, argument)?
                            && facts::nonzero(ctx.facts(base)?.bits)
                        {
                            applications = true;
                            pending.push(argument);
                            continue;
                        }
                        opaque.push(expression);
                        continue;
                    }
                    applications = true;
                }
                pending.extend_from_slice(arguments);
            }
            // A call of a declared function (or of a derivative of one) is
            // a finite complex value wherever its arguments are defined:
            // the function is total, as `f : ℂ → ℂ` in Lean.
            NodeView::Apply { arguments, .. }
                if ctx
                    .facts(expression)?
                    .domain
                    .standard
                    .contains(StandardDomain::COMPLEXES) =>
            {
                applications = true;
                pending.extend_from_slice(arguments);
            }
            NodeView::Guarded {
                value,
                conditions: guards,
            } if retain_opaque || kept.0.is_some() => {
                conditions.extend_from_slice(guards);
                pending.push(value);
            }
            // A function value; the answer must not depend on recording.
            _ if !partial => {}
            _ if retain_opaque => opaque.push(expression),
            _ => return Ok(None),
        }
    }
    Ok(Some(Domain {
        requirements,
        opaque,
        conditions,
        applications,
        logarithms,
        theorems,
    }))
}

/// Guards needed after a strict operation rebuilds values in a generator ring.
/// Input and output slices are values that must all be defined (for example,
/// the entries of an explicit matrix). Do not inspect conditionally evaluated
/// children of an opaque call to infer that their domains are preserved.
/// For an erased opaque value with an unknown domain, reflexive equality is
/// the condition that the value exists, not an unconditional tautology.
pub fn generator_guards(
    ctx: &Ctx<'_>,
    input: &[Expr],
    output: &[Expr],
) -> Result<Vec<Expr>, Error> {
    generator_guards_besides(ctx, input, output, &[])
}

/// [`generator_guards`] without the conditions that mention a symbol in
/// `bound`, which aren't even constructed.
pub(crate) fn generator_guards_besides(
    ctx: &Ctx<'_>,
    input: &[Expr],
    output: &[Expr],
    bound: &[Expr],
) -> Result<Vec<Expr>, Error> {
    let read = |expressions: &[Expr]| {
        let Some((&first, rest)) = expressions.split_first() else {
            return Ok(None);
        };
        domain(ctx, first, rest, true, None, &Kept::default())
    };
    let Some(mut source) = read(input)? else {
        return Ok(Vec::new());
    };
    if !bound.is_empty() {
        for found in [
            &mut source.conditions,
            &mut source.requirements,
            &mut source.opaque,
        ] {
            drop_mentioning(ctx, found, bound)?;
        }
    }
    if source.is_everywhere() {
        return Ok(Vec::new());
    }
    let target = read(output)?;
    let mut guards = Vec::new();
    for condition in source.conditions {
        if !target
            .as_ref()
            .is_some_and(|d| d.conditions.contains(&condition))
        {
            guards.push(condition);
        }
    }
    for base in source.requirements {
        if !target
            .as_ref()
            .is_some_and(|d| d.requirements.contains(&base))
        {
            let condition = ctx.claim_call(
                BuiltinFunction::NotEqual,
                &[base, ctx.integer(Integer::ZERO)?],
            )?;
            if !target
                .as_ref()
                .is_some_and(|d| d.conditions.contains(&condition))
            {
                guards.push(condition);
            }
        }
    }
    for part in source.opaque {
        if !target.as_ref().is_some_and(|d| d.opaque.contains(&part)) {
            let condition = ctx.claim_call(BuiltinFunction::Equal, &[part, part])?;
            if !target
                .as_ref()
                .is_some_and(|d| d.conditions.contains(&condition))
            {
                guards.push(condition);
            }
        }
    }
    Ok(guards)
}

fn drop_mentioning(ctx: &Ctx<'_>, found: &mut Vec<Expr>, bound: &[Expr]) -> Result<(), Error> {
    let mut kept = 0;
    for index in 0..found.len() {
        if !mentions(ctx, found[index], bound)? {
            found[kept] = found[index];
            kept += 1;
        }
    }
    found.truncate(kept);
    Ok(())
}

/// Whether `e` mentions one of the `symbols`.
pub(crate) fn mentions(ctx: &Ctx<'_>, e: Expr, symbols: &[Expr]) -> Result<bool, Error> {
    for &symbol in symbols {
        if ctx.has_free_symbol(e, symbol)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The expression that is nonzero exactly where `function(argument)` is
/// defined, if the function has a
/// [`DEFINED_WHERE_NONZERO`](crate::DEFINED_WHERE_NONZERO) hook.
fn nonzero_base(
    ctx: &Ctx<'_>,
    function: FunctionId,
    argument: Expr,
) -> Result<Option<Expr>, Error> {
    let Some(key) = ctx.registry().property_key(crate::DEFINED_WHERE_NONZERO) else {
        return Ok(None);
    };
    let Some(PropertyValue::Native(hook)) = ctx.property(function, key) else {
        return Ok(None);
    };
    Ok(match hook(ctx, &[Value::Expr(argument)])? {
        Value::Expr(base) => Some(base),
        _ => None,
    })
}

/// The theorem that says where a function with that hook is defined.
fn domain_theorem(ctx: &Ctx<'_>, function: FunctionId) -> Option<&'static str> {
    let descriptor = ctx.registry().function_descriptor(function)?;
    Some(match descriptor.name.as_str() {
        "arctan" => "Verin.Rules.arctanDomain",
        "artanh" => "Verin.Rules.artanhDomain",
        "tan" => "Verin.Rules.tanDomain",
        "tanh" => "Verin.Rules.tanhDomain",
        _ => return None,
    })
}

/// Each property key is looked up by name once per walk, on demand.
pub(crate) fn has_domain_property(
    ctx: &Ctx<'_>,
    function: FunctionId,
    property: &str,
    key: &mut Option<Option<PropertyKey>>,
) -> bool {
    let key = *key.get_or_insert_with(|| ctx.registry().property_key(property));
    key.is_some_and(|key| matches!(ctx.property(function, key), Some(PropertyValue::Flag(true))))
}
