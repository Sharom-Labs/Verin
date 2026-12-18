//! One proposed rewrite of one part, and the helpers methods share for
//! reading and building sums, products, and powers.

use verin_kernel::{
    BuiltinFunction, Ctx, Error, Expr, FactBits, FunctionId, Integer, NodeView, RuleTheorem,
    StandardDomain,
};

/// A method's proposal for one part: equal to it wherever it is defined
/// (carrying any lost definedness as a guard), with the theorems that
/// prove the step and the side conditions the facts proved.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Rewrite {
    pub output: Expr,
    pub theorems: Vec<RuleTheorem>,
    pub conditions: Vec<Expr>,
}

impl Rewrite {
    pub(crate) fn new(output: Expr, theorems: &[&'static str]) -> Rewrite {
        Rewrite {
            output,
            theorems: theorems.iter().map(|t| RuleTheorem((*t).into())).collect(),
            conditions: Vec::new(),
        }
    }

    pub(crate) fn with_conditions(mut self, conditions: Vec<Expr>) -> Rewrite {
        self.conditions = conditions;
        self
    }
}

/// The arguments of `e` when it is a call of `function`.
pub(crate) fn arguments_of<'w>(
    ctx: &Ctx<'w>,
    e: Expr,
    function: FunctionId,
) -> Result<Option<&'w [Expr]>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Call {
            function: f,
            arguments,
        } if f == function => Some(arguments),
        _ => None,
    })
}

/// The one argument of `e` when it is `function(u)`.
pub(crate) fn argument_of(
    ctx: &Ctx<'_>,
    e: Expr,
    function: FunctionId,
) -> Result<Option<Expr>, Error> {
    Ok(match arguments_of(ctx, e, function)? {
        Some(&[u]) => Some(u),
        _ => None,
    })
}

/// The terms of a sum (a single term otherwise).
pub(crate) fn terms(ctx: &Ctx<'_>, e: Expr) -> Result<Vec<Expr>, Error> {
    Ok(match arguments_of(ctx, e, BuiltinFunction::Add.id())? {
        Some(arguments) => arguments.to_vec(),
        None => vec![e],
    })
}

/// Read factors without allocating; a non-product is its own single factor.
pub(crate) fn factor_slice<'a>(ctx: &Ctx<'a>, e: &'a Expr) -> Result<&'a [Expr], Error> {
    Ok(arguments_of(ctx, *e, BuiltinFunction::Multiply.id())?
        .unwrap_or_else(|| std::slice::from_ref(e)))
}

/// The factors of a product (a single factor otherwise).
pub(crate) fn factors(ctx: &Ctx<'_>, e: Expr) -> Result<Vec<Expr>, Error> {
    Ok(factor_slice(ctx, &e)?.to_vec())
}

/// `(base, exponent)` of a power; `(e, None)` for anything else.
pub(crate) fn power_parts(ctx: &Ctx<'_>, e: Expr) -> Result<(Expr, Option<Expr>), Error> {
    Ok(match arguments_of(ctx, e, BuiltinFunction::Power.id())? {
        Some(&[base, exponent]) => (base, Some(exponent)),
        _ => (e, None),
    })
}

/// The value of an exact integer node.
pub(crate) fn small_integer(ctx: &Ctx<'_>, e: Expr) -> Result<Option<i64>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Integer(n) => n.to_i64(),
        _ => None,
    })
}

/// Whether `e` is an exact number (integer or rational).
pub(crate) fn is_number(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(matches!(
        ctx.view(e)?,
        NodeView::Integer(_) | NodeView::Rational(_)
    ))
}

pub(crate) fn integer(ctx: &Ctx<'_>, value: i64) -> Result<Expr, Error> {
    ctx.integer(Integer::from_i64(value))
}

pub(crate) fn sum(ctx: &Ctx<'_>, parts: &[Expr]) -> Result<Expr, Error> {
    match parts {
        [] => integer(ctx, 0),
        [one] => Ok(*one),
        _ => ctx.construct_builtin(BuiltinFunction::Add, parts),
    }
}

pub(crate) fn product(ctx: &Ctx<'_>, parts: &[Expr]) -> Result<Expr, Error> {
    match parts {
        [] => integer(ctx, 1),
        [one] => Ok(*one),
        _ => ctx.construct_builtin(BuiltinFunction::Multiply, parts),
    }
}

pub(crate) fn call(ctx: &Ctx<'_>, function: FunctionId, arguments: &[Expr]) -> Result<Expr, Error> {
    ctx.construct(function, arguments)
}

/// What the facts prove about `e`.
pub(crate) struct Sign {
    pub positive: bool,
    pub nonnegative: bool,
    pub nonzero: bool,
    pub real: bool,
}

pub(crate) fn sign(ctx: &Ctx<'_>, e: Expr) -> Result<Sign, Error> {
    let facts = ctx.facts(e)?;
    let bits = facts.bits;
    let real = facts.domain.standard.contains(StandardDomain::REALS);
    Ok(Sign {
        positive: real && bits.contains(FactBits::POSITIVE),
        nonnegative: real
            && (bits.contains(FactBits::NONNEGATIVE) || bits.contains(FactBits::POSITIVE)),
        nonzero: bits.contains(FactBits::NONZERO) || bits.contains(FactBits::POSITIVE),
        real,
    })
}

/// The condition `left > right`, `left ≥ right`, or `left ≠ right`.
pub(crate) fn relation(
    ctx: &Ctx<'_>,
    function: BuiltinFunction,
    left: Expr,
    right: Expr,
) -> Result<Expr, Error> {
    ctx.construct_builtin(function, &[left, right])
}

/// The exact number `1/2`.
pub(crate) fn half(ctx: &Ctx<'_>) -> Result<Expr, Error> {
    let value = verin_kernel::Rational::new(Integer::from_i64(1), Integer::from_i64(2), ctx.run())
        .map_err(|error| Error::new(verin_kernel::ErrorKind::Internal, error.to_string()))?;
    ctx.rational(value)
}
