//! Building and reading the expressions `solve` works with: arithmetic
//! through `ctx`, conditions, sets, and calls of other areas' operations.

use verin_kernel::{
    BuiltinFunction, Ctx, Error, Expr, FunctionId, Integer, NodeView, Rational, Truth, Value,
};

pub(crate) fn function(ctx: &Ctx<'_>, name: &str) -> Result<FunctionId, Error> {
    ctx.registry()
        .function(name)
        .ok_or_else(|| crate::internal(&format!("the function {name} is not registered")))
}

pub(crate) fn call(ctx: &Ctx<'_>, name: &str, arguments: &[Expr]) -> Result<Expr, Error> {
    ctx.construct(function(ctx, name)?, arguments)
}

pub(crate) fn is_call(ctx: &Ctx<'_>, e: Expr, name: &str) -> Result<bool, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Call { function, .. } => ctx
            .registry()
            .function_descriptor(function)
            .is_some_and(|descriptor| descriptor.name == name),
        _ => false,
    })
}

pub(crate) fn is_builtin(ctx: &Ctx<'_>, e: Expr, builtin: BuiltinFunction) -> Result<bool, Error> {
    Ok(matches!(ctx.view(e)?, NodeView::Call { function, .. } if function == builtin.id()))
}

/// The arguments of `e` when it is a call of `builtin`.
pub(crate) fn builtin_arguments<'w>(
    ctx: &Ctx<'w>,
    e: Expr,
    builtin: BuiltinFunction,
) -> Result<Option<&'w [Expr]>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if function == builtin.id() => Some(arguments),
        _ => None,
    })
}

pub(crate) fn integer(ctx: &Ctx<'_>, value: i64) -> Result<Expr, Error> {
    ctx.integer(Integer::from_i64(value))
}

pub(crate) fn rational_value(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Rational>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Integer(value) => Some(Rational::from_integer(value.clone())),
        NodeView::Rational(value) => Some(value.clone()),
        _ => None,
    })
}

pub(crate) fn is_zero(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(matches!(ctx.view(e)?, NodeView::Integer(value) if value.is_zero()))
}

pub(crate) fn add(ctx: &Ctx<'_>, terms: &[Expr]) -> Result<Expr, Error> {
    ctx.construct_builtin(BuiltinFunction::Add, terms)
}

pub(crate) fn multiply(ctx: &Ctx<'_>, factors: &[Expr]) -> Result<Expr, Error> {
    ctx.construct_builtin(BuiltinFunction::Multiply, factors)
}

pub(crate) fn negate(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    multiply(ctx, &[integer(ctx, -1)?, e])
}

pub(crate) fn subtract(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Result<Expr, Error> {
    add(ctx, &[a, negate(ctx, b)?])
}

pub(crate) fn divide(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Result<Expr, Error> {
    let inverse = ctx.power(b, integer(ctx, -1)?)?;
    multiply(ctx, &[a, inverse])
}

pub(crate) fn tuple(ctx: &Ctx<'_>, items: &[Expr]) -> Result<Expr, Error> {
    ctx.construct_builtin(BuiltinFunction::Tuple, items)
}

pub(crate) fn equal(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Result<Expr, Error> {
    ctx.construct_builtin(BuiltinFunction::Equal, &[a, b])
}

pub(crate) fn not_equal(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Result<Expr, Error> {
    ctx.construct_builtin(BuiltinFunction::NotEqual, &[a, b])
}

pub(crate) fn truth(ctx: &Ctx<'_>, value: bool) -> Result<Expr, Error> {
    let constant = if value {
        BuiltinFunction::True
    } else {
        BuiltinFunction::False
    };
    ctx.construct_builtin(constant, &[])
}

/// Calls another area's operation that returns an expression.
pub(crate) fn operation(ctx: &Ctx<'_>, name: &str, arguments: &[Value]) -> Result<Expr, Error> {
    match ctx.call_named(name, arguments)? {
        Value::Expr(e) => ctx.force(e),
        _ => Err(crate::internal(&format!(
            "{name} did not return an expression"
        ))),
    }
}

/// Calls another area's operation that returns a list of expressions.
pub(crate) fn operation_list(
    ctx: &Ctx<'_>,
    name: &str,
    arguments: &[Value],
) -> Result<Vec<Expr>, Error> {
    match ctx.call_named(name, arguments)? {
        Value::List(items) => items
            .into_iter()
            .map(|item| match item {
                Value::Expr(e) => ctx.force(e),
                _ => Err(crate::internal(&format!(
                    "{name} returned a non-expression"
                ))),
            })
            .collect(),
        _ => Err(crate::internal(&format!("{name} did not return a list"))),
    }
}

pub(crate) fn expand(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    operation(ctx, "expand", &[Value::Expr(e)])
}

/// A value computed from roots, in its simplest exact form: expanded, or
/// where `expand` cannot read it (a `root(...)` value inside), one
/// canonical algebraic number (`to_root`), or as built.
pub(crate) fn simplify_value(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    match expand(ctx, e) {
        Ok(value) => return Ok(value),
        Err(error) if matches!(error.kind, verin_kernel::ErrorKind::NotPolynomial) => {}
        Err(error) => return Err(error),
    }
    compose_value(ctx, e)
}

/// Canonicalize an exact algebraic value that could not be expanded.
pub(crate) fn compose_value(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    match operation(ctx, "to_root", &[Value::Expr(e)]) {
        Ok(value) => Ok(value),
        Err(error) if matches!(error.kind, verin_kernel::ErrorKind::Interrupted { .. }) => {
            Err(error)
        }
        // Outside what `to_root` reads, or past its budget: as built.
        Err(_) => Ok(e),
    }
}

/// Discharge proved guards, including nonzero algebraic denominators.
/// An unproved guard leaves the expression unchanged.
pub(crate) fn discharge_algebraic_guards(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    let NodeView::Guarded { value, conditions } = ctx.view(e)? else {
        return Ok(e);
    };
    for &condition in conditions {
        if decide(ctx, condition)? == Truth::True {
            continue;
        }
        let Some(&[left, right]) = builtin_arguments(ctx, condition, BuiltinFunction::NotEqual)?
        else {
            return Ok(e);
        };
        if algebraic_zero_unguarded(ctx, subtract(ctx, left, right)?)? != Truth::False {
            return Ok(e);
        }
    }
    Ok(value)
}

/// Test vanishing by facts first, then by exact algebraic composition.
/// Failed composition is not evidence of nonvanishing.
pub(crate) fn algebraic_zero(ctx: &Ctx<'_>, e: Expr) -> Result<Truth, Error> {
    algebraic_zero_unguarded(ctx, discharge_algebraic_guards(ctx, e)?)
}

fn algebraic_zero_unguarded(ctx: &Ctx<'_>, e: Expr) -> Result<Truth, Error> {
    if matches!(ctx.view(e)?, NodeView::Guarded { .. }) {
        return Ok(Truth::Unknown);
    }
    let zero = integer(ctx, 0)?;
    let direct = decide(ctx, equal(ctx, e, zero)?)?;
    if matches!(direct, Truth::True | Truth::False) {
        return Ok(direct);
    }
    match operation(ctx, "to_root", &[Value::Expr(e)]) {
        // The canonical root of the minimal polynomial t is integer zero.
        Ok(exact) if exact == zero => Ok(Truth::True),
        Ok(_) => Ok(Truth::False),
        Err(error) if matches!(error.kind, verin_kernel::ErrorKind::Interrupted { .. }) => {
            Err(error)
        }
        Err(_) => Ok(direct),
    }
}

/// Decides `condition` from build-time facts alone (the rules piecewise
/// values use for their branches): `True` and `False` are proofs.
pub(crate) fn decide(ctx: &Ctx<'_>, condition: Expr) -> Result<Truth, Error> {
    if is_builtin(ctx, condition, BuiltinFunction::True)? {
        return Ok(Truth::True);
    }
    if is_builtin(ctx, condition, BuiltinFunction::False)? {
        return Ok(Truth::False);
    }
    let one = integer(ctx, 1)?;
    let zero = integer(ctx, 0)?;
    let probe = ctx.construct_builtin(
        BuiltinFunction::Piecewise,
        &[one, condition, zero, truth(ctx, true)?],
    )?;
    Ok(if probe == one {
        Truth::True
    } else if probe == zero {
        Truth::False
    } else {
        Truth::Unknown
    })
}

/// The conjunction of `parts`, dropping parts the facts prove; `None` when
/// a part is proved false.
pub(crate) fn conjunction(ctx: &Ctx<'_>, parts: &[Expr]) -> Result<Option<Expr>, Error> {
    join_conditions(ctx, parts, false)
}

/// A solution also needs each qualifying test to be defined. A fact such
/// as `1/x ∈ Reals` only holds on the domain where its operand exists.
pub(crate) fn qualification(ctx: &Ctx<'_>, parts: &[Expr]) -> Result<Option<Expr>, Error> {
    join_conditions(ctx, parts, true)
}

fn join_conditions(
    ctx: &Ctx<'_>,
    parts: &[Expr],
    preserve_definedness: bool,
) -> Result<Option<Expr>, Error> {
    let mut kept = Vec::new();
    for &part in parts {
        let conjuncts = match builtin_arguments(ctx, part, BuiltinFunction::And)? {
            Some(arguments) => arguments.to_vec(),
            None => vec![part],
        };
        for conjunct in conjuncts {
            let operands = if preserve_definedness {
                qualification_operands(ctx, conjunct)?
            } else {
                None
            };
            let mut decision = if operands.is_some() {
                // Qualification needs both truth and definedness. For a
                // scalar predicate we recover its operands' domain below.
                // Other tests, including ordered connectives, still need a
                // proof of totality before they can be erased.
                verin_core_functions::decide(ctx, conjunct)?
            } else {
                decide(ctx, conjunct)?
            };
            if preserve_definedness && matches!(decision, Truth::Unknown | Truth::UnknownWith(_)) {
                decision = decide_real_order(ctx, conjunct)?;
            }
            match decision {
                Truth::True if let Some(operands) = operands => {
                    for guard in verin_core_functions::generator_guards(ctx, operands, &[])? {
                        match decide(ctx, guard)? {
                            Truth::True => {}
                            Truth::False => return Ok(None),
                            _ if !kept.contains(&guard) && !defined_algebraic(ctx, guard)? => {
                                kept.push(guard);
                            }
                            _ => {}
                        }
                    }
                }
                Truth::True => {}
                Truth::False => return Ok(None),
                Truth::Unknown | Truth::UnknownWith(_) => {
                    if !kept.contains(&conjunct) {
                        kept.push(conjunct);
                    }
                }
            }
        }
    }
    Ok(Some(match kept.len() {
        0 => truth(ctx, true)?,
        1 => kept[0],
        _ => ctx.construct_builtin(BuiltinFunction::And, &kept)?,
    }))
}

/// A certified closed value can prove realness when its imaginary
/// component is exactly zero. An enclosure merely containing zero cannot.
pub(crate) fn proved_real(ctx: &Ctx<'_>, value: Expr) -> Result<bool, Error> {
    use verin_checking::checkers::{ClosedEvaluation, evaluate_closed};
    use verin_kernel::{ErrorKind, StandardDomain};
    if ctx
        .facts(value)?
        .domain
        .standard
        .contains(StandardDomain::REALS)
    {
        return Ok(true);
    }
    match evaluate_closed(ctx, value, 48) {
        Ok(value) => Ok(matches!(value, ClosedEvaluation::Real(_))),
        Err(error) if matches!(error.kind, ErrorKind::Undefined { .. }) => Ok(false),
        Err(error) => Err(error),
    }
}

// Decide order for exact real coordinates by enclosing the difference. Two
// overlapping approximations do not prove equality, and an unresolved sign
// leaves the original qualifier in place.
pub(crate) fn decide_real_order(ctx: &Ctx<'_>, test: Expr) -> Result<Truth, Error> {
    use BuiltinFunction as F;
    use verin_checking::checkers::{ClosedEvaluation, ClosedRefinement, RealComponent};
    use verin_kernel::ErrorKind;
    let NodeView::Call {
        function,
        arguments: [left, right],
    } = ctx.view(test)?
    else {
        return Ok(Truth::Unknown);
    };
    let (lhs, rhs, inclusive) = if function == F::Greater.id() {
        (*left, *right, false)
    } else if function == F::GreaterOrEqual.id() {
        (*left, *right, true)
    } else if function == F::Less.id() {
        (*right, *left, false)
    } else if function == F::LessOrEqual.id() {
        (*right, *left, true)
    } else {
        return Ok(Truth::Unknown);
    };
    if !proved_real(ctx, lhs)? || !proved_real(ctx, rhs)? {
        return Ok(Truth::Unknown);
    }
    let difference = subtract(ctx, lhs, rhs)?;
    if matches!(ctx.view(difference)?, NodeView::Guarded { .. }) {
        return Ok(Truth::Unknown);
    }
    let refinement = ClosedRefinement::new(ctx, difference);
    for bits in [32, 64, 128, 256] {
        let sign = match refinement.evaluate(bits) {
            Ok(ClosedEvaluation::Real(RealComponent::Exact(q))) => q.signum(),
            Ok(ClosedEvaluation::Real(RealComponent::Enclosed(ball))) => {
                if !ball.is_exact() && ball.contains_zero() {
                    continue;
                }
                ball.midpoint().signum()
            }
            Ok(ClosedEvaluation::Undecided) => continue,
            Ok(ClosedEvaluation::Complex(_) | ClosedEvaluation::Unsupported) => break,
            Err(error) if matches!(error.kind, ErrorKind::Undefined { .. }) => break,
            Err(error) => return Err(error),
        };
        return Ok(if sign > 0 || inclusive && sign == 0 {
            Truth::True
        } else {
            Truth::False
        });
    }
    Ok(Truth::Unknown)
}

// The domain walker represents an erased opaque value by `value = value`.
// An exact algebraic conversion proves that such a value exists even when
// the walker cannot inspect its representation (e.g. an indexed root).
pub(crate) fn defined_algebraic(ctx: &Ctx<'_>, condition: Expr) -> Result<bool, Error> {
    let Some(&[left, right]) = builtin_arguments(ctx, condition, BuiltinFunction::Equal)? else {
        return Ok(false);
    };
    if left != right {
        return Ok(false);
    }
    match operation(ctx, "to_root", &[Value::Expr(left)]) {
        Ok(_) => Ok(true),
        Err(error) if matches!(error.kind, verin_kernel::ErrorKind::Interrupted { .. }) => {
            Err(error)
        }
        Err(_) => Ok(false),
    }
}

fn qualification_operands<'w>(ctx: &Ctx<'w>, test: Expr) -> Result<Option<&'w [Expr]>, Error> {
    use BuiltinFunction as F;
    let NodeView::Call {
        function,
        arguments: arguments @ [value, set],
    } = ctx.view(test)?
    else {
        return Ok(None);
    };
    if function == F::Element.id() {
        // Only nullary standard domains have no additional operands whose
        // definedness might have to be recovered.
        if !matches!(ctx.view(*set)?, NodeView::Call { arguments: [], .. }) {
            return Ok(None);
        }
        return match ctx.domain_facts(*set) {
            Ok(facts) => Ok(facts.map(|_| std::slice::from_ref(value))),
            Err(error) if matches!(error.kind, verin_kernel::ErrorKind::InvalidArgument { ref parameter } if parameter == "domain") => {
                Ok(None)
            }
            Err(error) => Err(error),
        };
    }
    Ok([
        F::Equal,
        F::NotEqual,
        F::Less,
        F::LessOrEqual,
        F::Greater,
        F::GreaterOrEqual,
    ]
    .into_iter()
    .any(|f| f.id() == function)
    .then_some(arguments))
}

/// Whether `e` mentions any of `symbols`.
pub(crate) fn mentions(ctx: &Ctx<'_>, e: Expr, symbols: &[Expr]) -> Result<bool, Error> {
    if symbols.is_empty() {
        return Ok(false);
    }
    // Small expressions without binders are walked directly; anything
    // else asks for its free symbols.
    let mut budget = 64;
    if let Some(found) = mentions_directly(ctx, e, symbols, &mut budget)? {
        return Ok(found);
    }
    let free = verin_rewriting::free_symbols(ctx, e)?;
    Ok(free.iter().any(|symbol| symbols.contains(symbol)))
}

/// The free symbols of `e`: walked directly when small and without
/// binders, else `free_symbols`.
pub(crate) fn symbols(ctx: &Ctx<'_>, e: Expr) -> Result<Vec<Expr>, Error> {
    let mut found = Vec::new();
    let mut budget = 64;
    if collect_directly(ctx, e, &mut found, &mut budget)? {
        return Ok(found);
    }
    verin_rewriting::free_symbols(ctx, e)
}

fn collect_directly(
    ctx: &Ctx<'_>,
    e: Expr,
    found: &mut Vec<Expr>,
    budget: &mut u32,
) -> Result<bool, Error> {
    if *budget == 0 {
        return Ok(false);
    }
    *budget -= 1;
    Ok(match ctx.view(e)? {
        NodeView::Symbol(_) => {
            if !found.contains(&e) {
                found.push(e);
            }
            true
        }
        NodeView::Integer(_) | NodeView::Rational(_) => true,
        NodeView::Call {
            function,
            arguments,
        } if is_arithmetic(function) => {
            for &argument in arguments {
                if !collect_directly(ctx, argument, found, budget)? {
                    return Ok(false);
                }
            }
            true
        }
        _ => false,
    })
}

fn is_arithmetic(function: verin_kernel::FunctionId) -> bool {
    function == BuiltinFunction::Add.id()
        || function == BuiltinFunction::Multiply.id()
        || function == BuiltinFunction::Power.id()
        || function == BuiltinFunction::Equal.id()
}

/// `None` when the walk meets a binder or runs out of budget.
fn mentions_directly(
    ctx: &Ctx<'_>,
    e: Expr,
    symbols: &[Expr],
    budget: &mut u32,
) -> Result<Option<bool>, Error> {
    if *budget == 0 {
        return Ok(None);
    }
    *budget -= 1;
    Ok(match ctx.view(e)? {
        NodeView::Symbol(_) => Some(symbols.contains(&e)),
        NodeView::Integer(_) | NodeView::Rational(_) => Some(false),
        NodeView::Call {
            function,
            arguments,
        } if is_arithmetic(function) => {
            for &argument in arguments {
                match mentions_directly(ctx, argument, symbols, budget)? {
                    Some(true) => return Ok(Some(true)),
                    Some(false) => {}
                    None => return Ok(None),
                }
            }
            Some(false)
        }
        _ => None,
    })
}

/// `e` with `replacements` made, or `None` where the result is undefined.
pub(crate) fn substitute(
    ctx: &Ctx<'_>,
    e: Expr,
    replacements: &[(Expr, Expr)],
) -> Result<Option<Expr>, Error> {
    match verin_rewriting::substitute(ctx, e, replacements) {
        Ok(value) => Ok(Some(value)),
        Err(error) if matches!(error.kind, verin_kernel::ErrorKind::Undefined { .. }) => Ok(None),
        Err(error) => Err(error),
    }
}
