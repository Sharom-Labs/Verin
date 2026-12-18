//! The `substitute_solutions` checker of `solve` (certificate kind
//! `solution_set`, payload `[equations, tuple(unknowns...), result]`).
//!
//! Every solution the result lists (each member of a `FiniteSet`, the
//! element of an `ImageSet` for every value of its symbols) is
//! substituted into every equation, read again from the input:
//!
//! - the residual is exactly zero after `expand` or `cancel`, or its
//!   numerator lies in the ideal of the case condition's equations
//!   (`is_in_ideal`): `NumericallyChecked` because this uses engine operations;
//! - otherwise it is checked at sample points where the case's condition
//!   holds (`implies(condition, residual = 0)`): `NumericallyChecked` at
//!   best;
//! - a residual that is undefined, or nonzero at a point, refutes the
//!   claim (`ClaimRefuted`).
//!
//! Completeness is the method's claim, not checked here, with one
//! exception checked exactly: one polynomial with rational coefficients
//! in one complex unknown, answered by one finite set, must list as many
//! values as it has distinct roots (`deg p − deg gcd(p, p′)`), and the
//! values must be proved pairwise different (distinct nodes can be equal
//! numbers). Whether `CedarProved` should claim completeness elsewhere is
//! open question 2 of docs/design/checker-extraction.md. The unevaluated
//! `solve(...)` parts claim nothing.

use cedar_kernel::{BuiltinFunction, Ctx, Error, ErrorKind, EvidenceLevel, Expr, NodeView, Value};

use super::compare::{Agreement, agreement};
use super::evaluate::Evaluator;

/// The certificate kind (proposed name).
pub const SOLUTION_SET: &str = "solution_set";
/// The checker (proposed name).
pub const SUBSTITUTE_SOLUTIONS: &str = "substitute_solutions";

pub(crate) const CHECKS: super::Checks = super::Checks {
    verified: false,
    operations: &[("solve", SUBSTITUTE_SOLUTIONS, Some(check_solve))],
    certificates: &[(SOLUTION_SET, Some(|ctx, c| check_payload(ctx, &c.payload)))],
};

pub(crate) fn check_solve(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    let [Value::Expr(equations), Value::List(unknowns), ..] = inputs else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let Value::Expr(result) = output else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let mut items = Vec::with_capacity(unknowns.len());
    for unknown in unknowns {
        let Value::Expr(e) = unknown else {
            return Ok(EvidenceLevel::Unsupported);
        };
        items.push(*e);
    }
    let unknowns = ctx.construct_builtin(BuiltinFunction::Tuple, &items)?;
    check_payload(ctx, &[*equations, unknowns, *result])
}

pub(crate) fn check_payload(ctx: &Ctx<'_>, payload: &[Expr]) -> Result<EvidenceLevel, Error> {
    let &[equations, unknowns, result] = payload else {
        return Ok(EvidenceLevel::Failed);
    };
    ctx.check()?;
    let mut forms = Vec::new();
    if !read_forms(ctx, ctx.force(equations)?, &mut forms)? {
        return Ok(EvidenceLevel::Unsupported);
    }
    let result = ctx.force(result)?;
    let result = match ctx.view(result)? {
        NodeView::Guarded { value, .. } => value,
        _ => result,
    };
    let NodeView::Call {
        arguments: &[_, listed, cases],
        ..
    } = ctx.view(result)?
    else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let mut unknowns = tuple_items(ctx, unknowns)?;
    if unknowns.is_empty() {
        unknowns = tuple_items(ctx, listed)?;
    }
    let mut level = EvidenceLevel::NumericallyChecked;
    let mut listed_member = false;
    let cases = read_cases(ctx, cases)?;
    for &(condition, set) in &cases {
        for part in union_parts(ctx, set)? {
            let elements = match set_elements(ctx, part)? {
                Some(elements) => elements,
                None => {
                    // Only an unevaluated `solve(...)` part (an honest
                    // remainder) passes unchecked; any other set (an
                    // interval, `Reals`) is not checked here (B6 in
                    // docs/design/checker-extraction.md).
                    if named(ctx, part, "solve")?.is_none() {
                        level = worse(level, EvidenceLevel::Unsupported);
                    }
                    continue;
                }
            };
            for element in elements {
                let values = if unknowns.len() == 1 {
                    vec![element]
                } else {
                    tuple_items(ctx, element)?
                };
                if values.len() != unknowns.len() {
                    return Ok(EvidenceLevel::Failed);
                }
                listed_member = true;
                for (&unknown, &value) in unknowns.iter().zip(&values) {
                    if !in_unknown_domain(ctx, unknown, value)? {
                        return Ok(EvidenceLevel::Unsupported);
                    }
                }
                let replacements: Vec<(Expr, Expr)> =
                    unknowns.iter().copied().zip(values).collect();
                for &form in &forms {
                    let residual = match substitute(ctx, form, &replacements) {
                        Ok(residual) => residual,
                        Err(error) if matches!(error.kind, ErrorKind::Undefined { .. }) => {
                            return Err(refuted(ctx, form, element)?);
                        }
                        Err(error) => return Err(error),
                    };
                    level = worse(level, residual_level(ctx, residual, condition)?);
                }
            }
        }
    }
    if let ([form], [unknown], [(_, set)]) =
        (forms.as_slice(), unknowns.as_slice(), cases.as_slice())
    {
        level = worse(level, count_roots(ctx, *form, *unknown, *set)?);
    } else if !listed_member {
        // No member checks and no root count: an empty system answer has
        // not been established, even if all the loops above succeeded.
        return Ok(EvidenceLevel::Unsupported);
    }
    Ok(level)
}

/// An explicit domain is part of the equation. Substituting a zero
/// residual says nothing about whether the proposed value belongs to it.
fn in_unknown_domain(ctx: &Ctx<'_>, unknown: Expr, member: Expr) -> Result<bool, Error> {
    let NodeView::Symbol(id) = ctx.view(unknown)? else {
        return Ok(false);
    };
    let Some(domain) = ctx.symbol_definition(id)?.domain else {
        return Ok(true);
    };
    let condition = ctx.construct_builtin(BuiltinFunction::Element, &[member, domain])?;
    if matches!(ctx.view(condition)?, NodeView::Call { function, arguments: [] } if function == BuiltinFunction::True.id())
    {
        return Ok(true);
    }
    // Only the exact (point-free) evaluator may establish membership here.
    let point = cedar_kernel::IdMap::default();
    let mut evaluator = Evaluator::new(ctx, &point, None, 0);
    Ok(evaluator.truth(condition)? == cedar_kernel::Truth::True)
}

fn refuted(ctx: &Ctx<'_>, form: Expr, element: Expr) -> Result<Error, Error> {
    let zero = ctx.integer(cedar_kernel::Integer::from_i64(0))?;
    let claim = ctx.construct_builtin(BuiltinFunction::Equal, &[form, zero])?;
    Ok(Error::new(
        ErrorKind::ClaimRefuted {
            claim,
            counterexample: Some(element),
        },
        "a listed solution makes an equation undefined",
    ))
}

/// The residual of one equation at one solution, under a case condition.
fn residual_level(ctx: &Ctx<'_>, residual: Expr, condition: Expr) -> Result<EvidenceLevel, Error> {
    if is_zero(ctx, residual)? {
        return Ok(EvidenceLevel::CedarProved);
    }
    // These are alternative proofs: a successful exact check still suffices.
    let mut unavailable = false;
    for operation in ["expand", "cancel"] {
        let result = ctx.call_named(operation, &[Value::Expr(residual)]);
        // Algebraic root values, for example, may be outside these
        // polynomial operations' domain. The independent sample check
        // can still check the residual directly in that case.
        if matches!(&result, Err(error) if matches!(error.kind, ErrorKind::NotPolynomial)) {
            continue;
        }
        match checker_result(result)? {
            Some(Value::Expr(value)) => {
                if let Some(value) = checker_result(ctx.force(value))? {
                    if is_zero(ctx, value)? {
                        return Ok(EvidenceLevel::CedarProved);
                    }
                } else {
                    unavailable = true;
                }
            }
            _ => unavailable = true,
        }
    }
    match in_condition_ideal(ctx, residual, condition)? {
        Some(true) => return Ok(EvidenceLevel::CedarProved),
        Some(false) => (),
        None => unavailable = true,
    }
    let zero = ctx.integer(cedar_kernel::Integer::from_i64(0))?;
    let equation = ctx.construct_builtin(BuiltinFunction::Equal, &[residual, zero])?;
    let claim = if matches!(ctx.view(condition)?, NodeView::Call { function, .. } if function == BuiltinFunction::True.id())
    {
        equation
    } else {
        ctx.construct_builtin(BuiltinFunction::Implies, &[condition, equation])?
    };
    let level = super::check_claim(ctx, claim)?;
    Ok(if unavailable {
        worse(level, EvidenceLevel::Unsupported)
    } else {
        level
    })
}

/// A failed proof attempt contributes no evidence. Resource stops are not
/// proof failures: the caller must still see the original interrupt.
fn checker_result<T>(result: Result<T, Error>) -> Result<Option<T>, Error> {
    match result {
        Ok(value) => Ok(Some(value)),
        Err(error) if matches!(error.kind, ErrorKind::LimitReached { .. }) => Err(error),
        Err(_) => Ok(None),
    }
}

/// Whether the residual's numerator is a combination of the polynomials
/// the condition's equations set to zero.
fn in_condition_ideal(
    ctx: &Ctx<'_>,
    residual: Expr,
    condition: Expr,
) -> Result<Option<bool>, Error> {
    let conjuncts = match ctx.view(condition)? {
        NodeView::Call {
            function,
            arguments,
        } if function == BuiltinFunction::And.id() => arguments.to_vec(),
        _ => vec![condition],
    };
    let mut generators = Vec::new();
    for conjunct in conjuncts {
        if let NodeView::Call {
            function,
            arguments: &[left, right],
        } = ctx.view(conjunct)?
            && function == BuiltinFunction::Equal.id()
        {
            let minus = ctx.integer(cedar_kernel::Integer::from_i64(-1))?;
            let negated = ctx.construct_builtin(BuiltinFunction::Multiply, &[minus, right])?;
            generators.push(ctx.construct_builtin(BuiltinFunction::Add, &[left, negated])?);
        }
    }
    if generators.is_empty() {
        return Ok(Some(false));
    }
    let Some(Value::Expr(together)) =
        checker_result(ctx.call_named("together", &[Value::Expr(residual)]))?
    else {
        return Ok(None);
    };
    let Some(together) = checker_result(ctx.force(together))? else {
        return Ok(None);
    };
    // Only a residual with no denominator and no guards is decided by its
    // numerator: a denominator may vanish on the case's variety, and the
    // residual is then undefined there (B6 in
    // docs/design/checker-extraction.md).
    let numerator = numerator(ctx, together)?;
    if numerator != together {
        return Ok(None);
    }
    let mut variables = free_symbols(ctx, numerator)?;
    for &g in &generators {
        for symbol in free_symbols(ctx, g)? {
            if !variables.contains(&symbol) {
                variables.push(symbol);
            }
        }
    }
    let list = |items: &[Expr]| Value::List(items.iter().map(|&e| Value::Expr(e)).collect());
    Ok(
        match checker_result(ctx.call_named(
            "is_in_ideal",
            &[
                Value::Expr(numerator),
                list(&generators),
                list(&variables),
                Value::Nothing,
            ],
        ))? {
            Some(Value::Bool(holds)) => Some(holds),
            _ => None,
        },
    )
}

fn numerator(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    let e = match ctx.view(e)? {
        NodeView::Guarded { value, .. } => value,
        _ => e,
    };
    let factors = match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if function == BuiltinFunction::Multiply.id() => arguments.to_vec(),
        _ => vec![e],
    };
    let mut kept = Vec::new();
    for factor in factors {
        let denominator = matches!(ctx.view(factor)?, NodeView::Call { function, arguments: &[_, exponent] }
            if function == BuiltinFunction::Power.id()
                && matches!(ctx.view(exponent)?, NodeView::Integer(n) if n.is_negative()));
        if !denominator {
            kept.push(factor);
        }
    }
    ctx.construct_builtin(BuiltinFunction::Multiply, &kept)
}

/// For one polynomial with rational coefficients in one complex unknown
/// answered by one finite set: `CedarProved` when the set has as many
/// values as the polynomial has distinct roots; `ClaimRefuted` when it
/// has fewer (a root is missing); `CedarProved` (nothing to add) for any
/// other shape.
fn count_roots(
    ctx: &Ctx<'_>,
    form: Expr,
    unknown: Expr,
    set: Expr,
) -> Result<EvidenceLevel, Error> {
    let Some(members) = finite_members(ctx, set)? else {
        return Ok(EvidenceLevel::CedarProved);
    };
    let complex = match ctx.view(unknown)? {
        NodeView::Symbol(id) => ctx.symbol_definition(id)?.domain.is_none(),
        _ => false,
    };
    // A real unknown is counted too: listing every distinct complex root
    // proves completeness; fewer is not decided (some roots may not be
    // real), never proved (B6 in docs/design/checker-extraction.md).
    let Some(symbols) = checker_result(free_symbols(ctx, form))? else {
        return Ok(EvidenceLevel::Unsupported);
    };
    // With parameters the number of distinct roots depends on their values
    // (`x^2 - a` at `a = 0`), so completeness is not decided here (B6 in
    // docs/design/checker-extraction.md).
    if symbols.iter().any(|&symbol| symbol != unknown) {
        return Ok(EvidenceLevel::Unsupported);
    }
    let degree = |e| {
        ctx.call_named(
            "degree",
            &[Value::Expr(e), Value::List(vec![Value::Expr(unknown)])],
        )
    };
    let Some(Value::Integer(total)) = checker_result(degree(form))? else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let one = Value::Integer(cedar_kernel::Integer::from_i64(1));
    let Some(Value::Expr(slope)) = checker_result(ctx.call_named(
        "derivative",
        &[Value::Expr(form), Value::Expr(unknown), one],
    ))?
    else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let Some(slope) = checker_result(ctx.force(slope))? else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let Some(Value::Expr(common)) =
        checker_result(ctx.call_named("gcd", &[Value::Expr(form), Value::Expr(slope)]))?
    else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let Some(common) = checker_result(ctx.force(common))? else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let Some(Value::Integer(repeated)) = checker_result(degree(common))? else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let distinct = total
        .to_i64()
        .zip(repeated.to_i64())
        .and_then(|(total, repeated)| {
            if repeated < 0 {
                return None;
            }
            total
                .checked_sub(repeated)
                .and_then(|count| usize::try_from(count).ok())
        });
    let Some(distinct) = distinct else {
        return Ok(EvidenceLevel::Unsupported);
    };
    if members.len() == distinct {
        // Two forms of one root (`3 + sqrt(2)` and `(1 + sqrt(2))^2 -
        // sqrt(2)`) would pass the count with a root missing: the members
        // must be proved pairwise different (B6).
        return Ok(if pairwise_different(ctx, &members)? {
            EvidenceLevel::CedarProved
        } else {
            EvidenceLevel::Unsupported
        });
    }
    if !complex {
        return Ok(EvidenceLevel::Unsupported);
    }
    let zero = ctx.integer(cedar_kernel::Integer::from_i64(0))?;
    let claim = ctx.construct_builtin(BuiltinFunction::Equal, &[form, zero])?;
    Err(Error::new(
        ErrorKind::ClaimRefuted {
            claim,
            counterexample: None,
        },
        format!(
            "the solution lists {} values, but the polynomial has {distinct} distinct roots",
            members.len()
        ),
    ))
}

/// Whether the closed values `members` are certainly pairwise different:
/// unequal exact values or disjoint boxes, at rising precision.
fn pairwise_different(ctx: &Ctx<'_>, members: &[Expr]) -> Result<bool, Error> {
    if members.len() < 2 {
        return Ok(true);
    }
    let point = cedar_kernel::IdMap::default();
    'precision: for precision in [64, 128, 256] {
        let mut evaluator = Evaluator::new(ctx, &point, Some(precision), 0);
        let mut values = Vec::with_capacity(members.len());
        for &member in members {
            values.push(evaluator.value(member)?);
        }
        for (i, left) in values.iter().enumerate() {
            for right in &values[i + 1..] {
                match agreement(left, right, precision, ctx.run())? {
                    Agreement::Different => {}
                    Agreement::Equal | Agreement::Consistent => return Ok(false),
                    Agreement::Undecided => continue 'precision,
                }
            }
        }
        return Ok(true);
    }
    Ok(false)
}

fn worse(a: EvidenceLevel, b: EvidenceLevel) -> EvidenceLevel {
    fn rank(level: EvidenceLevel) -> u8 {
        match level {
            EvidenceLevel::LeanCertified => 0,
            EvidenceLevel::CedarProved => 1,
            EvidenceLevel::NumericallyChecked => 2,
            EvidenceLevel::Inconclusive => 3,
            EvidenceLevel::Unsupported => 4,
            EvidenceLevel::Failed => 5,
        }
    }
    if rank(b) > rank(a) { b } else { a }
}

/// Whether `e` is exactly zero. A guarded zero is zero only where its
/// guards hold, so it is not (B6 in docs/design/checker-extraction.md).
fn is_zero(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(matches!(ctx.view(e)?, NodeView::Integer(n) if n.is_zero()))
}

/// The equations as expressions equal to zero; `false` for a shape the
/// checker does not read.
fn read_forms(ctx: &Ctx<'_>, e: Expr, forms: &mut Vec<Expr>) -> Result<bool, Error> {
    let e = match ctx.view(e)? {
        NodeView::Guarded { value, .. } => value,
        _ => e,
    };
    match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if function == BuiltinFunction::And.id() => {
            for &part in arguments {
                if !read_forms(ctx, part, forms)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        NodeView::Call { function, .. } if function == BuiltinFunction::True.id() => Ok(true),
        NodeView::Call {
            function,
            arguments: &[left, right],
        } if function == BuiltinFunction::Equal.id() => {
            let minus = ctx.integer(cedar_kernel::Integer::from_i64(-1))?;
            let negated = ctx.construct_builtin(BuiltinFunction::Multiply, &[minus, right])?;
            forms.push(ctx.construct_builtin(BuiltinFunction::Add, &[left, negated])?);
            Ok(true)
        }
        NodeView::Call { function, .. }
            if [
                BuiltinFunction::False,
                BuiltinFunction::NotEqual,
                BuiltinFunction::Less,
                BuiltinFunction::LessOrEqual,
                BuiltinFunction::Greater,
                BuiltinFunction::GreaterOrEqual,
                BuiltinFunction::Element,
                BuiltinFunction::Or,
                BuiltinFunction::Not,
            ]
            .iter()
            .any(|b| b.id() == function) =>
        {
            Ok(false)
        }
        _ => {
            forms.push(e);
            Ok(true)
        }
    }
}

fn tuple_items(ctx: &Ctx<'_>, e: Expr) -> Result<Vec<Expr>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if function == BuiltinFunction::Tuple.id() => arguments.to_vec(),
        _ => vec![e],
    })
}

pub(crate) fn read_cases(ctx: &Ctx<'_>, cases: Expr) -> Result<Vec<(Expr, Expr)>, Error> {
    Ok(match ctx.view(cases)? {
        NodeView::Call {
            function,
            arguments,
        } if function == BuiltinFunction::Piecewise.id() => arguments
            .chunks(2)
            .filter_map(|pair| match pair {
                [set, condition] => Some((*condition, *set)),
                _ => None,
            })
            .collect(),
        _ => vec![(ctx.construct_builtin(BuiltinFunction::True, &[])?, cases)],
    })
}

fn named<'w>(ctx: &Ctx<'w>, e: Expr, name: &str) -> Result<Option<&'w [Expr]>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if ctx
            .registry()
            .function_descriptor(function)
            .is_some_and(|d| d.name == name) =>
        {
            Some(arguments)
        }
        _ => None,
    })
}

pub(crate) fn union_parts(ctx: &Ctx<'_>, set: Expr) -> Result<Vec<Expr>, Error> {
    Ok(match named(ctx, set, "Union")? {
        Some(parts) => parts.to_vec(),
        None => vec![set],
    })
}

pub(crate) fn finite_members(ctx: &Ctx<'_>, set: Expr) -> Result<Option<Vec<Expr>>, Error> {
    Ok(named(ctx, set, "FiniteSet")?.map(<[Expr]>::to_vec))
}

/// The elements a set part claims as solutions: a finite set's members,
/// an image set's element; `None` for the unevaluated `solve(...)` and
/// anything else.
pub(crate) fn set_elements(ctx: &Ctx<'_>, part: Expr) -> Result<Option<Vec<Expr>>, Error> {
    if let Some(members) = finite_members(ctx, part)? {
        return Ok(Some(members));
    }
    Ok(named(ctx, part, "ImageSet")?.map(|arguments| vec![arguments[0]]))
}

fn substitute(ctx: &Ctx<'_>, e: Expr, replacements: &[(Expr, Expr)]) -> Result<Expr, Error> {
    let mapping = replacements
        .iter()
        .map(|&(from, to)| Value::List(vec![Value::Expr(from), Value::Expr(to)]))
        .collect();
    match ctx.call_named("substitute", &[Value::Expr(e), Value::List(mapping)])? {
        Value::Expr(value) => ctx.force(value),
        _ => Err(Error::new(
            ErrorKind::Internal,
            "substitute returned a non-expression",
        )),
    }
}

fn free_symbols(ctx: &Ctx<'_>, e: Expr) -> Result<Vec<Expr>, Error> {
    match ctx.call_named("free_symbols", &[Value::Expr(e)])? {
        Value::List(items) => items
            .into_iter()
            .map(|item| match item {
                Value::Expr(e) => Ok(e),
                _ => Err(invalid_free_symbols()),
            })
            .collect(),
        _ => Err(invalid_free_symbols()),
    }
}

fn invalid_free_symbols() -> Error {
    Error::new(
        ErrorKind::Internal,
        "free_symbols returned something other than a list of expressions",
    )
}
