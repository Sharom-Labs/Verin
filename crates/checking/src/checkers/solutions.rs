//! The substitution checker of `solve`. Only a finite list with a proved
//! univariate root count, distinctness and exact residuals proves the set.
//! Other checked lists give numerical evidence, not completeness.
pub(crate) mod witness;
use super::closed::{SolutionTrees, solution_trees};
use super::evaluate::Evaluation;
use super::sampling::Verdict;
use crate::core::{
    closed::{Exact, Kind, Op, Relation, eval},
    gaussian::Gaussian,
    solutions::{self as core, Members},
};
use EvidenceLevel::{NumericallyChecked, Unsupported};
use verin_arithmetic::{ArithmeticError, Integer, Rational};
use verin_kernel::{BuiltinFunction, Ctx, Error, ErrorKind, EvidenceLevel, Expr, NodeView, Value};

use super::compare::{Agreement, agreement};
use super::evaluate::Evaluator;

/// The certificate kind.
pub const SOLUTION_SET: &str = "solution_set";
/// The checker.
pub const SUBSTITUTE_SOLUTIONS: &str = "substitute_solutions";

pub(crate) const CHECKS: super::Checks = super::Checks {
    verified: true,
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
    // A proof of the unqualified equation says nothing about completeness
    // under a domain, initial data, congruence or universal quantifier.
    if let [_, _, _, domain, given, over, modulus, all, _] = inputs
        && [domain, given, over, modulus, all]
            .iter()
            .any(|v| !matches!(v, Value::Nothing))
    {
        return Ok(EvidenceLevel::Unsupported);
    }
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
    let unknowns = ctx.claim_call(BuiltinFunction::Tuple, &items)?;
    check_payload(ctx, &[*equations, unknowns, *result])
}

pub(crate) fn check_payload(ctx: &Ctx<'_>, payload: &[Expr]) -> Result<EvidenceLevel, Error> {
    let &[equations, unknowns, result] = payload else {
        return Ok(EvidenceLevel::Failed);
    };
    ctx.check()?;
    let mut forms = Vec::new();
    if !read_forms(ctx, equations, &mut forms)? || forms.is_empty() {
        return Ok(Unsupported);
    }
    let Some(&[header, listed, sets]) = named(ctx, result, "solution")? else {
        return Ok(Unsupported);
    };
    // A mismatched header cannot earn evidence. Still check the proposed
    // members against the input: a wrong or missing root can refute it.
    let bound = header_matches_forms(ctx, &forms, header)?;
    let mut vars = tuple_items(ctx, unknowns)?;
    let declared = tuple_items(ctx, listed)?;
    let explicit = !vars.is_empty();
    if !explicit {
        vars = declared.clone()
    }
    if vars.is_empty() || vars != declared || vars.len() > 64 {
        return Ok(Unsupported);
    }
    for (i, &v) in vars.iter().enumerate() {
        if !matches!(ctx.view(v)?, NodeView::Symbol(_)) || vars[..i].contains(&v) {
            return Ok(Unsupported);
        }
    }
    let mut level = NumericallyChecked;
    let mut any = false;
    let cases = read_cases(ctx, sets)?;
    if cases.is_empty() {
        return Ok(Unsupported);
    }
    if let ([form], [unknown], Some(roots)) = (
        forms.as_slice(),
        vars.as_slice(),
        finite_members(ctx, sets)?,
    ) && explicit
        && let NodeView::Symbol(id) = ctx.view(*unknown)?
        && match ctx.symbol_definition(id)?.domain {
            None => true,
            Some(domain) => matches!(named(ctx, domain, "Complexes")?, Some([])),
        }
        && let Some(n) = complete(ctx, *form, *unknown, &roots)?
    {
        return Ok(if bound { n } else { Unsupported });
    }
    for (condition, set) in cases {
        let parts = union_parts(ctx, set)?;
        if parts.is_empty() {
            return Ok(Unsupported);
        }
        for part in parts {
            let Some(elements) = set_elements(ctx, part)? else {
                return Ok(Unsupported);
            };
            for element in elements {
                let values = if vars.len() == 1 {
                    vec![element]
                } else {
                    tuple_items(ctx, element)?
                };
                if values.len() != vars.len() {
                    return Ok(EvidenceLevel::Failed);
                }
                any = true;
                for (&u, &value) in vars.iter().zip(&values) {
                    if !in_unknown_domain(ctx, u, value)? {
                        return Ok(Unsupported);
                    }
                }
                for &form in &forms {
                    if !verified_member(ctx, form, condition, &vars, &values)? {
                        level = worse(level, sample(ctx, form, condition, &vars, &values)?);
                    }
                }
            }
        }
    }
    Ok(if bound && any && level != EvidenceLevel::Inconclusive {
        level
    } else {
        Unsupported
    })
}

pub(super) fn attempt<T>(r: Result<T, ArithmeticError>) -> Result<Option<T>, Error> {
    match r {
        Ok(x) => Ok(Some(x)),
        Err(ArithmeticError::Interrupted(i)) => Err(i.into()),
        Err(_) => Ok(None),
    }
}

/// Read the sides separately: never let a simplifying subtraction drop a
/// guard or a pole. The checker operates on the original equation tree.
fn difference(k: Kind, lits: &mut Vec<Rational>) -> Kind {
    if let Kind::Binary(Op::Compare(Relation::Equal, _), l, r) = k {
        let neg = Kind::Literal(lits.len());
        lits.push(Rational::from_integer(Integer::from_i64(-1)));
        Kind::Binary(
            Op::Add,
            l,
            Box::new(Kind::Binary(Op::Multiply, Box::new(neg), r)),
        )
    } else {
        k
    }
}
fn complete(
    ctx: &Ctx<'_>,
    form: Expr,
    x: Expr,
    roots: &[Expr],
) -> Result<Option<EvidenceLevel>, Error> {
    if roots.len() > 64 {
        return Ok(None);
    }
    let mut args = roots.to_vec();
    args.push(form);
    let Some(SolutionTrees {
        mut values,
        mut literals,
        width: 1,
    }) = solution_trees(ctx, &[x], &args)?
    else {
        return Ok(
            indexed_solution(ctx, form, x, roots, true)?.then_some(EvidenceLevel::VerinProved)
        );
    };
    let Some(last) = values.pop() else {
        return Ok(None);
    };
    let e = difference(last, &mut literals);
    let Some(p) = witness::polynomial(ctx, 1, &e, &literals)? else {
        return Ok(None);
    };
    let Some(w) = witness::proposal(witness::euclid(&p, &mut literals, ctx.run()))? else {
        return Ok(None);
    };
    let mut list = Members::End;
    for v in values.into_iter().rev() {
        list = Members::Next(v, Box::new(list))
    }
    let Some((n, proved)) = attempt(core::solve(e, &list, &w, &literals, ctx.run()))? else {
        return Ok(None);
    };
    ctx.check()?;
    if roots.len() < n {
        return Err(Error::new(
            ErrorKind::ClaimRefuted {
                claim: form,
                counterexample: None,
            },
            format!(
                "the solution lists {} values, but the polynomial has {n} distinct roots",
                roots.len()
            ),
        ));
    }
    Ok(proved.then_some(EvidenceLevel::VerinProved))
}

pub(crate) fn matching_equations(ctx: &Ctx<'_>, input: Expr, header: Expr) -> Result<bool, Error> {
    let mut forms = Vec::new();
    Ok(read_forms(ctx, input, &mut forms)?
        && !forms.is_empty()
        && header_matches_forms(ctx, &forms, header)?)
}

// Both replays must check the equations named in the answer. A bare
// expression may be written as expression = 0 in the solution header.
fn header_matches_forms(ctx: &Ctx<'_>, forms: &[Expr], header: Expr) -> Result<bool, Error> {
    let fields = tuple_items(ctx, header)?;
    if fields.len() != forms.len() {
        return Ok(false);
    }
    for (&form, field) in forms.iter().zip(fields) {
        if field != form
            && !matches!(ctx.view(field)?, NodeView::Call { function, arguments: &[l,r] }
            if function == BuiltinFunction::Equal.id() && l == form
                && matches!(ctx.view(r)?,NodeView::Integer(z) if z.is_zero()))
        {
            return Ok(false);
        }
    }
    Ok(true)
}

// Use exact isolation of one common defining polynomial. `count` checks
// the input residual is that polynomial, including its domain. Indices
// must be in range, and an exhaustive answer cannot reuse an index.
fn indexed_solution(
    ctx: &Ctx<'_>,
    form: Expr,
    x: Expr,
    members: &[Expr],
    exhaustive: bool,
) -> Result<bool, Error> {
    let mut polynomial = None;
    let mut indices = Vec::with_capacity(members.len());
    for &e in members {
        let NodeView::Call {
            function,
            arguments: &[lambda, k],
        } = ctx.view(e)?
        else {
            return Ok(false);
        };
        if Some(function) != ctx.registry().function("root") {
            return Ok(false);
        }
        if polynomial.is_some_and(|p| p != lambda) {
            return Ok(false);
        }
        polynomial = Some(lambda);
        let NodeView::Integer(k) = ctx.view(k)? else {
            return Ok(false);
        };
        let Some(index) = k.to_i64().and_then(|i| usize::try_from(i).ok()) else {
            return Ok(false);
        };
        if indices.contains(&index) {
            return Ok(false);
        }
        indices.push(index);
    }
    let Some(lambda) = polynomial else {
        return Ok(false);
    };
    let Some(q) = super::roots::reading::read_lambda(ctx, lambda)? else {
        return Ok(false);
    };
    let Some(n @ 1..=48) = q.degree() else {
        return Ok(false);
    };
    if indices.iter().any(|&k| k >= n) || exhaustive && indices.len() != n {
        return Ok(false);
    }
    let Some(SolutionTrees {
        mut values,
        mut literals,
        width: 1,
    }) = solution_trees(ctx, &[x], &[form])?
    else {
        return Ok(false);
    };
    let Some(e) = values.pop() else {
        return Ok(false);
    };
    let e = difference(e, &mut literals);
    let q_rat = verin_polynomials::RationalPolynomial::from_integer_polynomial(&q);
    let Some(w) = witness::proposal(witness::bezout(q_rat, &mut literals, ctx.run()))? else {
        return Ok(false);
    };
    if attempt(core::count(e, &w, &literals, ctx.run()))? != Some(n) {
        return Ok(false);
    }
    Ok(super::roots::indexed_layout(ctx, &q)?.is_some())
}

fn verified_member(
    ctx: &Ctx<'_>,
    form: Expr,
    condition: Expr,
    vars: &[Expr],
    values: &[Expr],
) -> Result<bool, Error> {
    if let [x] = vars
        && indexed_solution(ctx, form, *x, values, false)?
    {
        return Ok(true);
    }
    let mut args = values.to_vec();
    args.push(form);
    let conjuncts = match ctx.view(condition)? {
        NodeView::Call {
            function,
            arguments,
        } if function == BuiltinFunction::And.id() => arguments,
        _ => std::slice::from_ref(&condition),
    };
    for &g in conjuncts {
        if matches!(ctx.view(g)?,NodeView::Call{function,arguments:[_,_]} if function==BuiltinFunction::Equal.id())
        {
            args.push(g)
        }
    }
    let Some(SolutionTrees {
        values: mut trees,
        mut literals,
        width,
    }) = solution_trees(ctx, vars, &args)?
    else {
        return Ok(false);
    };
    let mut rest = trees.split_off(vars.len()).into_iter();
    let Some(f) = rest.next() else {
        return Ok(false);
    };
    let e = difference(f, &mut literals);
    let r = core::substitute(&e, &trees);
    // An unused replacement must still denote a value. For the symbolic
    // replay restrict replacements and generators to total polynomials.
    if !trees.iter().all(|t| total(t, &literals)) {
        return Ok(false);
    }
    if let Some(Exact::Number(z)) = attempt(eval(&r, &literals, ctx.run()))? {
        return Ok(z.is_zero());
    }
    let mut gs = Vec::new();
    for k in rest {
        let g = difference(k, &mut literals);
        if total(&g, &literals) {
            gs.push(g)
        }
    }
    let Some(c) = witness::combination(ctx, width, &r, gs, &mut literals)? else {
        return Ok(false);
    };
    Ok(attempt(core::residual(width, r, c, &literals, ctx.run()))? == Some(true))
}
fn total(e: &Kind, lits: &[Rational]) -> bool {
    match e {
        Kind::Literal(_) | Kind::Atom(_) => true,
        Kind::Binary(Op::Add | Op::Multiply, a, b) => total(a, lits) && total(b, lits),
        Kind::Binary(Op::Power(_), a, b) => {
            matches!(**b,Kind::Literal(i) if lits[i].denominator()==&Integer::ONE && !lits[i].numerator().is_negative())
                && total(a, lits)
        }
        _ => false,
    }
}

/// Sample in two environments. Values are computed *before* binding any
/// unknown, and a new evaluation cache sees the simultaneous assignments.
fn sample(
    ctx: &Ctx<'_>,
    form: Expr,
    condition: Expr,
    vars: &[Expr],
    values: &[Expr],
) -> Result<EvidenceLevel, Error> {
    let mut roots = values.to_vec();
    roots.push(condition);
    // Do not resample the bound variables: for a closed radical this
    // would repeat the same enclosure at every point. Keep all symbols
    // in the condition and replacements (the old environment).
    let (symbols, functions) = super::points::symbols_and_functions(ctx, &[form])?;
    if functions || symbols.iter().any(|(_, x)| !vars.contains(x)) {
        roots.push(form);
    }
    let outcome = super::sampling::check_at_points(ctx, &roots, |ev| {
        if ev.truth(condition)? != verin_kernel::Truth::True {
            return Ok(Verdict::Skip);
        }

        let mut bindings = Vec::new();
        for &v in values {
            match ev.value(v)? {
                Evaluation::Undefined => return Ok(Verdict::Fails),
                Evaluation::Unknown => return Ok(Verdict::Skip),
                Evaluation::Undecided => return Ok(Verdict::Undecided),
                x => bindings.push(x),
            }
        }
        let mut bound = Evaluator::new(ctx, ev.point(), ev.box_setting(), ev.seed);
        for (&x, y) in vars.iter().zip(bindings) {
            bound.bind(x, y);
        }
        let (a, b) = match ctx.view(form)? {
            NodeView::Call {
                function,
                arguments: &[l, r],
            } if function == BuiltinFunction::Equal.id() => (bound.value(l)?, bound.value(r)?),
            _ => (bound.value(form)?, Evaluation::Value(Gaussian::ZERO)),
        };
        let precision = bound.precision();
        let boxes = bound.needed_boxes();
        if boxes {
            ev.note_needed_boxes()
        }
        if matches!(a, Evaluation::Undefined) || matches!(b, Evaluation::Undefined) {
            return Ok(Verdict::Fails);
        }
        Ok(match agreement(&a, &b, precision, ctx.run())? {
            Agreement::Equal => Verdict::Holds,
            Agreement::Consistent => Verdict::HoldsApproximately,
            Agreement::Different => Verdict::Fails,
            Agreement::Undecided => Verdict::Undecided,
        })
    })?;
    super::finish(ctx, outcome, &roots, || Ok(form), "a listed solution")
}
/// An explicit domain is part of the equation. Substituting a zero
/// residual says nothing about whether the proposed value belongs to it.
pub(crate) fn in_unknown_domain(ctx: &Ctx<'_>, unknown: Expr, member: Expr) -> Result<bool, Error> {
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
    // This path is numerical only. Membership must hold for the whole
    // enclosure, not just its midpoint (e.g. a real irrational root).
    let point = verin_kernel::IdMap::default();
    let mut evaluator = Evaluator::new(ctx, &point, Some(128), 0);
    Ok(evaluator.truth(condition)? == verin_kernel::Truth::True)
}

fn worse(a: EvidenceLevel, b: EvidenceLevel) -> EvidenceLevel {
    fn rank(level: EvidenceLevel) -> u8 {
        match level {
            EvidenceLevel::LeanCertified => 0,
            EvidenceLevel::VerinProved => 1,
            EvidenceLevel::NumericallyChecked => 2,
            EvidenceLevel::Inconclusive => 3,
            EvidenceLevel::Unsupported => 4,
            EvidenceLevel::Failed => 5,
        }
    }
    if rank(b) > rank(a) { b } else { a }
}

/// Preserve the original equations and bare expressions; `false` for a shape the
/// checker does not read.
fn read_forms(ctx: &Ctx<'_>, e: Expr, forms: &mut Vec<Expr>) -> Result<bool, Error> {
    match ctx.view(e)? {
        NodeView::Guarded { .. } => Ok(false),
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
            arguments: [_, _],
        } if function == BuiltinFunction::Equal.id() => {
            forms.push(e);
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
        } if function == BuiltinFunction::Piecewise.id() && arguments.len() % 2 != 0 => vec![],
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
    Ok(match named(ctx, set, "union")? {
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
    let Some((&element, parameters)) =
        named(ctx, part, "ImageSet")?.and_then(|args| args.split_first())
    else {
        return Ok(None);
    };
    if parameters.is_empty() {
        return Ok(None);
    }
    for (i, &p) in parameters.iter().enumerate() {
        if !matches!(ctx.view(p)?, NodeView::Symbol(_)) || parameters[..i].contains(&p) {
            return Ok(None);
        }
    }
    Ok(Some(vec![element]))
}
