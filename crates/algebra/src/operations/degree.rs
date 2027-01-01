//! `degree(expression, variables)`: the total degree in `variables`, the
//! other generators being coefficients. Numeric roots reduce first, by
//! `I**2 = -1`, `√2**2 = 2`, and so on.
//! The zero polynomial has no degree (`Undefined`).

use std::collections::BTreeMap;

use verin_kernel::{
    BuiltinFunction, Ctx, Error, ErrorKind, EvidenceLevel, Expr, Integer, NodeKind, NodeView,
    Rational, Value,
};
use verin_polynomials::{Monomial, MultivariateRationalPolynomial as Polynomial};

use super::split_guards;
use crate::convert::{Generators, Mode, to_expression, to_polynomial};
use crate::error::invalid_arguments;
use crate::ring::{numeric_roots, reduce_roots};

pub(crate) fn degree_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let [Value::Expr(expression), Value::List(variables)] = arguments else {
        return Err(invalid_arguments(
            "degree",
            "an expression and a list of variables",
        ));
    };
    let mut variable_expressions = Vec::with_capacity(variables.len());
    for variable in variables {
        let Value::Expr(variable) = variable else {
            return Err(invalid_arguments("degree", "a list of variables"));
        };
        variable_expressions.push(*variable);
    }
    let compact = crate::compact(ctx, *expression)?;
    let (value, _) = split_guards(
        ctx,
        match compact {
            Some(e) => e,
            None => ctx.force(*expression)?,
        },
    )?;
    if compact.is_some()
        && !ctx.recording()
        && variable_expressions.iter().enumerate().all(|(i, v)| {
            matches!(ctx.view(*v), Ok(verin_kernel::NodeView::Symbol(_)))
                && !variable_expressions[..i].contains(v)
        })
        && let Some(d) =
            crate::compact::degree(ctx, value, &variable_expressions, &mut Default::default())?
    {
        return Ok(Value::Integer(Integer::from_u64(d)));
    }
    if let Some(d) = crate::scoped::degree(ctx, value, &variable_expressions)? {
        return Ok(d);
    }
    // Preserve factored closed coefficients (e.g. a powered log identity)
    // before formal expansion, without rewriting requested opaque variables.
    let value = if variable_expressions
        .iter()
        .all(|&v| matches!(ctx.view(v), Ok(NodeView::Symbol(_))))
    {
        crate::zero::normalize(ctx, value)?
    } else {
        value
    };
    let mut generators = Generators::of(ctx, &[value], Mode::NumericRoots)?;
    let indices = match variable_indices(ctx, &generators, &variable_expressions)? {
        Some(indices) => indices,
        None => {
            // A variable that is not a symbol and does not occur: read it
            // too, so it is validated like the others.
            let mut all = Vec::with_capacity(variable_expressions.len() + 1);
            all.push(value);
            all.extend(&variable_expressions);
            generators = Generators::of(ctx, &all, Mode::NumericRoots)?;
            variable_indices(ctx, &generators, &variable_expressions)?.ok_or_else(not_a_variable)?
        }
    };
    for (position, index) in indices.iter().enumerate() {
        if indices[..position].contains(index) {
            return Err(invalid_arguments(
                "degree",
                "a list of distinct variables (a variable is repeated)",
            ));
        }
    }
    let roots = numeric_roots(ctx, &generators)?;
    if roots.iter().any(|root| indices.contains(&root.index)) {
        return Err(not_a_variable());
    }
    generators.check_independent(ctx, &indices, &variable_expressions, "degree")?;
    // Numeric roots (`I`, `√2`) by their relations, so a coefficient such
    // as `(1 + √2)**2 - 3 - 2*√2` is zero, not `t**2 - 2`.
    let polynomial = reduce_roots(ctx, to_polynomial(ctx, &generators, value)?, &roots)?;
    let degree = Integer::from_u64(
        semantic_degree(ctx, &generators, &polynomial, &indices)?.ok_or_else(|| {
            Error::new(
                ErrorKind::Undefined { condition: None },
                "the zero polynomial has no degree",
            )
        })?,
    );
    if ctx.recording() {
        let listed = ctx.claim_call(BuiltinFunction::Tuple, &variable_expressions)?;
        let value = ctx.integer(degree.clone())?;
        let claim = ctx.claim_call(BuiltinFunction::Tuple, &[*expression, listed, value])?;
        crate::certificates::record_step(
            ctx,
            "degree",
            arguments.to_vec(),
            Value::Integer(degree.clone()),
            claim,
            "degree",
            vec![*expression, listed, value],
        )?;
    }
    Ok(Value::Integer(degree))
}

/// The generator ring overestimates the degree if related atoms cancel in
/// a leading coefficient. Group terms by the selected powers and discard
/// such a coefficient only with an exact, domain-preserving zero proof.
fn semantic_degree(
    ctx: &Ctx<'_>,
    generators: &Generators,
    p: &Polynomial,
    indices: &[usize],
) -> Result<Option<u64>, Error> {
    let degree = |m: &Monomial| {
        indices
            .iter()
            .map(|&i| u64::from(m.exponents()[i]))
            .sum::<u64>()
    };
    if !generators.expressions.iter().enumerate().any(|(i, &e)| {
        !indices.contains(&i)
            && matches!(
                ctx.view(e),
                Ok(NodeView::Call { .. } | NodeView::Apply { .. })
            )
    }) {
        return Ok(p.terms().iter().map(|(m, _)| degree(m)).max());
    }
    type Terms = Vec<(Monomial, Rational)>;
    let mut coefficients = BTreeMap::<(u64, Vec<u32>), Terms>::new();
    for (m, value) in p.terms() {
        ctx.check()?;
        let mut rest = m.exponents().to_vec();
        let powers = indices
            .iter()
            .map(|&i| std::mem::take(&mut rest[i]))
            .collect();
        coefficients
            .entry((degree(m), powers))
            .or_default()
            .push((Monomial::new(rest), value.clone()));
    }
    for ((degree, _), terms) in coefficients.into_iter().rev() {
        let term_count = terms.len();
        let coefficient = Polynomial::new(generators.count(), p.order(), terms, ctx.run())
            .map_err(crate::error::from_polynomial)?;
        let value = crate::zero::normalize(ctx, to_expression(ctx, generators, &coefficient)?)?;
        match crate::zero::classify(ctx, value)? {
            crate::zero::Zero::Yes => continue,
            crate::zero::Zero::No => return Ok(Some(degree)),
            crate::zero::Zero::Symbolic => {}
        }
        // Preserve exact symbolic identities too (e.g. sin²(x)+cos²(x)).
        if (2..=32).contains(&term_count)
            && let Some(simplify) = ctx.operation("simplify")
        {
            let zero = Value::Expr(ctx.integer(Integer::ZERO)?);
            let input = [Value::Expr(value)];
            if ctx.call(simplify, &input)? == zero {
                let mut proved = false;
                for checker in ctx.registry().checkers(simplify) {
                    match checker(ctx, &input, &zero) {
                        Ok(level) if level <= EvidenceLevel::VerinProved => proved = true,
                        Ok(_)
                        | Err(Error {
                            kind: ErrorKind::ClaimRefuted { .. },
                            ..
                        }) => {}
                        Err(error) => return Err(error),
                    }
                }
                if proved {
                    continue;
                }
            }
        }
        return Ok(Some(degree));
    }
    Ok(None)
}

/// The generator index of each variable that occurs; symbols that do not
/// occur are skipped. `None` when a variable is neither.
fn variable_indices(
    ctx: &Ctx<'_>,
    generators: &Generators,
    variables: &[Expr],
) -> Result<Option<Vec<usize>>, Error> {
    let mut indices = Vec::with_capacity(variables.len());
    for &variable in variables {
        match generators.index_of(variable) {
            Some(index) => indices.push(index),
            None if ctx.node_kind(variable)? == NodeKind::Symbol => {}
            None => return Ok(None),
        }
    }
    Ok(Some(indices))
}

pub(crate) fn not_a_variable() -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: "variable".into(),
        },
        "a variable must be a symbol or another indeterminate, such as x or sin(y), that the expressions use only to nonnegative integer powers",
    )
}
