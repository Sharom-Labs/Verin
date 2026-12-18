//! `degree(expression, variables)`: the total degree in `variables`, the
//! other generators being coefficients. Numeric roots reduce first, by
//! `I**2 = -1`, `√2**2 = 2`, and so on.
//! The zero polynomial has no degree (`Undefined`).

use verin_kernel::{BuiltinFunction, Ctx, Error, ErrorKind, Expr, Integer, NodeKind, Value};

use super::split_guards;
use crate::convert::{Generators, Mode, to_polynomial};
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
    generators.check_independent(ctx, &indices, "degree")?;
    // Numeric roots (`I`, `√2`) by their relations, so a coefficient such
    // as `(1 + √2)**2 - 3 - 2*√2` is zero, not `t**2 - 2`.
    let polynomial = reduce_roots(ctx, to_polynomial(ctx, &generators, value)?, &roots)?;
    if polynomial.is_zero() {
        return Err(Error::new(
            ErrorKind::Undefined { condition: None },
            "the zero polynomial has no degree",
        ));
    }
    let mut degree: u64 = 0;
    for (monomial, _) in polynomial.terms() {
        let exponents = monomial.exponents();
        let term: u64 = indices
            .iter()
            .map(|&index| u64::from(exponents[index]))
            .sum();
        degree = degree.max(term);
    }
    let degree = Integer::from_u64(degree);
    if ctx.recording() {
        let listed = ctx.construct_builtin(BuiltinFunction::Tuple, &variable_expressions)?;
        let value = ctx.integer(degree.clone())?;
        let claim = ctx.construct_builtin(BuiltinFunction::Tuple, &[*expression, listed, value])?;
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
