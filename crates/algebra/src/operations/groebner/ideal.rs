//! `is_in_ideal(expression, polynomials, variables, modulus=)` and
//! `is_zero_dimensional(polynomials, variables, modulus=)`, both decided
//! by a reduced Gröbner basis in graded reverse lexicographic order.

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, Integer, Value};
use verin_number_theory::Modulus;
use verin_polynomials::{
    MonomialOrder, MultivariateIntegerPolynomial, MultivariateRationalPolynomial,
    is_zero_dimensional,
};

use super::{Ideal, expressions, modular_polynomial, modulus, order_code};
use crate::convert::Builder;
use crate::error::{from_polynomial, invalid_arguments};

const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

/// A basis and, while recording over the rationals, its cofactors.
struct Basis {
    rational: Vec<MultivariateRationalPolynomial>,
    integer: Vec<MultivariateIntegerPolynomial>,
    cofactors: Option<Vec<Vec<MultivariateRationalPolynomial>>>,
}

fn basis(
    ctx: &Ctx<'_>,
    polynomials: &[MultivariateRationalPolynomial],
    modulus: Option<Modulus>,
) -> Result<Basis, Error> {
    if let Some(modulus) = modulus {
        let mut inputs = Vec::with_capacity(polynomials.len());
        for polynomial in polynomials {
            inputs.push(modular_polynomial(ctx, polynomial, modulus)?);
        }
        let integer =
            MultivariateIntegerPolynomial::groebner_basis_modulo(&inputs, modulus, ctx.run())
                .map_err(from_polynomial)?;
        return Ok(Basis {
            rational: Vec::new(),
            integer,
            cofactors: None,
        });
    }
    if ctx.recording() {
        let result =
            MultivariateRationalPolynomial::groebner_basis_with_cofactors(polynomials, ctx.run())
                .map_err(from_polynomial)?;
        return Ok(Basis {
            rational: result.basis,
            integer: Vec::new(),
            cofactors: Some(result.cofactors),
        });
    }
    Ok(Basis {
        rational: MultivariateRationalPolynomial::groebner_basis(polynomials, ctx.run())
            .map_err(from_polynomial)?,
        integer: Vec::new(),
        cofactors: None,
    })
}

pub(crate) fn is_in_ideal_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    const OPERATION: &str = "is_in_ideal";
    let [
        Value::Expr(expression),
        polynomials,
        variables,
        modulus_value,
    ] = arguments
    else {
        return Err(invalid_arguments(
            OPERATION,
            "an expression, a list of polynomials, a list of variables, and a modulus",
        ));
    };
    let polynomials = expressions(OPERATION, "polynomials", polynomials)?;
    let variables = expressions(OPERATION, "variables", variables)?;
    let modulus = modulus(OPERATION, modulus_value)?;
    let mut all = vec![*expression];
    all.extend_from_slice(&polynomials);
    let ideal = Ideal::read(ctx, OPERATION, &all, &variables, ORDER)?;
    let basis = basis(ctx, &ideal.polynomials[1..], modulus)?;
    let member = match modulus {
        Some(modulus) => {
            let element = modular_polynomial(ctx, &ideal.polynomials[0], modulus)?;
            element
                .reduce_modulo(&basis.integer, modulus, ctx.run())
                .map_err(from_polynomial)?
                .1
                .is_zero()
        }
        None => {
            let (quotients, remainder) = ideal.polynomials[0]
                .reduce(&basis.rational, ctx.run())
                .map_err(from_polynomial)?;
            if let Some(rows) = &basis.cofactors {
                record_membership(
                    ctx,
                    arguments,
                    *expression,
                    &polynomials,
                    &variables,
                    &ideal,
                    &basis.rational,
                    rows,
                    &quotients,
                    &remainder,
                )?;
            }
            remainder.is_zero()
        }
    };
    Ok(Value::Bool(member))
}

pub(crate) fn is_zero_dimensional_operation(
    ctx: &Ctx<'_>,
    arguments: &[Value],
) -> Result<Value, Error> {
    const OPERATION: &str = "is_zero_dimensional";
    let [polynomials, variables, modulus_value] = arguments else {
        return Err(invalid_arguments(
            OPERATION,
            "a list of polynomials, a list of variables, and a modulus",
        ));
    };
    let polynomials = expressions(OPERATION, "polynomials", polynomials)?;
    let variables = expressions(OPERATION, "variables", variables)?;
    let modulus = modulus(OPERATION, modulus_value)?;
    let ideal = Ideal::read(ctx, OPERATION, &polynomials, &variables, ORDER)?;
    let basis = basis(ctx, &ideal.polynomials, modulus)?;
    let leading: Vec<_> = match modulus {
        Some(_) => basis
            .integer
            .iter()
            .map(|p| p.terms()[0].0.clone())
            .collect(),
        None => basis
            .rational
            .iter()
            .map(|p| p.terms()[0].0.clone())
            .collect(),
    };
    // In zero variables the empty basis has the single empty tuple as its
    // zero. A constant leading monomial still denotes the unit ideal.
    let answer = if leading.is_empty() {
        variables.is_empty()
    } else {
        is_zero_dimensional(&leading)
    };
    if let Some(rows) = &basis.cofactors {
        let tuple = |items: &[Expr]| ctx.claim_call(BuiltinFunction::Tuple, items);
        let mut builder = Builder::new(ctx, &ideal.generators)?;
        let (elements, cofactors) = built_basis(ctx, &ideal, &mut builder, &basis.rational, rows)?;
        let code = ctx.integer(Integer::from_i64(order_code(ORDER)))?;
        let zero = ctx.integer(Integer::ZERO)?;
        let payload = vec![
            tuple(&polynomials)?,
            tuple(&variables)?,
            code,
            zero,
            tuple(&elements)?,
            cofactors,
        ];
        let result = ctx.claim_call(
            if answer {
                BuiltinFunction::True
            } else {
                BuiltinFunction::False
            },
            &[],
        )?;
        let claim = ctx.claim_call(BuiltinFunction::Tuple, &[payload[0], payload[1], result])?;
        crate::certificates::record_step(
            ctx,
            OPERATION,
            arguments.to_vec(),
            Value::Bool(answer),
            claim,
            "zero_dimensional",
            payload,
        )?;
    }
    Ok(Value::Bool(answer))
}

/// The basis elements and `tuple(tuple(cofactors)...)` as expressions.
fn built_basis(
    ctx: &Ctx<'_>,
    ideal: &Ideal,
    builder: &mut Builder<'_, '_>,
    basis: &[MultivariateRationalPolynomial],
    rows: &[Vec<MultivariateRationalPolynomial>],
) -> Result<(Vec<Expr>, Expr), Error> {
    let mut elements = Vec::with_capacity(basis.len());
    let mut tuples = Vec::with_capacity(rows.len());
    for (element, row) in basis.iter().zip(rows) {
        elements.push(ideal.rational_expression(builder, element)?);
        let mut built = Vec::with_capacity(row.len());
        for cofactor in row {
            built.push(ideal.rational_expression(builder, cofactor)?);
        }
        tuples.push(ctx.claim_call(BuiltinFunction::Tuple, &built)?);
    }
    Ok((elements, ctx.claim_call(BuiltinFunction::Tuple, &tuples)?))
}

/// Records `is_in_ideal` with an `ideal_membership` certificate: payload
/// `[expression, tuple(polynomials), tuple(variables), order code,
/// tuple(basis), tuple(tuple(cofactors)...), remainder, tuple(quotients)]`:
/// the basis is a Gröbner basis of the polynomials (with cofactors), and
/// `expression = Σ quotients[i] basis[i] + remainder` with the remainder
/// reduced; the expression is a member exactly when the remainder is zero.
#[allow(clippy::too_many_arguments)]
fn record_membership(
    ctx: &Ctx<'_>,
    arguments: &[Value],
    expression: Expr,
    polynomials: &[Expr],
    variables: &[Expr],
    ideal: &Ideal,
    basis: &[MultivariateRationalPolynomial],
    rows: &[Vec<MultivariateRationalPolynomial>],
    quotients: &[MultivariateRationalPolynomial],
    remainder: &MultivariateRationalPolynomial,
) -> Result<(), Error> {
    let member = remainder.is_zero();
    let tuple = |items: &[Expr]| ctx.claim_call(BuiltinFunction::Tuple, items);
    let mut builder = Builder::new(ctx, &ideal.generators)?;
    let (elements, cofactors) = built_basis(ctx, ideal, &mut builder, basis, rows)?;
    let mut built = Vec::with_capacity(quotients.len());
    for quotient in quotients {
        built.push(ideal.rational_expression(&mut builder, quotient)?);
    }
    let remainder = ideal.rational_expression(&mut builder, remainder)?;
    let code = ctx.integer(Integer::from_i64(order_code(ORDER)))?;
    let polynomials = tuple(polynomials)?;
    let variables = tuple(variables)?;
    let payload = vec![
        expression,
        polynomials,
        variables,
        code,
        tuple(&elements)?,
        cofactors,
        remainder,
        tuple(&built)?,
    ];
    let result = ctx.claim_call(
        if member {
            BuiltinFunction::True
        } else {
            BuiltinFunction::False
        },
        &[],
    )?;
    let claim = ctx.claim_call(
        BuiltinFunction::Tuple,
        &[expression, polynomials, variables, remainder, result],
    )?;
    crate::certificates::record_step(
        ctx,
        "is_in_ideal",
        arguments.to_vec(),
        Value::Bool(member),
        claim,
        "ideal_membership",
        payload,
    )
}
