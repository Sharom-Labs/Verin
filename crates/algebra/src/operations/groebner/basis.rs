//! `groebner_basis(polynomials, variables, order=, modulus=)`.

use verin_core_functions::border::{Answer, Input, keeping};
use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, Integer, Rational, Value};
use verin_number_theory::Modulus;
use verin_polynomials::{MultivariateIntegerPolynomial, MultivariateRationalPolynomial};

use super::{
    Ideal, cleared_with_factor, expressions, modular_polynomial, modulus, order, order_code,
};
use crate::convert::Builder;
use crate::error::{from_polynomial, invalid_arguments};

const OPERATION: &str = "groebner_basis";

pub(crate) fn groebner_basis_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    keeping(ctx, arguments, groebner_basis)
}

fn groebner_basis(ctx: &Ctx<'_>, input: Input<'_>) -> Result<Answer, Error> {
    let arguments = input.arguments();
    let [polynomials, variables, order_name, modulus_value] = arguments else {
        return Err(invalid_arguments(
            OPERATION,
            "a list of polynomials, a list of variables, an order, and a modulus",
        ));
    };
    let polynomials = expressions(OPERATION, "polynomials", polynomials)?;
    let variables = expressions(OPERATION, "variables", variables)?;
    let order = order(OPERATION, order_name)?;
    let modulus = modulus(OPERATION, modulus_value)?;
    let ideal = Ideal::read(ctx, OPERATION, &polynomials, &variables, order)?;
    let mut builder = Builder::new(ctx, &ideal.generators)?;
    let recording = ctx.recording();
    let mut cofactor_rows: Option<Vec<Vec<Expr>>> = None;
    let elements: Vec<MultivariateIntegerPolynomial> = match modulus {
        Some(modulus) => {
            let inputs = ideal
                .polynomials
                .iter()
                .map(|p| modular_polynomial(ctx, p, modulus))
                .collect::<Result<Vec<_>, _>>()?;
            MultivariateIntegerPolynomial::groebner_basis_modulo(&inputs, modulus, ctx.run())
                .map_err(from_polynomial)?
        }
        None if recording => {
            let result = MultivariateRationalPolynomial::groebner_basis_with_cofactors(
                &ideal.polynomials,
                ctx.run(),
            )
            .map_err(from_polynomial)?;
            let mut elements = Vec::with_capacity(result.basis.len());
            let mut rows = Vec::with_capacity(result.basis.len());
            for (element, cofactors) in result.basis.iter().zip(&result.cofactors) {
                let (integer, factor) = cleared_with_factor(ctx, element)?;
                let mut row = Vec::with_capacity(cofactors.len());
                for cofactor in cofactors {
                    let scaled = scale(ctx, cofactor, &factor)?;
                    row.push(ideal.rational_expression(&mut builder, &scaled)?);
                }
                rows.push(row);
                elements.push(integer);
            }
            cofactor_rows = Some(rows);
            elements
        }
        None => {
            let inputs = ideal.integer_polynomials(ctx)?;
            MultivariateIntegerPolynomial::groebner_basis(&inputs, ctx.run())
                .map_err(from_polynomial)?
        }
    };
    let mut values = Vec::with_capacity(elements.len());
    for element in &elements {
        let expression = ideal.integer_expression(&mut builder, element, modulus)?;
        values.push(expression);
    }
    let answer = input.attach_all(ctx, &values)?;
    if recording {
        record(
            ctx,
            arguments,
            &polynomials,
            &variables,
            &ideal,
            modulus,
            &answer,
            cofactor_rows,
        )?;
    }
    Ok(answer)
}

/// `polynomial * factor`.
fn scale(
    ctx: &Ctx<'_>,
    polynomial: &MultivariateRationalPolynomial,
    factor: &Integer,
) -> Result<MultivariateRationalPolynomial, Error> {
    let constant = MultivariateRationalPolynomial::constant(
        polynomial.variable_count(),
        polynomial.order(),
        Rational::from_integer(factor.clone()),
    );
    polynomial
        .multiply(&constant, ctx.run())
        .map_err(from_polynomial)
}

/// Records the step with a `groebner_basis` certificate: payload
/// `[tuple(polynomials), tuple(variables), order code, modulus (0 for the
/// rationals), tuple(basis)]`, followed over the rationals by
/// `tuple(tuple(cofactors of basis[i])...)` with `basis[i] = Σ_j
/// cofactors[i][j] * polynomials[j]`.
#[allow(clippy::too_many_arguments)]
fn record(
    ctx: &Ctx<'_>,
    arguments: &[Value],
    polynomials: &[Expr],
    variables: &[Expr],
    ideal: &Ideal,
    modulus: Option<Modulus>,
    answer: &Answer,
    cofactors: Option<Vec<Vec<Expr>>>,
) -> Result<(), Error> {
    let tuple = |items: &[Expr]| ctx.claim_call(BuiltinFunction::Tuple, items);
    let polynomials = tuple(polynomials)?;
    let variables = tuple(variables)?;
    let basis = tuple(&answer.expressions())?;
    let code = ctx.integer(Integer::from_i64(order_code(ideal.order)))?;
    let modulus = ctx.integer(Integer::from_u64(modulus.map_or(0, |m| m.value())))?;
    let mut payload = vec![polynomials, variables, code, modulus, basis];
    if let Some(rows) = cofactors {
        let mut tuples = Vec::with_capacity(rows.len());
        for row in &rows {
            tuples.push(tuple(row)?);
        }
        payload.push(tuple(&tuples)?);
    }
    let claim = ctx.claim_call(BuiltinFunction::Tuple, &[polynomials, variables, basis])?;
    crate::certificates::record_step(
        ctx,
        OPERATION,
        arguments.to_vec(),
        answer.value().clone(),
        claim,
        "groebner_basis",
        payload,
    )
}
