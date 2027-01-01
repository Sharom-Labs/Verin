//! `degree(expression, variables)`.

use verin_api::*;
use verin_kernel::{Ctx, Error, ErrorKind, Integer, SymbolOptions};

use crate::support::*;

fn degree(ctx: &Ctx<'_>, expression: &str, variables: &[&str]) -> Result<Integer, Error> {
    let expression = parse(ctx, expression);
    let variables: Vec<_> = variables.iter().map(|v| parse(ctx, v)).collect();
    ctx.degree(expression, &variables, DegreeOptions::default())
}

fn degree_of(expression: &str, variables: &[&str]) -> Option<i64> {
    with_ctx(|ctx| Ok(degree(ctx, expression, variables)?.to_i64()))
}

#[test]
fn total_degrees_in_the_chosen_variables() {
    assert_eq!(degree_of("x**2*y + x*y**3 + z**5", &["x", "y"]), Some(4));
    assert_eq!(degree_of("x**2*y + x*y**3 + z**5", &["x"]), Some(2));
    assert_eq!(degree_of("x**2*y + x*y**3 + z**5", &["z"]), Some(5));
    assert_eq!(degree_of("y", &["x"]), Some(0));
    // Products and powers are read expanded: (x + 1)^2 - x^2 = 2x + 1.
    assert_eq!(degree_of("(x + 1)**2 - x**2", &["x"]), Some(1));
    assert_eq!(degree_of("(x + I)*(x - I) - x**2", &["x"]), Some(0));
}

#[test]
fn vanishing_radical_coefficients_do_not_raise_the_degree() {
    assert_eq!(
        degree_of("x + ((1 + sqrt(2))**2 - 3 - 2*sqrt(2))*x**5", &["x"]),
        Some(1)
    );
}

#[test]
fn vanishing_reciprocal_root_coefficients_do_not_raise_the_degree() {
    // t = 2^(-1/3): the expanded constant term is 1 + t^3 = 3/2.
    assert_eq!(
        degree_of(
            "x**2 + ((1 + 2**(-1/3))**3 - 3/2 - 3*2**(-1/3) - 3*2**(-2/3))*x**4",
            &["x"]
        ),
        Some(2)
    );
}

#[test]
fn zero_has_no_degree_and_variables_must_be_indeterminates() {
    with_ctx(|ctx| {
        let zero = degree(ctx, "x - x", &["x"]);
        assert!(zero.is_err_and(|e| matches!(e.kind, ErrorKind::Undefined { .. })));
        for variable in ["x**2", "I", "2"] {
            let result = degree(ctx, "x + 1", &[variable]);
            assert!(result.is_err_and(|e| matches!(e.kind, ErrorKind::InvalidArgument { .. })));
        }
        Ok(())
    });
}

#[test]
fn a_numeric_root_is_a_coefficient_not_a_degree_variable() {
    with_ctx(|ctx| {
        let result = degree(ctx, "x + 1", &["sqrt(2)"]);
        assert!(result.is_err_and(|e| matches!(e.kind, ErrorKind::InvalidArgument { .. })));
        Ok(())
    });
}

#[test]
fn parts_that_depend_on_a_variable_are_not_coefficients() {
    with_ctx(|ctx| {
        let result = degree(ctx, "sin(x)*y + x", &["x"]);
        assert!(super::is_not_polynomial(result));
        // Nor where the variable occurs nowhere else.
        for hidden in ["sin(x)", "sin(x)*y + 1", "x**y"] {
            assert!(
                super::is_not_polynomial(degree(ctx, hidden, &["x"])),
                "{hidden}"
            );
        }
        assert_eq!(degree(ctx, "sin(x)*y**2 + x", &["y"])?.to_i64(), Some(2));
        // A variable the expression does not use.
        assert_eq!(degree(ctx, "y", &["x", "sin(z)"])?.to_i64(), Some(0));
        Ok(())
    });
}

#[test]
fn a_repeated_variable_is_an_error_not_counted_twice() {
    with_ctx(|ctx| {
        let result = degree(ctx, "x**2 + 1", &["x", "x", "y"]);
        assert!(result.is_err_and(|e| matches!(e.kind, ErrorKind::InvalidArgument { .. })));
        Ok(())
    });
}

#[test]
fn a_value_at_an_operator_over_the_variable_is_not_a_coefficient() {
    with_ctx(|ctx| {
        let registered = |name| ctx.registry().function(name).unwrap();
        let complexes = ctx.construct(registered("Complexes"), &[])?;
        let one = ctx.integer(Integer::ONE)?;
        let space = ctx.construct(registered("Functions"), &[complexes, one])?;
        let options = SymbolOptions {
            domain: Some(space),
            ..SymbolOptions::default()
        };
        let f = ctx.symbol("f", options)?;
        // f of the operator that gives x for every function.
        let x = parse(ctx, "x");
        let operator = ctx.build_operator(None, ctx.lambda(1, x)?)?;
        let value = ctx.apply(f, &[operator])?;
        let result = ctx.degree(value, &[x], DegreeOptions::default());
        assert!(super::is_not_polynomial(result));
        Ok(())
    });
}
