//! `groebner_basis`, `reduce`, `is_in_ideal`, and `is_zero_dimensional`.

use verin_kernel::{Ctx, Error, ErrorKind, Integer, Value};

use crate::support::*;

/// A list of parsed expressions from `"a, b, c"`, or the empty string.
pub fn list(ctx: &Ctx<'_>, items: &str) -> Value {
    Value::List(
        items
            .split(", ")
            .filter(|_| !items.is_empty())
            .map(|item| Value::Expr(parse(ctx, item)))
            .collect(),
    )
}

pub fn modulus(value: Option<i64>) -> Value {
    value.map_or(Value::Nothing, |p| Value::Integer(Integer::from_i64(p)))
}

/// The printed basis of `polynomials` in `variables`.
pub fn basis(
    ctx: &Ctx<'_>,
    polynomials: &str,
    variables: &str,
    order: &str,
    prime: Option<i64>,
) -> Result<Vec<String>, Error> {
    let arguments = [
        list(ctx, polynomials),
        list(ctx, variables),
        Value::Text(order.into()),
        modulus(prime),
    ];
    let Value::List(items) = ctx.call_named("groebner_basis", &arguments)? else {
        panic!("groebner_basis returns a list");
    };
    Ok(items
        .iter()
        .map(|item| match item {
            Value::Expr(e) => text(ctx, *e),
            _ => panic!("a basis holds expressions"),
        })
        .collect())
}

fn texts(ctx: &Ctx<'_>, expected: &[&str]) -> Vec<String> {
    expected.iter().map(|e| text(ctx, parse(ctx, e))).collect()
}

#[test]
fn bases_in_each_order() {
    with_ctx(|ctx| {
        let f = "x*y - 2*y, 2*y**2 - x**2";
        assert_eq!(
            basis(ctx, f, "x, y", "graded_reverse_lexicographic", None)?,
            texts(ctx, &["y**3 - 2*y", "x**2 - 2*y**2", "x*y - 2*y"])
        );
        assert_eq!(
            basis(ctx, f, "x, y", "lexicographic", None)?,
            texts(ctx, &["x**2 - 2*y**2", "x*y - 2*y", "y**3 - 2*y"])
        );
        // The variables' order decides lexicographic order.
        assert_eq!(
            basis(ctx, f, "y, x", "lexicographic", None)?,
            texts(ctx, &["2*y**2 - x**2", "x*y - 2*y", "x**3 - 2*x**2"])
        );
        // Rational inputs give primitive integer elements.
        assert_eq!(
            basis(ctx, "x/2 - y/3, y**2 - 1", "x, y", "lexicographic", None)?,
            texts(ctx, &["3*x - 2*y", "y**2 - 1"])
        );
        assert_eq!(
            basis(ctx, "x*y - 1, y", "x, y", "lexicographic", None)?,
            ["1"]
        );
        assert!(basis(ctx, "0", "x", "lexicographic", None)?.is_empty());
        Ok(())
    });
}

#[test]
fn bases_modulo_a_prime_are_monic_and_balanced() {
    with_ctx(|ctx| {
        assert_eq!(
            basis(ctx, "x**2 + 1, x + 1", "x", "lexicographic", Some(2))?,
            ["x + 1"]
        );
        assert_eq!(
            basis(ctx, "3*x*y - 1, y**2 - 2", "x, y", "lexicographic", Some(7))?,
            texts(ctx, &["x + y", "y**2 - 2"])
        );
        Ok(())
    });
}

#[test]
fn invalid_arguments_are_refused() {
    with_ctx(|ctx| {
        let kind = |result: Result<Vec<String>, Error>| result.map_err(|e| e.kind);
        assert!(matches!(
            kind(basis(ctx, "x + a", "x", "lexicographic", None)),
            Err(ErrorKind::NotPolynomial)
        ));
        assert!(matches!(
            kind(basis(ctx, "x", "x", "lex", None)),
            Err(ErrorKind::InvalidArgument { .. })
        ));
        assert!(matches!(
            kind(basis(ctx, "x", "x", "lexicographic", Some(6))),
            Err(ErrorKind::InvalidArgument { .. })
        ));
        assert!(matches!(
            kind(basis(ctx, "x", "x, x", "lexicographic", None)),
            Err(ErrorKind::InvalidArgument { .. })
        ));
        assert!(matches!(
            kind(basis(ctx, "1/x", "x", "lexicographic", None)),
            Err(ErrorKind::NotPolynomial)
        ));
        Ok(())
    });
}

fn call(ctx: &Ctx<'_>, operation: &str, arguments: Vec<Value>) -> Result<Value, Error> {
    ctx.call_named(operation, &arguments)
}

#[test]
fn reduce_by_a_list() {
    with_ctx(|ctx| {
        let arguments = vec![
            Value::Expr(parse(ctx, "x**2*y + x*y**2 + y**2")),
            list(ctx, "x*y - 1, y**2 - 1"),
            list(ctx, "x, y"),
            Value::Text("lexicographic".into()),
            Value::Nothing,
        ];
        let Value::Expr(remainder) = call(ctx, "reduce", arguments)? else {
            panic!("reduce returns an expression")
        };
        assert_eq!(text(ctx, remainder), text(ctx, parse(ctx, "x + y + 1")));
        let by_zero = vec![
            Value::Expr(parse(ctx, "x")),
            list(ctx, "0"),
            list(ctx, "x"),
            Value::Text("lexicographic".into()),
            Value::Nothing,
        ];
        assert!(matches!(
            call(ctx, "reduce", by_zero).map_err(|e| e.kind),
            Err(ErrorKind::Undefined { .. })
        ));
        Ok(())
    });
}

#[test]
fn ideal_membership_and_dimension() {
    with_ctx(|ctx| {
        let member = |e: &str, prime: Option<i64>| {
            let arguments = vec![
                Value::Expr(parse(ctx, e)),
                list(ctx, "x**2 + y**2 - 1, x - y"),
                list(ctx, "x, y"),
                modulus(prime),
            ];
            call(ctx, "is_in_ideal", arguments)
        };
        assert!(matches!(member("2*y**2 - 1", None)?, Value::Bool(true)));
        assert!(matches!(member("y**2 - 1", None)?, Value::Bool(false)));
        // Modulo 3: 2 y^2 - 1 = -(y^2 - 1)... y^2 - 1 = 2*(2 y^2 - 1) - 3 y^2 + 1.
        assert!(matches!(member("y**2 + 1", Some(3))?, Value::Bool(true)));
        let dimension = |f: &str, v: &str| {
            call(
                ctx,
                "is_zero_dimensional",
                vec![list(ctx, f), list(ctx, v), Value::Nothing],
            )
        };
        assert!(matches!(dimension("x, y", "x, y")?, Value::Bool(true)));
        assert!(matches!(
            dimension("x**3 + y**2", "x, y")?,
            Value::Bool(false)
        ));
        assert!(matches!(dimension("x, x - 1", "x")?, Value::Bool(false)));
        Ok(())
    });
}

#[test]
fn modular_coefficients_are_mapped_into_the_field_before_division() {
    with_ctx(|ctx| {
        let p = |input| Value::Expr(parse(ctx, input));
        let reduce = |input, divisors| {
            call(
                ctx,
                "reduce",
                vec![
                    p(input),
                    list(ctx, divisors),
                    list(ctx, "x"),
                    Value::Text("lexicographic".into()),
                    modulus(Some(5)),
                ],
            )
        };
        let Value::Expr(answer) = reduce("x + 1/2", "x")? else {
            panic!("expected a remainder")
        };
        assert_eq!(answer, parse(ctx, "-2")); // 1/2 is 3 modulo 5.
        assert!(matches!(
            reduce("x", "x/5 + 1").unwrap_err().kind,
            ErrorKind::InvalidArgument { .. }
        ));
        assert!(matches!(
            basis(ctx, "x/5 + 1", "x", "lexicographic", Some(5))
                .unwrap_err()
                .kind,
            ErrorKind::InvalidArgument { .. }
        ));
        for (op, args) in [
            (
                "is_in_ideal",
                vec![
                    p("x/5 + 1"),
                    list(ctx, "x"),
                    list(ctx, "x"),
                    modulus(Some(5)),
                ],
            ),
            (
                "is_in_ideal",
                vec![
                    p("x"),
                    list(ctx, "x/5 + 1"),
                    list(ctx, "x"),
                    modulus(Some(5)),
                ],
            ),
            (
                "is_zero_dimensional",
                vec![list(ctx, "x/5 + 1"), list(ctx, "x"), modulus(Some(5))],
            ),
        ] {
            assert!(matches!(
                call(ctx, op, args).unwrap_err().kind,
                ErrorKind::InvalidArgument { .. }
            ));
        }
        Ok(())
    });
}

#[test]
fn zero_variables_has_one_solution_unless_a_constant_excludes_it() {
    with_ctx(|ctx| {
        for prime in [None, Some(3)] {
            let dimension = |f: &str, v: &str| {
                call(
                    ctx,
                    "is_zero_dimensional",
                    vec![list(ctx, f), list(ctx, v), modulus(prime)],
                )
            };
            assert!(matches!(dimension("", "")?, Value::Bool(true)));
            assert!(matches!(dimension("0", "")?, Value::Bool(true)));
            assert!(matches!(dimension("1", "")?, Value::Bool(false)));
            assert!(matches!(dimension("3", "")?, Value::Bool(value) if value == prime.is_some()));
            assert!(matches!(dimension("", "x")?, Value::Bool(false)));
        }
        Ok(())
    });
}
