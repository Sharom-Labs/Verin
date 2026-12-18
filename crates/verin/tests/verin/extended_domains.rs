//! Values that may be infinite: a symbol in `ExtendedReals`,
//! `ExtendedComplexes`, or an interval closed at `∞`, a function with an
//! extended codomain, a quantity with extended values. Nothing proves them
//! finite, so the field laws (`a - a = 0`, `a/a = 1`, distribution) do not
//! hold for them. For each operation the property is the same: the answer
//! is left as built, refused (`NotPolynomial`), or agrees with the input at
//! every infinite point (both undefined, or both the same value).

use verin::*;

use crate::support::with_ctx;

fn parse(ctx: &Ctx<'_>, text: &str) -> Result<Expr, Error> {
    ctx.parse(text, ParseOptions::default())
}

fn line(ctx: &Ctx<'_>, e: Expr) -> String {
    ctx.to_text(e, ToTextOptions::default()).unwrap()
}

/// One way to get a value that may be infinite.
struct Extended {
    /// Declares what `value` needs; returns the value.
    declare: fn(&Ctx<'_>) -> Result<Expr, Error>,
    /// The value's infinite points, as parsed text.
    points: &'static [&'static str],
    /// Whether the value has a physical dimension (no `+ 1` templates).
    dimensioned: bool,
}

fn in_set(ctx: &Ctx<'_>, name: &str, set: &str) -> Result<Expr, Error> {
    let domain = Some(parse(ctx, set)?);
    ctx.symbol(
        name,
        SymbolOptions {
            domain,
            ..SymbolOptions::default()
        },
    )
}

const EXTENDED_REAL: Extended = Extended {
    declare: |ctx| in_set(ctx, "x", "ExtendedReals"),
    points: &["infinity", "-infinity"],
    dimensioned: false,
};

const EXTENDED_COMPLEX: Extended = Extended {
    declare: |ctx| in_set(ctx, "z", "ExtendedComplexes"),
    points: &["complex_infinity"],
    dimensioned: false,
};

const CLOSED_AT_INFINITY: Extended = Extended {
    declare: |ctx| in_set(ctx, "t", "Interval(0, infinity, false, false)"),
    points: &["infinity"],
    dimensioned: false,
};

const EXTENDED_CODOMAIN: Extended = Extended {
    declare: |ctx| {
        in_set(ctx, "f", "Functions(ExtendedReals, 1)")?;
        in_set(ctx, "r", "Reals")?;
        parse(ctx, "f(r)")
    },
    points: &["infinity", "-infinity"],
    dimensioned: false,
};

const EXTENDED_QUANTITY: Extended = Extended {
    declare: |ctx| {
        let kind = verin_units::quantity_kind(ctx, "length")?;
        let quantities = ctx.registry().function("Quantities").unwrap();
        let set = ctx.construct(quantities, &[kind, parse(ctx, "ExtendedReals")?])?;
        ctx.symbol(
            "q",
            SymbolOptions {
                domain: Some(set),
                ..SymbolOptions::default()
            },
        )
    },
    points: &["infinity", "-infinity"],
    dimensioned: true,
};

/// Templates in `X`; the dimensionless ones add numbers.
const HOMOGENEOUS: &[&str] = &["X - X", "X/X", "2*X - X - X", "X*X/X"];
const DIMENSIONLESS: &[&str] = &[
    "(X + 1)**2 - X**2",
    "(X**2 - 1)/(X - 1)",
    "X*(X + 1) - X**2",
    "1/X + 1/(X + 1)",
];

fn templates(extended: &Extended) -> impl Iterator<Item = &'static str> {
    let extra: &[&str] = if extended.dimensioned {
        &[]
    } else {
        DIMENSIONLESS
    };
    HOMOGENEOUS.iter().chain(extra).copied()
}

/// `template` with `X` replaced by `value`, built by construction.
fn instance(ctx: &Ctx<'_>, template: &str, value: Expr) -> Result<Expr, Error> {
    let value = format!("({})", ctx.to_text(value, code_form())?);
    parse(ctx, &template.replace('X', &value))
}

fn code_form() -> ToTextOptions {
    ToTextOptions {
        form: Some(ToTextForm::Code),
        ..Default::default()
    }
}

/// `e` at `value = point`: a value, or `None` where it is undefined.
fn at(ctx: &Ctx<'_>, e: Expr, value: Expr, point: Expr) -> Option<Expr> {
    match ctx.substitute_exact(e, &[(value, point)], SubstituteExactOptions::default()) {
        Ok(e) => Some(ctx.force(e).unwrap()),
        Err(Error {
            kind: ErrorKind::Undefined { .. },
            ..
        }) => None,
        Err(error) => panic!("substituting failed: {error:?}"),
    }
}

/// Asserts that `result` is `input` as built, or agrees with it at every
/// infinite point.
fn assert_no_wrong_value(
    ctx: &Ctx<'_>,
    extended: &Extended,
    value: Expr,
    operation: &str,
    input: Expr,
    result: Expr,
) {
    if result == input {
        return;
    }
    for point in extended.points {
        let point = parse(ctx, point).unwrap();
        let expected = at(ctx, input, value, point);
        let found = at(ctx, result, value, point);
        assert_eq!(
            found.map(|e| line(ctx, e)),
            expected.map(|e| line(ctx, e)),
            "{operation}({}) gave {} at {} = {}",
            line(ctx, input),
            line(ctx, result),
            line(ctx, value),
            line(ctx, point),
        );
    }
}

/// An operation's result, forced (a refusal may come when it is forced).
fn forced(ctx: &Ctx<'_>, result: Result<Expr, Error>) -> Result<Expr, Error> {
    result.and_then(|e| ctx.force(e))
}

fn is_refusal<T>(result: &Result<T, Error>) -> bool {
    matches!(
        result,
        Err(Error {
            kind: ErrorKind::NotPolynomial,
            ..
        })
    )
}

/// The algebra operations: `expand` and `simplify` never refuse; the
/// others may.
fn check_algebra(extended: &Extended) {
    with_ctx(|ctx| {
        let value = (extended.declare)(ctx)?;
        for template in templates(extended) {
            let input = instance(ctx, template, value)?;
            let expanded = forced(ctx, ctx.expand(input, ExpandOptions::default()))?;
            assert_no_wrong_value(ctx, extended, value, "expand", input, expanded);
            let simplified = forced(ctx, ctx.simplify(input, SimplifyOptions::default()))?;
            assert_no_wrong_value(ctx, extended, value, "simplify", input, simplified);
            for (name, result) in [
                ("cancel", ctx.cancel(input, CancelOptions::default())),
                ("factor", ctx.factor(input, FactorOptions::default())),
                ("together", ctx.together(input, TogetherOptions::default())),
            ] {
                let result = forced(ctx, result);
                if is_refusal(&result) {
                    continue;
                }
                let result = result?;
                assert_no_wrong_value(ctx, extended, value, name, input, result);
            }
        }
        Ok(())
    });
}

/// Solving never claims a complete answer it did not check at infinity.
fn check_solve(extended: &Extended) {
    with_ctx(|ctx| {
        let value = (extended.declare)(ctx)?;
        let NodeView::Symbol(_) = ctx.view(value)? else {
            return Ok(());
        };
        let equations: &[&str] = if extended.dimensioned {
            &["2*X - X - X = 0*X"]
        } else {
            &["X + 1 = X", "X**2 = X**2 + X", "X/X = 1"]
        };
        for equation in equations {
            let (left, right) = equation.split_once(" = ").unwrap();
            let left = instance(ctx, left, value)?;
            let right = instance(ctx, right, value)?;
            let equation = ctx.equal_to(left, right, EqualToOptions::default())?;
            let solution = ctx.force(ctx.solve(equation, &[value], SolveOptions::default())?)?;
            assert!(
                !ctx.is_complete(solution, IsCompleteOptions::default())?,
                "solve({}) gave the complete answer {}",
                line(ctx, equation),
                line(ctx, solution),
            );
        }
        Ok(())
    });
}

/// `determinant` is left as built or agrees with the expanded formula at
/// infinity; `inverse` refuses or is undefined at infinity.
fn check_matrices(extended: &Extended) {
    with_ctx(|ctx| {
        let value = (extended.declare)(ctx)?;
        let one = ctx.integer(Integer::from_i64(1))?;
        // Each matrix, with its determinant's formula as built.
        let mut cases = vec![(vec![vec![value, value], vec![value, value]], "X*X - X*X")];
        if !extended.dimensioned {
            cases.push((vec![vec![value, one], vec![value, one]], "X*1 - 1*X"));
        }
        for (rows, formula) in cases {
            let formula = instance(ctx, formula, value)?;
            let matrix = ctx.matrix(&rows, MatrixOptions::default())?;
            let determinant = forced(ctx, ctx.determinant(matrix, DeterminantOptions::default()));
            if !is_refusal(&determinant) {
                let determinant = determinant?;
                assert_no_wrong_value(ctx, extended, value, "determinant", formula, determinant);
            }
        }
        let single = ctx.matrix(&[vec![value]], MatrixOptions::default())?;
        match forced(ctx, ctx.inverse(single, InverseOptions::default())) {
            Err(Error {
                kind: ErrorKind::NotPolynomial,
                ..
            }) => {}
            Err(error) => panic!("inverse raised {error:?}"),
            Ok(inverse) => {
                for point in extended.points {
                    let point = parse(ctx, point)?;
                    assert!(
                        at(ctx, inverse, value, point).is_none(),
                        "inverse([[{}]]) gave {}",
                        line(ctx, value),
                        line(ctx, inverse),
                    );
                }
            }
        }
        Ok(())
    });
}

macro_rules! extended_domain_tests {
    ($($module:ident: $extended:expr;)*) => {$(
        mod $module {
            #[test]
            fn algebra_gives_no_wrong_value() {
                super::check_algebra(&$extended);
            }

            #[test]
            fn solving_gives_no_wrong_value() {
                super::check_solve(&$extended);
            }

            #[test]
            fn matrices_give_no_wrong_value() {
                super::check_matrices(&$extended);
            }
        }
    )*};
}

extended_domain_tests! {
    extended_reals: super::EXTENDED_REAL;
    extended_complexes: super::EXTENDED_COMPLEX;
    interval_closed_at_infinity: super::CLOSED_AT_INFINITY;
    extended_codomain: super::EXTENDED_CODOMAIN;
    extended_quantity: super::EXTENDED_QUANTITY;
}

/// The reported cases, each as it was wrong before.
mod regressions {
    use super::*;

    fn declared(body: impl FnOnce(&Ctx<'_>) -> Result<(), Error>) {
        with_ctx(|ctx| {
            in_set(ctx, "x", "ExtendedReals")?;
            in_set(ctx, "z", "ExtendedComplexes")?;
            in_set(ctx, "f", "Functions(ExtendedReals, 1)")?;
            in_set(ctx, "r", "Reals")?;
            body(ctx)
        });
    }

    fn expanded(ctx: &Ctx<'_>, text: &str) -> Result<String, Error> {
        let e = parse(ctx, text)?;
        Ok(line(
            ctx,
            ctx.force(ctx.expand(e, ExpandOptions::default())?)?,
        ))
    }

    #[test]
    fn expand_leaves_extended_differences_as_built() {
        declared(|ctx| {
            // Before: 0, 2·x + 1, and 0.
            for text in ["x - x", "(x + 1)**2 - x**2", "f(r) - f(r)"] {
                assert_eq!(expanded(ctx, text)?, line(ctx, parse(ctx, text)?));
            }
            Ok(())
        });
    }

    #[test]
    fn cancel_refuses_values_that_may_be_infinite() {
        declared(|ctx| {
            for text in ["x/x", "(x**2 - 1)/(x - 1)"] {
                // Before: 1 (x ≠ 0) and x + 1.
                let e = parse(ctx, text)?;
                assert!(is_refusal(&forced(
                    ctx,
                    ctx.cancel(e, CancelOptions::default())
                )));
            }
            Ok(())
        });
    }

    #[test]
    fn simplify_leaves_extended_values_as_built() {
        declared(|ctx| {
            for text in ["x - x", "x/x", "(x + 1)**2 - x**2"] {
                let e = parse(ctx, text)?;
                assert_eq!(ctx.simplify(e, SimplifyOptions::default())?, e);
            }
            Ok(())
        });
    }

    #[test]
    fn solving_an_extended_unknown_stays_unsolved() {
        declared(|ctx| {
            for (equation, unknown) in [("x + 1 = x", "x"), ("z + 1 = z", "z")] {
                let (left, right) = equation.split_once(" = ").unwrap();
                let equation = ctx.equal_to(
                    parse(ctx, left)?,
                    parse(ctx, right)?,
                    EqualToOptions::default(),
                )?;
                let unknown = parse(ctx, unknown)?;
                let solution =
                    ctx.force(ctx.solve(equation, &[unknown], SolveOptions::default())?)?;
                assert!(!ctx.is_complete(solution, IsCompleteOptions::default())?);
            }
            Ok(())
        });
    }

    #[test]
    fn determinant_and_inverse_do_not_use_field_laws_at_infinity() {
        declared(|ctx| {
            let x = parse(ctx, "x")?;
            let one = ctx.integer(Integer::from_i64(1))?;
            let matrix = ctx.matrix(&[vec![x, one], vec![x, one]], MatrixOptions::default())?;
            // Before: 0. As built, it is undefined at x = ±∞.
            let determinant = ctx.force(ctx.determinant(matrix, DeterminantOptions::default())?)?;
            for point in ["infinity", "-infinity"] {
                assert_eq!(at(ctx, determinant, x, parse(ctx, point)?), None);
            }
            let single = ctx.matrix(&[vec![x]], MatrixOptions::default())?;
            // Before: 1/x, which is 0 at x = ∞.
            let inverse = forced(ctx, ctx.inverse(single, InverseOptions::default()));
            assert!(is_refusal(&inverse));
            Ok(())
        });
    }
}
