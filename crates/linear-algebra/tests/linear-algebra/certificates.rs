//! The `matrix_at_points` checkers and the linear-algebra certificate kinds.

use cedar::*;

use crate::support::*;

fn check(
    ctx: &Ctx<'_>,
    operation: &str,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    let checkers = ctx.registry().checkers(ctx.operation(operation).unwrap());
    assert_eq!(checkers.len(), 1, "{operation} has one checker");
    checkers[0](ctx, inputs, output)
}

fn expr(e: Expr) -> Value {
    Value::Expr(e)
}

#[test]
fn numeric_results_are_proved_exactly() {
    with_ctx(|ctx| {
        let a = integers(ctx, &[&[1, 2], &[3, 4]]);
        let b = integers(ctx, &[&[5], &[6]]);
        let cases = [
            ("determinant", vec![expr(a)], expr(determinant(ctx, a)?)),
            ("inverse", vec![expr(a)], expr(inverse(ctx, a)?)),
            (
                "linear_solve",
                vec![expr(a), expr(b)],
                expr(solve(ctx, a, b)?),
            ),
            ("row_reduce", vec![expr(a)], expr(row_reduce(ctx, a)?)),
        ];
        for (operation, inputs, output) in cases {
            assert_eq!(
                check(ctx, operation, &inputs, &output)?,
                EvidenceLevel::CedarProved,
                "{operation}"
            );
        }
        let rank = ctx.rank(a, RankOptions::default())?;
        assert_eq!(
            check(ctx, "rank", &[expr(a)], &Value::Integer(rank))?,
            EvidenceLevel::CedarProved
        );
        Ok(())
    });
}

#[test]
fn wrong_results_are_refuted() {
    with_ctx(|ctx| {
        let a = integers(ctx, &[&[1, 2], &[3, 4]]);
        let wrong = parse(ctx, "2");
        let error = check(ctx, "determinant", &[expr(a)], &expr(wrong)).unwrap_err();
        assert!(
            matches!(error.kind, ErrorKind::ClaimRefuted { .. }),
            "{error:?}"
        );
        let not_inverse = integers(ctx, &[&[1, 0], &[0, 1]]);
        let error = check(ctx, "inverse", &[expr(a)], &expr(not_inverse)).unwrap_err();
        assert!(matches!(error.kind, ErrorKind::ClaimRefuted { .. }));
        Ok(())
    });
}

#[test]
fn null_spaces_and_families_check_with_their_parameters() {
    with_ctx(|ctx| {
        let a = integers(ctx, &[&[1, 2, 3], &[2, 4, 6]]);
        let basis: Vec<Value> = null_space(ctx, a)?.into_iter().map(expr).collect();
        assert_eq!(
            check(ctx, "null_space", &[expr(a)], &Value::List(basis))?,
            EvidenceLevel::CedarProved
        );
        let b = integers(ctx, &[&[1], &[2]]);
        let family = solve(ctx, a, b)?;
        let level = check(ctx, "linear_solve", &[expr(a), expr(b)], &expr(family))?;
        assert_eq!(level, EvidenceLevel::NumericallyChecked);
        Ok(())
    });
}

#[test]
fn symbolic_results_are_checked_at_points() {
    with_ctx(|ctx| {
        let s = matrix(ctx, &[&["a", "b"], &["c", "d"]]);
        let x = parse(ctx, "x");
        let polynomial =
            ctx.characteristic_polynomial(s, x, CharacteristicPolynomialOptions::default())?;
        let level = check(
            ctx,
            "characteristic_polynomial",
            &[expr(s), expr(x)],
            &expr(polynomial),
        )?;
        assert_eq!(level, EvidenceLevel::NumericallyChecked);
        Ok(())
    });
}

#[test]
fn symbolic_determinants_are_checked_at_points() {
    with_ctx(|ctx| {
        let s = matrix(ctx, &[&["a", "b"], &["c", "d"]]);
        let level = check(ctx, "determinant", &[expr(s)], &expr(determinant(ctx, s)?))?;
        assert_eq!(level, EvidenceLevel::NumericallyChecked);
        Ok(())
    });
}

#[test]
fn row_reduction_certificates_carry_an_invertible_transform() {
    with_ctx(|ctx| {
        let a = integers(ctx, &[&[1, 2], &[2, 4]]);
        let reduced = row_reduce(ctx, a)?;
        // T · A = R with T = [[1, 0], [-2, 1]].
        let transform = integers(ctx, &[&[1, 0], &[-2, 1]]);
        let kind = ctx.registry().certificate_kind("row_reduction").unwrap();
        let claim = ctx.construct_builtin(BuiltinFunction::Tuple, &[a, reduced, transform])?;
        let certificate = Certificate {
            kind,
            claim,
            payload: vec![a, reduced, transform],
            cites: Vec::new(),
        };
        assert_eq!(
            cedar_checking::check_certificate(ctx, &certificate)?,
            EvidenceLevel::CedarProved
        );
        let singular = integers(ctx, &[&[1, 0], &[0, 0]]);
        let bad = Certificate {
            payload: vec![a, reduced, singular],
            ..certificate
        };
        assert!(cedar_checking::check_certificate(ctx, &bad).is_err());
        Ok(())
    });
}
