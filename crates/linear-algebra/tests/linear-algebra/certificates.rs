//! The `matrix_at_points` checkers and the linear-algebra certificate kinds.

use crate::engine::*;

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
            (
                "row_reduce",
                vec![expr(a)],
                expr(ctx.row_reduce(a, Default::default())?),
            ),
        ];
        for (operation, inputs, output) in cases {
            assert_eq!(
                check(ctx, operation, &inputs, &output)?,
                EvidenceLevel::VerinProved,
                "{operation}"
            );
        }
        let rank = ctx.rank(a, RankOptions::default())?;
        assert_eq!(
            check(ctx, "rank", &[expr(a)], &expr(rank))?,
            EvidenceLevel::VerinProved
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
        let space = ctx.null_space(a, Default::default())?;
        assert_eq!(
            check(ctx, "null_space", &[expr(a)], &expr(space))?,
            EvidenceLevel::VerinProved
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
fn exact_formal_characteristic_polynomial_certificates_replay() {
    with_ctx(|ctx| {
        let x = parse(ctx, "x");
        let kind = ctx
            .registry()
            .certificate_kind("characteristic_polynomial")
            .unwrap();
        for (domain, diagonal, wrong) in [
            ("Integers", ["1", "6"], ["2", "3"]),
            ("Rationals", ["1/2", "6"], ["2", "3/2"]),
        ] {
            let options = MatrixOptions {
                entry_domain: Some(parse(ctx, domain)),
                ..Default::default()
            };
            let build = |[a, b]: [&str; 2]| {
                let z = parse(ctx, "0");
                ctx.matrix(
                    &[vec![parse(ctx, a), z], vec![z, parse(ctx, b)]],
                    options.clone(),
                )
            };
            let matrix = build(diagonal)?;
            let characteristic =
                |a, variable| ctx.characteristic_polynomial(a, variable, Default::default());
            let result = characteristic(matrix, x)?;
            let certificate = |p| -> Result<Certificate, Error> {
                Ok(Certificate {
                    kind,
                    claim: ctx.construct_builtin(BuiltinFunction::Tuple, &[matrix, x, p])?,
                    payload: vec![matrix, x, p],
                    cites: Vec::new(),
                })
            };
            assert_eq!(
                verin_checking::check_certificate(ctx, &certificate(result)?)?,
                EvidenceLevel::VerinProved
            );
            // Evaluation only at zero would miss the wrong trace.
            let wrong_trace = characteristic(build(wrong)?, x)?;
            let error =
                verin_checking::check_certificate(ctx, &certificate(wrong_trace)?).unwrap_err();
            assert!(matches!(error.kind, ErrorKind::ClaimRefuted { .. }));
            let wrong_variable = characteristic(matrix, parse(ctx, "y"))?;
            assert_eq!(
                verin_checking::check_certificate(ctx, &certificate(wrong_variable)?)?,
                EvidenceLevel::Unsupported
            );
        }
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
            verin_checking::check_certificate(ctx, &certificate)?,
            EvidenceLevel::VerinProved
        );
        let singular = integers(ctx, &[&[1, 0], &[0, 0]]);
        let bad = Certificate {
            payload: vec![a, reduced, singular],
            ..certificate
        };
        assert!(verin_checking::check_certificate(ctx, &bad).is_err());
        Ok(())
    });
}

#[test]
fn powers_echelon_forms_and_cofactors_are_proved_exactly() {
    with_ctx(|ctx| {
        let a = integers(ctx, &[&[1, 2, 3], &[2, 4, 6], &[1, 0, 1]]);
        let two = Value::Integer(Integer::from_i64(2));
        let cases = [
            (
                "matrix_power",
                vec![expr(a), two.clone()],
                expr(power(ctx, a, 2)?),
            ),
            ("echelon_form", vec![expr(a)], expr(echelon_form(ctx, a)?)),
            (
                "row_space",
                vec![expr(a)],
                expr(ctx.row_space(a, RowSpaceOptions::default())?),
            ),
            (
                "column_space",
                vec![expr(a)],
                expr(ctx.column_space(a, ColumnSpaceOptions::default())?),
            ),
            (
                "cofactor",
                vec![expr(a), Value::Integer(Integer::ZERO), two],
                expr(cofactor(ctx, a, 0, 2)?),
            ),
            ("adjugate", vec![expr(a)], expr(adjugate(ctx, a)?)),
            (
                "cofactor_matrix",
                vec![expr(a)],
                expr(cofactor_matrix(ctx, a)?),
            ),
        ];
        for (operation, inputs, output) in cases {
            assert_eq!(
                check(ctx, operation, &inputs, &output)?,
                EvidenceLevel::VerinProved,
                "{operation}"
            );
        }
        let invertible = integers(ctx, &[&[1, 2], &[3, 4]]);
        let inverse_square = power(ctx, invertible, -2)?;
        let minus_two = Value::Integer(Integer::from_i64(-2));
        assert_eq!(
            check(
                ctx,
                "matrix_power",
                &[expr(invertible), minus_two],
                &expr(inverse_square)
            )?,
            EvidenceLevel::VerinProved
        );
        Ok(())
    });
}

#[test]
fn wrong_powers_echelon_forms_and_adjugates_are_refuted() {
    with_ctx(|ctx| {
        let a = integers(ctx, &[&[1, 2], &[3, 4]]);
        let refuted = |operation: &str, inputs: &[Value], output: Expr| {
            let error = check(ctx, operation, inputs, &expr(output)).unwrap_err();
            assert!(
                matches!(error.kind, ErrorKind::ClaimRefuted { .. }),
                "{operation}"
            );
        };
        let three = Value::Integer(Integer::from_i64(3));
        refuted("matrix_power", &[expr(a), three], power(ctx, a, 2)?);
        // Echelon, but not row-equivalent; row-equivalent, but not echelon.
        let singular = integers(ctx, &[&[1, 2], &[2, 4]]);
        refuted(
            "echelon_form",
            &[expr(singular)],
            integers(ctx, &[&[1, 2], &[0, 1]]),
        );
        refuted(
            "echelon_form",
            &[expr(a)],
            integers(ctx, &[&[3, 4], &[1, 2]]),
        );
        refuted("adjugate", &[expr(a)], cofactor_matrix(ctx, a)?);
        Ok(())
    });
}

#[test]
#[ignore = "slow: about 1 ms in debug builds (budget is 1 ms)"]
fn symbolic_echelon_forms_and_adjugates_are_checked_at_points() {
    with_ctx(|ctx| {
        let s = matrix(ctx, &[&["a", "b"], &["c", "d"]]);
        for (operation, output) in [
            ("echelon_form", echelon_form(ctx, s)?),
            ("adjugate", adjugate(ctx, s)?),
            ("matrix_power", power(ctx, s, 2)?),
        ] {
            let mut inputs = vec![expr(s)];
            if operation == "matrix_power" {
                inputs.push(Value::Integer(Integer::from_i64(2)));
            }
            assert_eq!(
                check(ctx, operation, &inputs, &expr(output))?,
                EvidenceLevel::NumericallyChecked,
                "{operation}"
            );
        }
        Ok(())
    });
}

#[test]
fn nilpotency_conditions_are_checked_and_wrong_ones_refuted() {
    with_ctx(|ctx| {
        let hidden = integers(ctx, &[&[2, 4], &[-1, -2]]);
        let claimed = is_nilpotent(ctx, hidden)?;
        assert_eq!(
            check(ctx, "is_nilpotent", &[expr(hidden)], &expr(claimed))?,
            EvidenceLevel::VerinProved
        );
        let s = matrix(ctx, &[&["a", "1"], &["0", "a"]]);
        let condition = is_nilpotent(ctx, s)?;
        assert_eq!(
            check(ctx, "is_nilpotent", &[expr(s)], &expr(condition))?,
            EvidenceLevel::NumericallyChecked
        );
        let always = ctx.construct_builtin(BuiltinFunction::True, &[])?;
        let error = check(ctx, "is_nilpotent", &[expr(s)], &expr(always)).unwrap_err();
        assert!(matches!(error.kind, ErrorKind::ClaimRefuted { .. }));
        Ok(())
    });
}

#[test]
fn a_wide_matrix_cannot_have_a_square_inverse_certificate() {
    with_ctx(|ctx| {
        let wide = integers(ctx, &[&[1, 0, 0], &[0, 1, 0]]);
        let error = check(ctx, "inverse", &[expr(wide)], &expr(wide)).unwrap_err();
        assert!(matches!(error.kind, ErrorKind::ClaimRefuted { .. }));
        Ok(())
    });
}

#[test]
fn singleton_cofactor_uses_the_empty_determinant() {
    with_ctx(|ctx| {
        let a = integers(ctx, &[&[0]]);
        let one = integers(ctx, &[&[1]]);
        assert_eq!(
            check(ctx, "adjugate", &[expr(a)], &expr(one))?,
            EvidenceLevel::VerinProved
        );
        Ok(())
    });
}

#[test]
fn matrix_checkers_reject_incorrect_metadata_even_when_the_entries_are_right() {
    let is_refuted = |result| {
        matches!(
            result,
            Err(Error {
                kind: ErrorKind::ClaimRefuted { .. },
                ..
            })
        )
    };
    with_ctx(|ctx| {
        let input = integers(ctx, &[&[0, 1]]);
        let numeric = |n| ctx.integer(Integer::from_i64(n));
        let tuple = |entries: &[Expr]| ctx.construct_builtin(BuiltinFunction::Tuple, entries);
        let reduction = ctx.registry().function("row_reduction").unwrap();
        let answer = |pivot| ctx.construct(reduction, &[input, tuple(&[numeric(pivot)?])?]);
        assert_eq!(
            check(ctx, "row_reduce", &[expr(input)], &expr(answer(1)?))?,
            EvidenceLevel::VerinProved
        );
        assert!(is_refuted(check(
            ctx,
            "row_reduce",
            &[expr(input)],
            &expr(answer(0)?)
        )));

        let zero = integers(ctx, &[&[1]]);
        let vector = ctx.vector(&[numeric(1)?, numeric(0)?], Default::default())?;
        let basis = tuple(&[vector])?;
        let subspace = ctx.registry().function("subspace").unwrap();
        let candidate = |matrix| ctx.construct(subspace, &[basis, matrix]);
        assert_eq!(
            check(ctx, "null_space", &[expr(input)], &expr(candidate(input)?))?,
            EvidenceLevel::VerinProved
        );
        assert!(is_refuted(check(
            ctx,
            "null_space",
            &[expr(input)],
            &expr(candidate(zero)?)
        )));
        Ok(())
    });
}

/// The value checks skip points where the input is undefined, so only the
/// domain check can find these.
#[test]
fn a_result_defined_where_the_input_is_not_is_refuted() {
    with_ctx(|ctx| {
        let pole = matrix(ctx, &[&["1/x"]]);
        let nilpotent = matrix(ctx, &[&["0", "1/(x - 2)"], &["0", "0"]]);
        let cases = [
            ("echelon_form", vec![expr(pole)], matrix(ctx, &[&["1"]])),
            (
                "matrix_power",
                vec![expr(nilpotent), Value::Integer(Integer::from_i64(2))],
                integers(ctx, &[&[0, 0], &[0, 0]]),
            ),
            ("determinant", vec![expr(nilpotent)], parse(ctx, "0")),
        ];
        for (operation, inputs, lost) in cases {
            let error = check(ctx, operation, &inputs, &expr(lost)).unwrap_err();
            assert!(
                matches!(error.kind, ErrorKind::ClaimRefuted { .. }),
                "{operation}: {error:?}"
            );
        }
        // What the operations return passes.
        let level = check(
            ctx,
            "echelon_form",
            &[expr(pole)],
            &expr(echelon_form(ctx, pole)?),
        )?;
        assert_ne!(level, EvidenceLevel::Failed);
        let zero = expr(determinant(ctx, nilpotent)?);
        assert_ne!(
            check(ctx, "determinant", &[expr(nilpotent)], &zero)?,
            EvidenceLevel::Failed
        );
        Ok(())
    });
}
