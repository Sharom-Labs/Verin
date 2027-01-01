use super::*;
use verin_api::AlgebraicNumbersOperations;
fn cases(ctx: &Ctx<'_>) -> Result<Vec<Certificate>, Error> {
    let x = symbol(ctx, "x");
    let x2 = ctx.power(x, int(ctx, 2))?;
    let real = ctx.add(x2, int(ctx, -2))?;
    let circle = ctx.add(x2, int(ctx, 1))?;
    let ties = ctx.multiply(circle, ctx.add(x2, int(ctx, 4))?)?;
    let a = ctx.power(int(ctx, 2), fraction(ctx, 1, 2))?;
    let mut out = vec![];
    for p in [real, circle, ties] {
        out.push(operation(ctx, "root_isolation", |ctx| {
            ctx.all_roots(p, x, Default::default())
        })?);
    }
    out.push(operation(ctx, "algebraic_value", |ctx| {
        ctx.minimal_polynomial(a, x, Default::default())
    })?);
    out.push(operation(ctx, "algebraic_value", |ctx| {
        ctx.to_root(a, Default::default())
    })?);
    out.push(operation(ctx, "root_isolation", |ctx| {
        ctx.root_of(real, x, &Integer::ONE, Default::default())
    })?);
    out.push(operation(ctx, "root_isolation", |ctx| {
        ctx.real_roots(ctx.multiply(circle, real)?, x, Default::default())
    })?);
    out.push(operation(ctx, "root_isolation", |ctx| {
        ctx.all_roots(
            ctx.power(ctx.add(x, int(ctx, -1))?, int(ctx, 2))?,
            x,
            Default::default(),
        )
    })?);
    let shift = ctx.add(a, int(ctx, 1))?;
    out.push(operation(ctx, "algebraic_value", |ctx| {
        ctx.to_root(shift, Default::default())
    })?);
    out.push(operation(ctx, "algebraic_value", |ctx| {
        ctx.minimal_polynomial(fraction(ctx, 2, 3), x, Default::default())
    })?);
    let cubic = ctx.add(
        ctx.add(ctx.power(x, int(ctx, 3))?, ctx.multiply(int(ctx, -3), x)?)?,
        int(ctx, 1),
    )?;
    out.push(operation(ctx, "root_isolation", |ctx| {
        ctx.root_of(cubic, x, &Integer::ONE, Default::default())
    })?);
    let phi = ctx.add(ctx.add(x2, ctx.multiply(int(ctx, -1), x)?)?, int(ctx, -1))?;
    out.push(operation(ctx, "root_isolation", |ctx| {
        ctx.all_roots(phi, x, Default::default())
    })?);
    Ok(out)
}
#[test]
fn real_box_statement() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let c = operation(ctx, "root_isolation", |ctx| {
            ctx.all_roots(ctx.add(x, int(ctx, -1))?, x, Default::default())
        })?;
        deterministic(ctx, &c, "∃! y, y ∈ Set.Icc")
    });
}
#[test]
fn minimal_statement() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let c = operation(ctx, "algebraic_value", |ctx| {
            ctx.minimal_polynomial(int(ctx, 2), x, Default::default())
        })?;
        deterministic(ctx, &c, "minpoly ℚ")
    });
}
#[test]
fn to_root_statement() {
    with_ctx(|ctx| {
        let c = operation(ctx, "algebraic_value", |ctx| {
            ctx.to_root(int(ctx, 2), Default::default())
        })?;
        deterministic(ctx, &c, "Polynomial.aeval")
    });
}
fn two_thirds(ctx: &Ctx<'_>) -> Result<Certificate, Error> {
    let x = symbol(ctx, "x");
    operation(ctx, "algebraic_value", |ctx| {
        ctx.minimal_polynomial(fraction(ctx, 2, 3), x, Default::default())
    })
}
/// `minpoly` fixes a polynomial only up to a nonzero rational multiple:
/// the statement must be of the result, in the promised normal form.
#[test]
fn a_minimal_polynomial_is_stated_of_the_result_in_normal_form() {
    with_ctx(|ctx| {
        let l = lean_claim(ctx, &two_thirds(ctx)?)?;
        let g = "(Polynomial.C ((3) : ℤ) * Polynomial.X + Polynomial.C ((-2) : ℤ))";
        for expected in [
            "∀ verin_unknown_0 : ℂ, ((-2 : ℂ) + ((3 : ℂ) * verin_unknown_0)) = Polynomial.aeval verin_unknown_0 ".to_string(),
            format!("Polynomial.map (Int.castRingHom ℚ) {g} = "),
            format!("0 < Polynomial.leadingCoeff {g}"),
            format!("Polynomial.IsPrimitive {g}"),
        ] {
            assert!(l.statement.contains(&expected), "{expected}\n{}", l.statement);
        }
        Ok(())
    });
}
#[test]
fn a_failed_certificate_is_never_raised() {
    with_ctx(|ctx| {
        let mut c = two_thirds(ctx)?;
        let x = symbol(ctx, "x");
        // 6x - 4 vanishes at 2/3 too, but is not primitive.
        c.payload[2] = ctx.add(int(ctx, -4), ctx.multiply(int(ctx, 6), x)?)?;
        c.claim = ctx.construct_builtin(BuiltinFunction::Tuple, &c.payload)?;
        let raised = super::super::raised_by_acceptance(ctx, &[c])?;
        assert_eq!(raised.levels, [EvidenceLevel::Failed]);
        Ok(())
    });
}
fn cubic(ctx: &Ctx<'_>) -> Result<Expr, Error> {
    let x = symbol(ctx, "x");
    ctx.add(
        ctx.add(ctx.power(x, int(ctx, 3))?, ctx.multiply(int(ctx, -3), x)?)?,
        int(ctx, 1),
    )
}
/// A formal root `root(p, j)` is `y{j}`: listing the roots in another
/// order would state a false theorem, not the same one.
#[test]
fn formal_roots_enter_the_statement_by_their_indices() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let p = cubic(ctx)?;
        let all = operation(ctx, "root_isolation", |ctx| {
            ctx.real_roots(p, x, Default::default())
        })?;
        let l = lean_claim(ctx, &all)?;
        assert!(
            l.statement.contains("∧ [y0, y1, y2] = [y0, y1, y2] ∧"),
            "{}",
            l.statement
        );
        Ok(())
    });
}

#[test]
fn a_formal_root_enters_the_statement_by_its_index() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let p = cubic(ctx)?;
        let one = operation(ctx, "root_isolation", |ctx| {
            ctx.root_of(p, x, &Integer::ONE, Default::default())
        })?;
        assert!(lean_claim(ctx, &one)?.statement.contains("[1]? = some y1"));
        Ok(())
    });
}
#[test]
#[ignore = "slow: isolate all real, complex and tied examples twice"]
fn ordered_boxes_and_minimal_polynomials() {
    with_ctx(|ctx| {
        for (i, c) in cases(ctx)?.iter().enumerate() {
            let l = lean_claim(ctx, c)?;
            assert_eq!(l, lean_claim(ctx, c)?);
            assert_eq!(l.refusal(), None);
            let expected = match i {
                0 | 11 => "realRootIsolationCertificate",
                1 => "Verin.Replay.rectangle",
                2 => "Verin.Replay.tie",
                3 | 9 => "minimalPolynomialCertificate",
                4 | 8 => "toRootCertificate",
                5 => "[1]?",
                6 => "filter",
                7 => "^2",
                _ => "Verin.Replay.complete",
            };
            assert!(l.proof.contains(expected), "{expected}");
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: tamper with complete root isolation payloads"]
fn changed_roots_and_factors_fail_even_if_the_claim_is_rebuilt() {
    with_ctx(|ctx| {
        let inputs = cases(ctx)?;
        for mut c in inputs[..5].iter().cloned() {
            if ctx.registry().certificate_kind("root_isolation") == Some(c.kind) {
                let NodeView::Call { arguments, .. } = ctx.view(c.payload[2])? else {
                    unreachable!()
                };
                let mut values = arguments.to_vec();
                values.swap(0, 1);
                c.payload[2] = ctx.construct_builtin(BuiltinFunction::Tuple, &values)?;
            } else {
                c.payload[2] = int(ctx, 0);
            }
            c.claim = ctx.construct_builtin(BuiltinFunction::Tuple, &c.payload)?;
            assert!(lean_claim(ctx, &c).is_err());
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: runs Lean"]
fn roots_replay() {
    with_ctx(|ctx| {
        let inputs = cases(ctx)?;
        for c in &inputs[..5] {
            accepts(ctx, c)?;
        }
        let result = lean_certify(ctx, &inputs[5..], &lean_project(), None)?;
        assert!(
            result
                .levels
                .iter()
                .all(|l| *l == EvidenceLevel::LeanCertified),
            "{:?}",
            result.reasons
        );
        // Bypass the Verin checker as well: the Lean kernel must reject a
        // false splitting, minimal-polynomial assertion or root identification.
        let mut false_claims = vec![];
        for c in &inputs[..5] {
            let mut l = lean_claim(ctx, c)?;
            let wrong = if l.statement.contains("∀ z : ℂ") {
                l.statement.replace(".eval z = (1) *", ".eval z = (2) *")
            } else {
                l.statement.replacen("Real.sqrt (2)", "Real.sqrt (3)", 1)
            };
            assert_ne!(wrong, l.statement);
            l.statement = wrong;
            false_claims.push(l);
        }
        // Normal form and order: a non-primitive result, permuted roots.
        let mut l = lean_claim(ctx, &inputs[9])?;
        let g = "(Polynomial.C ((3) : ℤ) * Polynomial.X + Polynomial.C ((-2) : ℤ))";
        let doubled = "(Polynomial.C ((6) : ℤ) * Polynomial.X + Polynomial.C ((-4) : ℤ))";
        l.statement = l.statement.replace(
            &format!("Polynomial.IsPrimitive {g}"),
            &format!("Polynomial.IsPrimitive {doubled}"),
        );
        false_claims.push(l);
        let x = symbol(ctx, "x");
        let all = operation(ctx, "root_isolation", |ctx| {
            ctx.real_roots(cubic(ctx)?, x, Default::default())
        })?;
        let mut l = lean_claim(ctx, &all)?;
        l.statement = l
            .statement
            .replace("[y0, y1, y2] = [y0, y1, y2]", "[y1, y0, y2] = [y0, y1, y2]");
        false_claims.push(l);
        let verdicts = verin_lean::check(&lean_project(), &false_claims, None)
            .unwrap()
            .verdicts;
        assert!(verdicts.iter().all(|v| matches!(v, Verdict::Rejected(_))));
        Ok(())
    });
}

fn binds_the_polynomial(chosen: std::ops::Range<usize>) {
    use verin_format::{read_certificate, write_certificate};
    with_ctx(|ctx| {
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        let one = int(ctx, 1);
        let polynomial = ctx.power(ctx.add(x, int(ctx, -1))?, int(ctx, 2))?;
        let (result, recording) =
            record(ctx, |ctx| ctx.all_roots(polynomial, x, Default::default()));
        result?;
        let honest_step = recording
            .steps()
            .into_iter()
            .find_map(|recorded| match recorded {
                verin_checking::RecordedStep::Operation(step)
                    if step.certificate.as_ref().is_some_and(|c| {
                        Some(c.kind) == ctx.registry().certificate_kind("root_isolation")
                    }) =>
                {
                    Some(step)
                }
                _ => None,
            })
            .expect("the returned roots have an isolation certificate");
        assert_eq!(
            verin_checking::check_operation_step(ctx, &honest_step)?,
            EvidenceLevel::VerinProved
        );
        let roundtrip = |c: &Certificate| read_certificate(ctx, &write_certificate(ctx, c)?);
        let c = roundtrip(honest_step.certificate.as_ref().unwrap())?;
        assert_eq!(lean_claim(ctx, &c)?.refusal(), None);
        let inv = ctx.power(y, int(ctx, -1))?;
        let xyinv = ctx.multiply(x, inv)?;
        let erased_pole = ctx.add(
            ctx.multiply(ctx.add(x, one)?, inv)?,
            ctx.multiply(int(ctx, -1), ctx.add(xyinv, inv)?)?,
        )?;
        for (bad_input, bad_variable) in [
            (x, x),
            (polynomial, y),
            (ctx.add(polynomial, erased_pole)?, x),
        ][chosen]
            .iter()
            .copied()
        {
            let mut resumed = honest_step.clone();
            resumed.certificate = Some(c.clone());
            resumed.inputs[0] = Value::Expr(bad_input);
            resumed.inputs[1] = Value::Expr(bad_variable);
            assert_eq!(
                verin_checking::check_operation_step(ctx, &resumed)?,
                EvidenceLevel::Unsupported
            );
            let mut bad = c.clone();
            let n = bad.payload.len();
            bad.payload[n - 2..].copy_from_slice(&[bad_input, bad_variable]);
            bad.claim = ctx.claim_call(BuiltinFunction::Tuple, &bad.payload)?;
            let bad = roundtrip(&bad)?;
            assert_eq!(
                verin_checking::check_certificate(ctx, &bad)?,
                EvidenceLevel::Failed
            );
            assert!(lean_claim(ctx, &bad).is_err());
        }
        Ok(())
    });
}

#[test]
fn serialized_root_claims_bind_the_expression_and_variable_to_the_polynomial() {
    binds_the_polynomial(0..2);
}

#[test]
fn serialized_root_claims_bind_the_domain_of_the_expression() {
    binds_the_polynomial(2..3);
}
