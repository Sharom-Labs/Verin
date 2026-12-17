use super::*;
use cedar_api::AlgebraicNumbersOperations;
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
                1 => "Cedar.Replay.rectangle",
                2 => "Cedar.Replay.tie",
                3 | 9 => "minimalPolynomialCertificate",
                4 | 8 => "toRootCertificate",
                5 => "[1]?",
                6 => "filter",
                7 => "^2",
                _ => "Cedar.Replay.complete",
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
        // Bypass the Cedar checker as well: the Lean kernel must reject a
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
        let verdicts = cedar_lean::check(&lean_project(), &false_claims, None)
            .unwrap()
            .verdicts;
        assert!(verdicts.iter().all(|v| matches!(v, Verdict::Rejected(_))));
        Ok(())
    });
}
