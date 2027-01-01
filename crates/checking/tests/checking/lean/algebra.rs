use super::*;
fn gcd(ctx: &Ctx<'_>) -> Result<Certificate, Error> {
    let x = symbol(ctx, "x");
    let a = ctx.add(ctx.power(x, int(ctx, 2))?, int(ctx, -1))?;
    let b = ctx.add(ctx.power(x, int(ctx, 2))?, ctx.multiply(int(ctx, -1), x)?)?;
    let (g, r) = record(ctx, |ctx| ctx.gcd(a, b, Default::default()));
    r.certificate(ctx, g?)
}
#[test]
fn gcd_is_polynomial_divisibility_and_bezout() {
    with_ctx(|ctx| {
        let mut c = gcd(ctx)?;
        let l = lean_claim(ctx, &c)?;
        assert!(
            l.statement.contains("MvPolynomial (Fin 1) ℚ")
                && l.statement.matches('∣').count() == 2
                && l.statement.contains(" = ")
        );
        c.payload[2] = int(ctx, 1);
        assert!(lean_claim(ctx, &c).is_err());
        Ok(())
    });
}
fn accepts(ctx: &Ctx<'_>, c: &Certificate) -> Result<(), Error> {
    let project = lean_project();
    let start = std::time::Instant::now();
    let result = lean_certify(ctx, std::slice::from_ref(c), &project, None)?;
    eprintln!(
        "uncached {:?}: {:?}",
        ctx.registry()
            .certificate_kind_descriptor(c.kind)
            .unwrap()
            .name,
        start.elapsed()
    );
    assert_eq!(
        result.levels,
        [EvidenceLevel::LeanCertified],
        "{:?}",
        result.reasons
    );
    Ok(())
}
#[test]
#[ignore = "slow: runs Lean"]
fn gcd_replay() {
    with_ctx(|ctx| {
        let mut c = gcd(ctx)?;
        accepts(ctx, &c)?;
        c.payload[3] = int(ctx, 0);
        let claim = lean_claim(ctx, &c)?;
        assert!(matches!(
            verin_lean::check(&lean_project(), &[claim], None)
                .unwrap()
                .verdicts[0],
            Verdict::Rejected(_)
        ));
        Ok(())
    });
}
fn operation<T>(
    ctx: &Ctx<'_>,
    kind: &str,
    call: impl FnOnce(&Ctx<'_>) -> Result<T, Error>,
) -> Result<Certificate, Error> {
    let (res, recording) = record(ctx, call);
    res?;
    Ok(recording
        .steps()
        .into_iter()
        .find_map(|s| match s {
            verin_checking::RecordedStep::Operation(s) => s
                .certificate
                .filter(|c| Some(c.kind) == ctx.registry().certificate_kind(kind)),
            _ => None,
        })
        .expect(kind))
}
fn basis_case(ctx: &Ctx<'_>, kind: &str) -> Result<Certificate, Error> {
    let x = symbol(ctx, "x");
    let y = symbol(ctx, "y");
    let vars = &[x, y];
    let f = ctx.add(ctx.power(x, int(ctx, 2))?, ctx.multiply(int(ctx, -1), x)?)?;
    let g = ctx.multiply(x, y)?;
    let fs = &[f, g];
    let p = ctx.add(g, y)?;
    match kind {
        "groebner_basis" => operation(ctx, kind, |ctx| {
            ctx.groebner_basis(fs, vars, Default::default())
        }),
        "polynomial_reduction" => {
            operation(ctx, kind, |ctx| ctx.reduce(p, fs, vars, Default::default()))
        }
        _ => operation(ctx, kind, |ctx| {
            ctx.is_in_ideal(p, fs, vars, Default::default())
        }),
    }
}
const KINDS: [&str; 3] = ["polynomial_reduction", "groebner_basis", "ideal_membership"];
fn deterministic(ctx: &Ctx<'_>, c: &Certificate, expected: &str) -> Result<(), Error> {
    let l = lean_claim(ctx, c)?;
    assert_eq!(l, lean_claim(ctx, c)?);
    assert_eq!(l.refusal(), None);
    assert!(l.statement.contains(expected), "{}", l.statement);
    Ok(())
}
#[test]
fn dimensionality_checker_does_not_refute_the_point_in_zero_variables() {
    with_ctx(|ctx| {
        let certificate = operation(ctx, "zero_dimensional", |ctx| {
            ctx.is_zero_dimensional(&[], &[], Default::default())
        })?;
        verin_checking::check_certificate(ctx, &certificate)?;
        let mut false_certificate = certificate;
        let false_value = ctx.claim_call(BuiltinFunction::False, &[])?;
        false_certificate.claim = ctx.claim_call(
            BuiltinFunction::Tuple,
            &[
                false_certificate.payload[0],
                false_certificate.payload[1],
                false_value,
            ],
        )?;
        let error = verin_checking::check_certificate(ctx, &false_certificate).unwrap_err();
        assert!(matches!(error.kind, ErrorKind::ClaimRefuted { .. }));
        Ok(())
    });
}
#[test]
fn basis_statement() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let c = operation(ctx, "groebner_basis", |ctx| {
            ctx.groebner_basis(&[x], &[x], Default::default())
        })?;
        deterministic(ctx, &c, "IsGroebnerBasis")
    });
}
#[test]
fn reduction_statement() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let c = operation(ctx, "polynomial_reduction", |ctx| {
            ctx.reduce(ctx.add(x, int(ctx, 2))?, &[x], &[x], Default::default())
        })?;
        deterministic(ctx, &c, "r.support")
    });
}
#[test]
fn serialized_reduction_replay_checks_the_order_of_divisors() {
    use verin_format::{read_certificate, write_certificate};
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let (zero, one) = (int(ctx, 0), int(ctx, 1));
        let divisors = [ctx.add(x, int(ctx, -1))?, x];
        let honest = operation(ctx, "polynomial_reduction", |ctx| {
            ctx.reduce(x, &divisors, &[x], Default::default())
        })?;
        let roundtrip = |c: &Certificate| read_certificate(ctx, &write_certificate(ctx, c)?);
        let valid = lean_claim(ctx, &roundtrip(&honest)?)?;
        assert_eq!(valid.refusal(), None);
        // Both decompositions multiply back and both remainders are normal,
        // but only the first uses the first applicable divisor.
        assert_eq!(honest.payload[5], one);
        let mut false_order = honest;
        false_order.payload[5] = zero;
        false_order.payload[6] = ctx.claim_call(BuiltinFunction::Tuple, &[zero, one])?;
        let p = &false_order.payload;
        false_order.claim = ctx.claim_call(BuiltinFunction::Tuple, &[p[0], p[1], p[2], p[5]])?;
        assert!(lean_claim(ctx, &roundtrip(&false_order)?).is_err());
        Ok(())
    });
}

#[test]
fn membership_statement() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let c = operation(ctx, "ideal_membership", |ctx| {
            ctx.is_in_ideal(x, &[x], &[x], Default::default())
        })?;
        deterministic(ctx, &c, "↔ r = 0")
    });
}
#[test]
#[ignore = "slow: build all three nontrivial reduction traces"]
fn basis_statements() {
    with_ctx(|ctx| {
        for (k, expected) in KINDS
            .into_iter()
            .zip(["r.support", "IsGroebnerBasis", "↔ r = 0"])
        {
            let c = basis_case(ctx, k)?;
            let l = lean_claim(ctx, &c)?;
            assert!(l.statement.contains(expected));
            assert_eq!(l, lean_claim(ctx, &c)?);
            assert_eq!(l.refusal(), None);
        }
        Ok(())
    });
}
#[test]
#[ignore = "slow: runs Lean"]
fn basis_replay() {
    with_ctx(|ctx| {
        for k in KINDS {
            let mut c = basis_case(ctx, k)?;
            accepts(ctx, &c)?;
            let zero = ctx.construct_builtin(BuiltinFunction::Tuple, &[int(ctx, 0); 2])?;
            *c.payload.last_mut().unwrap() = if k == "groebner_basis" {
                ctx.construct_builtin(BuiltinFunction::Tuple, &[zero; 2])?
            } else {
                zero
            };
            let claim = lean_claim(ctx, &c)?;
            assert!(
                matches!(
                    verin_lean::check(&lean_project(), &[claim], None)
                        .unwrap()
                        .verdicts[0],
                    Verdict::Rejected(_)
                ),
                "{k}"
            );
        }
        Ok(())
    });
}
#[test]
#[ignore = "slow: runs Lean"]
fn replay_proves_ordered_division_even_for_a_non_basis() {
    use verin_format::{read_certificate, write_certificate};
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let one = int(ctx, 1);
        let divisors = [ctx.power(x, int(ctx, 2))?, ctx.add(x, int(ctx, -1))?, x];
        let c = operation(ctx, "polynomial_reduction", |ctx| {
            ctx.reduce(x, &divisors, &[x], Default::default())
        })?;
        let c = read_certificate(ctx, &write_certificate(ctx, &c)?)?;
        assert_eq!(c.payload[5], one);
        let honest = lean_claim(ctx, &c)?;
        let mut wrong_order = honest.clone();
        wrong_order.statement = honest.statement.replace("[g0, g1, g2]", "[g0, g2, g1]");
        assert_ne!(wrong_order.statement, honest.statement);
        let verdicts = verin_lean::check(&lean_project(), &[honest, wrong_order], None)
            .unwrap()
            .verdicts;
        assert!(
            matches!(verdicts[0], Verdict::Accepted),
            "{:?}",
            verdicts[0]
        );
        assert!(
            matches!(verdicts[1], Verdict::Rejected(_)),
            "{:?}",
            verdicts[1]
        );
        Ok(())
    });
}
mod roots;
fn solved(ctx: &Ctx<'_>, param: bool) -> Result<Certificate, Error> {
    use verin_api::SolvingOperations;
    let x = symbol(ctx, "x");
    let f = if param {
        ctx.add(ctx.multiply(symbol(ctx, "a"), x)?, int(ctx, -1))?
    } else {
        ctx.add(ctx.power(x, int(ctx, 2))?, int(ctx, -4))?
    };
    operation(ctx, "solution_set", |ctx| {
        ctx.solve(f, &[x], Default::default())
    })
}
#[test]
fn solution_equations_are_substituted_in_lean() {
    with_ctx(|ctx| {
        for param in [true, false] {
            let c = solved(ctx, param)?;
            let l = lean_claim(ctx, &c)?;
            assert!(l.statement.contains("fun (verin_unknown_0 : ℂ)"));
            assert_eq!(l, lean_claim(ctx, &c)?);
            if param {
                assert!(l.statement.contains("a ≠"), "{}", l.statement);
            }
        }
        Ok(())
    });
}
#[test]
fn solution_replay_refuses_an_extended_unknown() {
    with_ctx(|ctx| {
        let x = member(ctx, "extended", "ExtendedReals");
        let zero = int(ctx, 0);
        let variables = ctx.construct_builtin(BuiltinFunction::Tuple, &[x])?;
        let members = ctx.construct(ctx.registry().function("FiniteSet").unwrap(), &[zero])?;
        let result = ctx.construct(
            ctx.registry().function("solution").unwrap(),
            &[x, variables, members],
        )?;
        let payload = vec![x, variables, result];
        let certificate = Certificate {
            kind: ctx.registry().certificate_kind("solution_set").unwrap(),
            claim: ctx.construct_builtin(BuiltinFunction::Tuple, &payload)?,
            payload,
            cites: Vec::new(),
        };
        assert!(lean_claim(ctx, &certificate).is_err());
        let raised = super::raised_by_acceptance(ctx, &[certificate])?;
        assert!(!matches!(
            raised.levels[0],
            EvidenceLevel::VerinProved | EvidenceLevel::LeanCertified
        ));
        Ok(())
    });
}

/// `solve(t^3 - t, t)` for a real `t`, answered `{0, 1}`: both are
/// solutions, but -1 is missing. Verin's checker counts roots only for a
/// complex unknown, so substitution alone must not reach `lean_certified`.
fn incomplete(ctx: &Ctx<'_>) -> Result<Certificate, Error> {
    use verin_api::SolvingOperations;
    let t = member(ctx, "t", "Reals");
    let f = ctx.add(ctx.power(t, int(ctx, 3))?, ctx.multiply(int(ctx, -1), t)?)?;
    let mut c = operation(ctx, "solution_set", |ctx| {
        ctx.solve(f, &[t], Default::default())
    })?;
    let NodeView::Call {
        function,
        arguments: &[unknowns, listed, _],
    } = ctx.view(c.payload[2])?
    else {
        unreachable!()
    };
    let set = ctx.construct(
        ctx.registry().function("FiniteSet").unwrap(),
        &[int(ctx, 0), int(ctx, 1)],
    )?;
    c.payload[2] = ctx.construct(function, &[unknowns, listed, set])?;
    c.claim = ctx.construct_builtin(BuiltinFunction::Tuple, &c.payload)?;
    Ok(c)
}
/// `x^2 - 2x = 0` for `x` in `[0, 1]`, answered `{0, 2}`. Both solve the
/// equation and there are no others, but 2 is not in the domain, which the
/// Lean statement (a nonnegative real unknown) doesn't say.
#[test]
fn a_solution_outside_an_interval_is_not_raised_by_lean() {
    with_ctx(|ctx| {
        let no = ctx.construct_builtin(BuiltinFunction::False, &[])?;
        let interval = ctx.construct(
            ctx.registry().function("Interval").unwrap(),
            &[int(ctx, 0), int(ctx, 1), no, no],
        )?;
        let x = ctx.symbol(
            "inside",
            SymbolOptions {
                domain: Some(interval),
                ..SymbolOptions::default()
            },
        )?;
        let f = ctx.add(ctx.power(x, int(ctx, 2))?, ctx.multiply(int(ctx, -2), x)?)?;
        let variables = ctx.claim_call(BuiltinFunction::Tuple, &[x])?;
        let header = ctx.claim_call(BuiltinFunction::Tuple, &[f])?;
        let members = ctx.construct(
            ctx.registry().function("FiniteSet").unwrap(),
            &[int(ctx, 0), int(ctx, 2)],
        )?;
        let result = ctx.construct(
            ctx.registry().function("solution").unwrap(),
            &[header, variables, members],
        )?;
        let payload = vec![f, variables, result];
        let certificate = Certificate {
            kind: ctx.registry().certificate_kind("solution_set").unwrap(),
            claim: ctx.claim_call(BuiltinFunction::Tuple, &payload)?,
            payload,
            cites: Vec::new(),
        };
        let raised = super::raised_by_acceptance(ctx, &[certificate])?;
        assert_eq!(raised.levels, [EvidenceLevel::Unsupported]);
        assert!(raised.reasons[0].as_ref().unwrap().contains("domain"));
        Ok(())
    });
}
#[test]
fn a_solution_set_proved_complete_in_lean_is_raised() {
    with_ctx(|ctx| {
        let complete = solved(ctx, false)?;
        assert_eq!(
            verin_checking::check_certificate(ctx, &complete)?,
            EvidenceLevel::VerinProved
        );
        let l = lean_claim(ctx, &complete)?;
        assert!(
            l.statement
                .contains("verin_x → verin_x = (-2 : ℂ) ∨ verin_x = (2 : ℂ))"),
            "{}",
            l.statement
        );
        let raised = super::raised_by_acceptance(ctx, &[complete])?;
        assert_eq!(raised.levels, [EvidenceLevel::LeanCertified]);
        Ok(())
    });
}
/// Lean proves the substitution, which is not the whole claim.
fn not_raised(ctx: &Ctx<'_>, c: Certificate) -> Result<(), Error> {
    assert!(!lean_claim(ctx, &c)?.statement.contains("verin_x →"));
    let raised = super::raised_by_acceptance(ctx, &[c])?;
    assert_ne!(raised.levels[0], EvidenceLevel::LeanCertified);
    assert!(raised.reasons[0].as_ref().unwrap().contains("complete"));
    Ok(())
}
#[test]
fn a_parametric_solution_set_is_not_raised_by_substitution() {
    with_ctx(|ctx| not_raised(ctx, solved(ctx, true)?));
}
#[test]
fn an_incomplete_solution_set_is_not_raised_by_substitution() {
    with_ctx(|ctx| not_raised(ctx, incomplete(ctx)?));
}
#[test]
#[ignore = "slow: runs Lean"]
fn solution_replay() {
    with_ctx(|ctx| {
        let project = lean_project();
        for param in [true, false] {
            let mut c = solved(ctx, param)?;
            if param {
                // Lean proves the substitution, which is not the whole claim.
                let l = lean_claim(ctx, &c)?;
                let checked = verin_lean::check(&project, &[l], None).unwrap();
                assert_eq!(checked.verdicts[0], Verdict::Accepted);
            } else {
                accepts(ctx, &c)?;
                // A missing root: Lean must reject the completeness claim.
                let mut l = lean_claim(ctx, &c)?;
                l.statement = l.statement.replacen(" ∨ verin_x = (2 : ℂ))", ")", 1);
                let checked = verin_lean::check(&project, &[l], None).unwrap();
                assert!(matches!(checked.verdicts[0], Verdict::Rejected(_)));
            }
            c.payload[0] = ctx.add(c.payload[0], int(ctx, 1))?;
            c.claim = ctx.claim_call(BuiltinFunction::Tuple, &c.payload)?;
            assert!(lean_claim(ctx, &c).is_err());
            // Bind both sides to the changed problem, keeping the old roots.
            let NodeView::Call {
                function,
                arguments: &[_, vars, cases],
            } = ctx.view(c.payload[2])?
            else {
                panic!("expected a solution");
            };
            let header = ctx.claim_call(BuiltinFunction::Tuple, &c.payload[..1])?;
            c.payload[2] = ctx.construct(function, &[header, vars, cases])?;
            c.claim = ctx.claim_call(BuiltinFunction::Tuple, &c.payload)?;
            let l = lean_claim(ctx, &c)?;
            assert!(matches!(
                verin_lean::check(&project, &[l], None).unwrap().verdicts[0],
                Verdict::Rejected(_)
            ));
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: runs Lean"]
fn gcd_without_bezout() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let y = symbol(ctx, "y");
        let z = symbol(ctx, "z");
        let c = operation(ctx, "gcd_cofactors", |ctx| {
            ctx.gcd(ctx.multiply(x, y)?, ctx.multiply(x, z)?, Default::default())
        })?;
        deterministic(ctx, &c, "∀ k, k ∣")?;
        accepts(ctx, &c)
    });
}

#[test]
#[ignore = "slow: runs Lean"]
fn primitive_basis_and_positive_membership() {
    use verin_api::{GroebnerBasisOptions, GroebnerBasisOrder};
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let y = symbol(ctx, "y");
        let vars = [x, y];
        let f = ctx.add(ctx.multiply(int(ctx, 2), x)?, int(ctx, 1))?;
        let fs = [f, y];
        let basis = operation(ctx, "groebner_basis", |ctx| {
            ctx.groebner_basis(
                &fs,
                &vars,
                GroebnerBasisOptions {
                    order: GroebnerBasisOrder::GradedLexicographic,
                    modulus: None,
                    ..Default::default()
                },
            )
        })?;
        let mem = operation(ctx, "ideal_membership", |ctx| {
            ctx.is_in_ideal(ctx.add(f, y)?, &fs, &vars, Default::default())
        })?;
        let result = lean_certify(ctx, &[basis, mem], &lean_project(), None)?;
        assert_eq!(
            result.levels,
            [EvidenceLevel::LeanCertified; 2],
            "{:?}",
            result.reasons
        );
        Ok(())
    });
}

#[test]
#[ignore = "slow: runs Lean"]
fn elimination_basis() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let y = symbol(ctx, "y");
        let xy = ctx.multiply(x, y)?;
        let f = ctx.add(xy, int(ctx, -1))?;
        let g = ctx.add(ctx.power(y, int(ctx, 2))?, ctx.multiply(int(ctx, -1), x)?)?;
        let c = operation(ctx, "groebner_basis", |ctx| {
            ctx.groebner_basis(&[f, g], &[x, y], Default::default())
        })?;
        accepts(ctx, &c)
    });
}

fn rational_limit(ctx: &Ctx<'_>, to: BuiltinFunction, degree: i64) -> Result<Certificate, Error> {
    use verin_api::{CalculusOperations, LimitOptions};
    let x = symbol(ctx, "x");
    let p = ctx.add(x, int(ctx, 1))?;
    let q = ctx.add(
        ctx.multiply(int(ctx, 2), ctx.power(x, int(ctx, degree))?)?,
        int(ctx, 3),
    )?;
    let f = ctx.multiply(p, ctx.power(q, int(ctx, -1))?)?;
    let to = Some(ctx.construct_builtin(to, &[])?);
    operation(ctx, "limit", |ctx| {
        ctx.limit(
            f,
            x,
            LimitOptions {
                to,
                ..Default::default()
            },
        )
    })
}

#[test]
fn limit_statement_includes_eventual_denominator_guard() {
    with_ctx(|ctx| {
        let c = rational_limit(ctx, BuiltinFunction::Infinity, 1)?;
        deterministic(ctx, &c, "Filter.Eventually")
    });
}

#[test]
#[ignore = "slow: runs Lean"]
fn limit_replay_checks_the_leading_quotient() {
    with_ctx(|ctx| {
        let mut c = rational_limit(ctx, BuiltinFunction::Infinity, 1)?;
        let smaller = rational_limit(ctx, BuiltinFunction::NegativeInfinity, 2)?;
        let result = lean_certify(ctx, &[c.clone(), smaller], &lean_project(), None)?;
        assert_eq!(
            result.levels,
            [EvidenceLevel::LeanCertified; 2],
            "{:?}",
            result.reasons
        );
        c.payload[4] = int(ctx, 1);
        c.claim = ctx.construct_builtin(BuiltinFunction::Tuple, &c.payload)?;
        let claim = lean_claim(ctx, &c)?;
        assert!(matches!(
            verin_lean::check(&lean_project(), &[claim], None)
                .unwrap()
                .verdicts[0],
            Verdict::Rejected(_)
        ));
        Ok(())
    });
}
mod series;

#[test]
fn solution_replay_refuses_a_header_for_another_equation() {
    with_ctx(|ctx| {
        let mut c = solved(ctx, false)?;
        let NodeView::Call {
            function,
            arguments: &[_, vars, cases],
        } = ctx.view(c.payload[2])?
        else {
            panic!("expected a finite solution");
        };
        let other = relation(ctx, BuiltinFunction::Equal, symbol(ctx, "x"), int(ctx, 0));
        let header = ctx.claim_call(BuiltinFunction::Tuple, &[other])?;
        c.payload[2] = ctx.construct(function, &[header, vars, cases])?;
        c.claim = ctx.claim_call(BuiltinFunction::Tuple, &c.payload)?;
        assert!(lean_claim(ctx, &c).is_err());
        Ok(())
    });
}

/// `e` with the symbol `to` in place of `from`.
fn with_symbol(ctx: &Ctx<'_>, e: Expr, from: Expr, to: Expr) -> Result<Expr, Error> {
    if e == from {
        return Ok(to);
    }
    match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } => {
            let arguments = arguments
                .iter()
                .map(|&argument| with_symbol(ctx, argument, from, to))
                .collect::<Result<Vec<_>, _>>()?;
            ctx.construct(function, &arguments)
        }
        _ => Ok(e),
    }
}

/// The certificate about `to` that `certificate` is about `x`.
fn about(ctx: &Ctx<'_>, certificate: &Certificate, to: Expr) -> Result<Certificate, Error> {
    let x = symbol(ctx, "x");
    Ok(Certificate {
        kind: certificate.kind,
        claim: with_symbol(ctx, certificate.claim, x, to)?,
        payload: certificate
            .payload
            .iter()
            .map(|&e| with_symbol(ctx, e, x, to))
            .collect::<Result<_, _>>()?,
        cites: certificate.cites.clone(),
    })
}

fn refused(ctx: &Ctx<'_>, certificate: &Certificate, reason: &str) -> Result<(), Error> {
    let error = lean_claim(ctx, certificate).unwrap_err();
    assert!(error.message.contains(reason), "{error:?}");
    let raised = super::raised_by_acceptance(ctx, std::slice::from_ref(certificate))?;
    assert_ne!(raised.levels[0], EvidenceLevel::LeanCertified);
    Ok(())
}

/// The expansion of `(x + 1)*c - c` at zero answered by `c*x`.
fn series_with_parameter(ctx: &Ctx<'_>, c: Expr) -> Result<Certificate, Error> {
    let x = symbol(ctx, "x");
    let (zero, one, two) = (int(ctx, 0), int(ctx, 1), int(ctx, 2));
    let expression = ctx.add(
        ctx.multiply(ctx.add(x, one)?, c)?,
        ctx.multiply(int(ctx, -1), c)?,
    )?;
    // Powers from 1 to 2, without logarithms.
    let series = ctx.construct(
        ctx.registry().function("truncated_series").unwrap(),
        &[x, zero, zero, one, two, zero, c],
    )?;
    let payload = vec![expression, x, zero, one, zero, series];
    Ok(Certificate {
        kind: ctx.registry().certificate_kind("series_expansion").unwrap(),
        claim: ctx.construct_builtin(BuiltinFunction::Tuple, &payload)?,
        payload,
        cites: Vec::new(),
    })
}

/// Certificates with a parameter in `domain`; none where it is finite.
fn with_infinite_parameter(name: &str, domain: &str) {
    with_ctx(|ctx| {
        let c = member(ctx, name, domain);
        // At c = oo the input is a difference of infinities.
        refused(ctx, &series_with_parameter(ctx, c)?, "finite scalars")?;
        refused(ctx, &about(ctx, &gcd(ctx)?, c)?, "finite scalars")?;
        for kind in KINDS {
            let certificate = basis_case(ctx, kind)?;
            refused(ctx, &about(ctx, &certificate, c)?, "finite scalars")?;
        }
        Ok(())
    });
}

#[test]
fn a_symbol_that_may_be_infinite_is_no_parameter_of_a_theorem() {
    with_infinite_parameter("r", "ExtendedReals");
}

#[test]
fn a_complex_symbol_that_may_be_infinite_is_no_parameter_of_a_theorem() {
    with_infinite_parameter("z", "ExtendedComplexes");
}

#[test]
fn a_finite_symbol_is_a_parameter_of_a_theorem() {
    with_ctx(|ctx| {
        let finite = symbol(ctx, "c");
        lean_claim(ctx, &series_with_parameter(ctx, finite)?)?;
        lean_claim(ctx, &gcd(ctx)?)?;
        for kind in KINDS {
            lean_claim(ctx, &basis_case(ctx, kind)?)?;
        }
        Ok(())
    });
}

#[test]
fn the_variable_of_a_limit_is_a_scalar() {
    with_ctx(|ctx| {
        let reals = ctx.construct(ctx.registry().function("Reals").unwrap(), &[])?;
        let functions = ctx.construct(
            ctx.registry().function("Functions").unwrap(),
            &[reals, int(ctx, 1)],
        )?;
        let f = ctx.symbol(
            "f",
            SymbolOptions {
                domain: Some(functions),
                ..SymbolOptions::default()
            },
        )?;
        let infinity = ctx.construct_builtin(BuiltinFunction::Infinity, &[])?;
        let (zero, minus_one) = (int(ctx, 0), int(ctx, -1));
        // The reciprocal tends to zero at infinity.
        let limit = |x| -> Result<Certificate, Error> {
            let payload = vec![ctx.power(x, minus_one)?, x, infinity, zero, zero];
            Ok(Certificate {
                kind: ctx.registry().certificate_kind("limit").unwrap(),
                claim: ctx.construct_builtin(BuiltinFunction::Tuple, &payload)?,
                payload,
                cites: Vec::new(),
            })
        };
        lean_claim(ctx, &limit(symbol(ctx, "x"))?)?;
        lean_claim(ctx, &limit(member(ctx, "r", "ExtendedReals"))?)?;
        refused(ctx, &limit(f)?, "scalars")
    });
}
