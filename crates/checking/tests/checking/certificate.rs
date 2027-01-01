use verin_checking::{REWRITE_CHAIN, record, rewrite_chain, rewrite_chain_steps};
use verin_kernel::*;

use crate::support::*;

fn step(ctx: &Ctx<'_>, arguments: Vec<Expr>, output: Expr, theorems: &[&str]) -> ConstructionStep {
    let _ = ctx;
    ConstructionStep {
        function: BuiltinFunction::Power.id(),
        arguments,
        output,
        conditions: Vec::new(),
        assumed: Vec::new(),
        theorems: theorems.iter().map(|name| theorem(name)).collect(),
    }
}

#[test]
fn steps_survive_a_rewrite_chain_unchanged() {
    with_ctx(|ctx| {
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        let mut guarded = step(
            ctx,
            vec![x, int(ctx, 0)],
            int(ctx, 1),
            &["Verin.Rules.exponentZero"],
        );
        guarded.conditions = vec![relation(ctx, BuiltinFunction::NotEqual, y, int(ctx, 0))];
        let steps = vec![
            step(ctx, vec![x, int(ctx, 1)], x, &["Verin.Rules.exponentOne"]),
            guarded,
            step(ctx, vec![y, int(ctx, 1)], y, &["Verin.Rules.exponentOne"]),
        ];
        let claim = relation(ctx, BuiltinFunction::Equal, x, x);
        let certificate = rewrite_chain(ctx, claim, &steps)?;
        assert_eq!(
            Some(certificate.kind),
            ctx.registry().certificate_kind(REWRITE_CHAIN)
        );
        assert_eq!(certificate.claim, claim);
        // Cites are sorted, without duplicates.
        assert_eq!(
            certificate.cites,
            vec![
                theorem("Verin.Rules.exponentOne"),
                theorem("Verin.Rules.exponentZero")
            ]
        );
        assert_eq!(rewrite_chain_steps(ctx, &certificate)?, steps);
        Ok(())
    });
}

#[test]
fn an_external_citation_does_not_prove_a_false_step() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let wrong = ctx.add(x, int(ctx, 1))?;
        let claim = relation(ctx, BuiltinFunction::Equal, x, wrong);
        let mislabeled = step(
            ctx,
            vec![x, int(ctx, 1)],
            wrong,
            &["OSR.Algebra.powOne_complex"],
        );
        let certificate = rewrite_chain(ctx, claim, &[mislabeled])?;
        let error = verin_checking::check_certificate(ctx, &certificate).unwrap_err();
        assert!(matches!(error.kind, ErrorKind::ClaimRefuted { .. }));
        Ok(())
    });
}

#[test]
fn the_kind_is_registered_with_its_format_version() {
    let _test = verin_test_support::start();
    let registry = registry();
    let kind = registry.certificate_kind(REWRITE_CHAIN).unwrap();
    let descriptor = registry.certificate_kind_descriptor(kind).unwrap();
    assert_eq!(
        descriptor.format_version,
        verin_checking::certificate::REWRITE_CHAIN_VERSION
    );
}

#[test]
fn a_simplify_certificate_claims_equality() {
    with_ctx(|ctx| {
        let input = verin_parsing::parse(ctx, "sin(x)^2 + cos(x)^2", false)?;
        let (result, recording) = record(ctx, |ctx| simplify(ctx, input));
        let result = result?;
        let (certificate, level) = recording.certify(ctx, result)?;
        assert_eq!(
            certificate.claim,
            relation(ctx, BuiltinFunction::Equal, input, result)
        );
        assert_eq!(level, EvidenceLevel::VerinProved);
        Ok(())
    });
}

#[test]
fn an_assume_certificate_cites_the_rules_the_rebuild_used() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let root = ctx.power(ctx.power(x, int(ctx, 2))?, fraction(ctx, 1, 2))?;
        let condition = relation(ctx, BuiltinFunction::GreaterOrEqual, x, int(ctx, 0));
        let (result, recording) = record(ctx, |ctx| assume(ctx, root, condition));
        let result = result?;
        let (certificate, level) = recording.certify(ctx, result)?;
        assert!(!certificate.payload.is_empty(), "{:?}", recording.steps());
        assert!(
            certificate
                .cites
                .contains(&theorem("Verin.Rules.nonnegativeTower"))
        );
        // The original expression stays on the left, restricted by the
        // assumption. Compare its domain and value to the actual result.
        let input = ctx.guarded(root, &[condition])?;
        assert_eq!(
            certificate.claim,
            ctx.claim_call(BuiltinFunction::Equal, &[input, result])?
        );
        assert_eq!(level, EvidenceLevel::NumericallyChecked);
        Ok(())
    });
}

/// Facts assumed about expressions, as a recorded step carries them.
fn assumed(e: Expr, bits: u32) -> (Expr, Facts) {
    let facts = Facts {
        bits: FactBits(bits),
        ..Facts::default()
    };
    (e, facts)
}

/// `x^a x^b = 1` where `x ≠ 0` and `a + b = 0`. The sum is no part of the
/// product: the rule builds it.
#[test]
fn a_fact_about_what_a_rule_builds_stays_a_premise() {
    with_ctx(|ctx| {
        let [x, a, b, c] = ["x", "a", "b", "c"].map(|name| symbol(ctx, name));
        let (sum, other) = (ctx.add(a, b)?, ctx.add(a, c)?);
        let merged = ConstructionStep {
            function: BuiltinFunction::Multiply.id(),
            assumed: vec![
                assumed(x, FactBits::NONZERO),
                assumed(sum, FactBits::ZERO),
                assumed(other, FactBits::NONZERO),
            ],
            ..step(
                ctx,
                vec![ctx.power(x, a)?, ctx.power(x, b)?],
                int(ctx, 1),
                &["Verin.Rules.mergePowers"],
            )
        };
        let claim = ctx.claim_call(BuiltinFunction::Equal, &[x, x])?;
        let certificate = rewrite_chain(ctx, claim, std::slice::from_ref(&merged))?;
        let zero = int(ctx, 0);
        // Nothing is said about `a + c`: the product has no `c`.
        assert_eq!(
            rewrite_chain_steps(ctx, &certificate)?[0].conditions,
            [
                ctx.claim_call(BuiltinFunction::NotEqual, &[x, zero])?,
                ctx.claim_call(BuiltinFunction::Equal, &[sum, zero])?,
            ]
        );
        // Without the premise on the sum, x = 2, a = b = 1 refutes it.
        verin_checking::check_step(ctx, &merged)?;
        Ok(())
    });
}

/// `(p^2)^(1/2) = p` where `p` is `x` (given `y ≠ 0`) or 1, and `x ≥ 0`.
#[test]
fn a_fact_about_a_guarded_branch_stays_a_premise() {
    with_ctx(|ctx| {
        let (x, y, t) = (
            symbol(ctx, "x"),
            symbol(ctx, "y"),
            member(ctx, "t", "Reals"),
        );
        let zero = int(ctx, 0);
        let branch = ctx.guarded(x, &[relation(ctx, BuiltinFunction::NotEqual, y, zero)])?;
        let p = ctx.construct_builtin(
            BuiltinFunction::Piecewise,
            &[
                branch,
                relation(ctx, BuiltinFunction::Greater, t, zero),
                int(ctx, 1),
                ctx.construct_builtin(BuiltinFunction::True, &[])?,
            ],
        )?;
        let root = ConstructionStep {
            assumed: vec![assumed(x, FactBits::NONNEGATIVE)],
            ..step(
                ctx,
                vec![ctx.power(p, int(ctx, 2))?, fraction(ctx, 1, 2)],
                p,
                &["Verin.Rules.nonnegativeTower"],
            )
        };
        let claim = ctx.claim_call(BuiltinFunction::Equal, &[x, x])?;
        let certificate = rewrite_chain(ctx, claim, &[root])?;
        assert_eq!(
            rewrite_chain_steps(ctx, &certificate)?[0].conditions,
            [ctx.claim_call(BuiltinFunction::GreaterOrEqual, &[x, zero])?]
        );
        Ok(())
    });
}

/// A finite value assumed of an extended symbol is a premise as well.
#[test]
fn an_assumed_finite_value_stays_a_premise() {
    with_ctx(|ctx| {
        let z = member(ctx, "z", "ExtendedComplexes");
        let mut finite = assumed(z, 0);
        finite.1.domain.standard = StandardDomain(StandardDomain::COMPLEXES);
        let power = ConstructionStep {
            assumed: vec![finite],
            ..step(ctx, vec![z, int(ctx, 1)], z, &["Verin.Rules.exponentOne"])
        };
        let claim = ctx.claim_call(BuiltinFunction::Equal, &[z, z])?;
        let certificate = rewrite_chain(ctx, claim, &[power])?;
        let set = ctx.construct(ctx.registry().function("Complexes").unwrap(), &[])?;
        assert_eq!(
            rewrite_chain_steps(ctx, &certificate)?[0].conditions,
            [ctx.claim_call(BuiltinFunction::Element, &[z, set])?]
        );
        Ok(())
    });
}

#[test]
fn certifying_a_recorded_assumption_honors_the_minimum_evidence() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let root = ctx.power(ctx.power(x, int(ctx, 2))?, fraction(ctx, 1, 2))?;
        let condition = relation(ctx, BuiltinFunction::GreaterOrEqual, x, int(ctx, 0));
        let (result, recording) = record(ctx, |ctx| assume(ctx, root, condition));
        let result = result?;
        let settings = std::sync::Arc::new(Settings {
            minimum_evidence: Some(EvidenceLevel::VerinProved),
            ..ctx.settings().as_ref().clone()
        });
        let error = ctx
            .with_settings(settings, |ctx| recording.certify(ctx, result))
            .unwrap_err();
        assert!(matches!(error.kind, ErrorKind::InsufficientEvidence));
        Ok(())
    });
}

#[test]
fn a_value_no_operation_returned_has_no_certificate() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let (_, recording) = record(ctx, |ctx| simplify(ctx, x));
        let error = recording.certificate(ctx, int(ctx, 7)).unwrap_err();
        assert!(matches!(error.kind, ErrorKind::InvalidArgument { .. }));
        Ok(())
    });
}

#[test]
fn a_replace_matching_claim_is_conditional_on_its_rules() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let a = ctx.call_named(
            "pattern_variable",
            &[
                Value::Text("a".into()),
                Value::Nothing,
                Value::Nothing,
                Value::Nothing,
            ],
        )?;
        let Value::Expr(a) = a else {
            panic!("a placeholder is an expression")
        };
        let subject = ctx.power(x, int(ctx, 2))?;
        // A false rule: applying it must not count as a bug in Verin.
        let arguments = [
            Value::Expr(subject),
            Value::List(vec![Value::Expr(ctx.power(a, int(ctx, 2))?)]),
            Value::Expr(ctx.power(a, int(ctx, 3))?),
            Value::Nothing,
        ];
        let (result, recording) = record(ctx, |ctx| {
            match ctx.call_named("replace_matching", &arguments)? {
                Value::Expr(e) => Ok::<Expr, Error>(e),
                _ => panic!("replace_matching returns an expression"),
            }
        });
        let result = result?;
        assert_eq!(result, ctx.power(x, int(ctx, 3))?);
        let (certificate, level) = recording.certify(ctx, result)?;
        let NodeView::Call { function, .. } = ctx.view(certificate.claim)? else {
            panic!("the claim is a call")
        };
        assert_eq!(function, BuiltinFunction::Implies.id());
        assert_ne!(level, EvidenceLevel::VerinProved);
        Ok(())
    });
}

/// Trial answers must not become the premises of the theorem about them.
#[test]
fn recorded_assumptions_refute_wrong_values_and_domains() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let zero = int(ctx, 0);
        let one = int(ctx, 1);
        let positive = relation(ctx, BuiltinFunction::Greater, x, zero);
        let above_one = relation(ctx, BuiltinFunction::Greater, x, one);
        let input = [Value::Expr(x), Value::Expr(positive), Value::Bool(false)];
        for bad in [
            ctx.guarded(ctx.add(x, one)?, &[positive])?,
            x,
            ctx.guarded(x, &[above_one])?,
        ] {
            let (_, recording) = record(ctx, |ctx| {
                ctx.record(|| Step {
                    operation: ctx.operation("assume").unwrap(),
                    inputs: input.to_vec(),
                    output: Value::Expr(bad),
                    rule: None,
                    certificate: None,
                });
            });
            let error = recording.certify(ctx, bad).unwrap_err();
            assert!(
                matches!(error.kind, ErrorKind::ClaimRefuted { .. }),
                "{error:?}"
            );
        }
        Ok(())
    });
}

#[test]
fn simplify_identity_header_cannot_lower_a_result_guard_to_a_premise() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let one = int(ctx, 1);
        let positive = relation(ctx, BuiltinFunction::Greater, x, int(ctx, 0));
        let above_one = relation(ctx, BuiltinFunction::Greater, x, one);
        let input = ctx.guarded(x, &[positive])?;
        let tuple = |items: &[Expr]| ctx.construct_builtin(BuiltinFunction::Tuple, items);
        for (bare, guards) in [
            (ctx.add(x, one)?, &[positive][..]),
            (x, &[][..]),
            (x, &[above_one][..]),
        ] {
            let result = ctx.guarded(bare, guards)?;
            let claim = verin_checking::certificate::claim(
                ctx,
                "simplify",
                &[Value::Expr(input)],
                &Value::Expr(result),
            )?;
            let mut certificate = rewrite_chain(ctx, claim, &[])?;
            certificate
                .payload
                .push(tuple(&[x, bare, tuple(&[positive])?, tuple(guards)?])?);
            let bytes = verin_format::write_certificate(ctx, &certificate)?;
            let decoded = verin_format::read_certificate(ctx, &bytes)?;
            let error = verin_checking::check_certificate(ctx, &decoded).unwrap_err();
            assert!(
                matches!(error.kind, ErrorKind::ClaimRefuted { .. }),
                "{error:?}"
            );
        }
        Ok(())
    });
}

#[test]
fn a_rewrite_step_cannot_assume_its_output_guard() {
    with_ctx(|ctx| {
        // Use a nonconstant guard: the constructor rejects a literal false
        // condition before a certificate can be checked.
        let x = symbol(ctx, "x");
        let guard = relation(ctx, BuiltinFunction::Less, x, int(ctx, 1));
        let output = ctx.guarded(x, &[guard])?;
        let step = step(
            ctx,
            vec![x, int(ctx, 1)],
            output,
            &["Verin.Rules.exponentOne"],
        );
        // Even a true overall equation must not lend evidence to a false step.
        let claim = relation(ctx, BuiltinFunction::Equal, x, x);
        let certificate = rewrite_chain(ctx, claim, &[step])?;
        let error = verin_checking::check_certificate(ctx, &certificate).unwrap_err();
        assert!(
            matches!(error.kind, ErrorKind::ClaimRefuted { .. }),
            "{error:?}"
        );
        Ok(())
    });
}

#[test]
fn a_legacy_outer_guard_cannot_certify_a_narrowed_result() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let equality = ctx.claim_call(BuiltinFunction::Equal, &[x, x])?;
        let guard = relation(ctx, BuiltinFunction::Greater, x, int(ctx, 1));
        let legacy = rewrite_chain(ctx, ctx.guarded(equality, &[guard])?, &[])?;
        let bytes = verin_format::write_certificate(ctx, &legacy)?;
        let decoded = verin_format::read_certificate(ctx, &bytes)?;
        assert!(verin_checking::check_certificate(ctx, &decoded).is_err());
        assert!(verin_checking::lean::lean_claim(ctx, &decoded).is_err());
        Ok(())
    });
}

#[test]
fn a_serialized_operation_step_only_certifies_its_own_answer() {
    use verin_checking::{RecordedStep, check_operation_step};
    use verin_format::{read_steps, write_steps};
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let (one, two, negative_one) = (int(ctx, 1), int(ctx, 2), int(ctx, -1));
        let a = ctx.add(ctx.power(x, two)?, negative_one)?;
        let b = ctx.add(x, negative_one)?;
        let expr = ctx.multiply(a, ctx.power(b, negative_one)?)?;
        let inputs = vec![Value::Expr(expr)];
        let (answer, log) = record(ctx, |ctx| ctx.call_named("cancel", &inputs));
        let Value::Expr(answer) = answer? else {
            panic!("cancel must return an expression");
        };
        let cert = log.certificate(ctx, answer)?;
        let NodeView::Guarded { value, conditions } = ctx.view(answer)? else {
            panic!("cancel must retain the pole");
        };
        let extra = relation(ctx, BuiltinFunction::NotEqual, x, int(ctx, 0));
        for (index, output) in [
            answer,
            ctx.guarded(ctx.add(value, one)?, conditions)?,
            value,
            ctx.guarded(answer, &[extra])?,
        ]
        .into_iter()
        .enumerate()
        {
            let encoded = write_steps(
                ctx,
                &[RecordedStep::Operation(Step {
                    operation: ctx.operation("cancel").unwrap(),
                    inputs: inputs.clone(),
                    output: Value::Expr(output),
                    rule: None,
                    certificate: Some(cert.clone()),
                })],
            )?;
            let decoded = read_steps(ctx, &encoded)?;
            let [RecordedStep::Operation(step)] = decoded.as_slice() else {
                panic!("expected one operation step");
            };
            assert_eq!(
                check_operation_step(ctx, step)?,
                if index == 0 {
                    EvidenceLevel::VerinProved
                } else {
                    EvidenceLevel::Unsupported
                }
            );
        }
        Ok(())
    });
}

#[test]
fn certification_keeps_the_producing_claim_after_unchanged_calls() {
    use verin_api::{AlgebraOperations, AlgebraicNumbersOperations};
    for operation in ["expand", "cancel", "all_roots"] {
        with_ctx(|ctx| {
            let x = symbol(ctx, "x");
            let y = symbol(ctx, "y");
            let input = ctx.power(ctx.add(x, y)?, int(ctx, 2))?;
            let (result, recording) = record(ctx, |ctx| {
                let output = ctx.force(ctx.expand(input, Default::default())?)?;
                match operation {
                    "expand" => {
                        assert_eq!(ctx.force(ctx.expand(output, Default::default())?)?, output)
                    }
                    "cancel" => {
                        assert_eq!(ctx.force(ctx.cancel(output, Default::default())?)?, output)
                    }
                    _ => assert!(ctx.all_roots(output, x, Default::default()).is_err()),
                }
                Ok::<_, Error>(output)
            });
            let output = result?;
            let (c, level) = recording
                .certify(ctx, output)
                .unwrap_or_else(|error| panic!("certifying after {operation}: {error}"));
            assert_eq!(
                c.claim,
                ctx.claim_call(BuiltinFunction::Equal, &[input, output])?,
                "after {operation}"
            );
            assert_eq!(level, EvidenceLevel::VerinProved);
            Ok(())
        });
    }
}

/// `1/(x + 1)` is its own partial fraction: that call only says `t = t`.
#[test]
fn unchanged_partial_fractions_certify_nothing() {
    use verin_api::AlgebraOperations;
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let input = ctx.power(ctx.add(x, int(ctx, 1))?, int(ctx, -1))?;
        let (result, recording) = record(ctx, |ctx| {
            ctx.force(ctx.apart(input, x, Default::default())?)
        });
        assert_eq!(result?, input);
        assert!(recording.certify(ctx, input).is_err());
        Ok(())
    });
}

#[test]
fn a_failed_root_call_does_not_certify_its_intermediate_expansion() {
    use verin_api::{AlgebraOperations, AlgebraicNumbersOperations};
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let y = symbol(ctx, "y");
        let input = ctx.power(ctx.add(x, y)?, int(ctx, 2))?;
        let output = ctx.force(ctx.expand(input, Default::default())?)?;
        let (result, recording) = record(ctx, |ctx| ctx.all_roots(input, x, Default::default()));
        assert!(result.is_err());
        assert!(recording.certify(ctx, output).is_err());
        Ok(())
    });
}

/// A valid proof of the same output for a different problem is not evidence.
fn check_modified_inputs(
    ctx: &Ctx<'_>,
    name: &str,
    result: Result<Expr, Error>,
    log: &verin_checking::Recording,
    changes: &[(usize, Value)],
) -> Result<(), Error> {
    use verin_checking::{RecordedStep, check_operation_step};
    let output = Value::Expr(result?);
    let operation = ctx.operation(name).unwrap();
    let step = log
        .steps()
        .into_iter()
        .find_map(|step| match step {
            RecordedStep::Operation(s)
                if s.operation == operation && s.output == output && s.certificate.is_some() =>
            {
                Some(s)
            }
            _ => None,
        })
        .expect("missing certificate");
    assert_ne!(
        check_operation_step(ctx, &step)?,
        EvidenceLevel::Unsupported
    );
    if name == "solve" {
        let mut legacy = step.clone();
        legacy.inputs.truncate(3);
        assert_eq!(
            check_operation_step(ctx, &legacy)?,
            check_operation_step(ctx, &step)?
        );
    }
    for &(index, ref replacement) in changes {
        let mut changed = step.clone();
        assert_ne!(changed.inputs[index], *replacement);
        changed.inputs[index] = replacement.clone();
        assert_eq!(
            check_operation_step(ctx, &changed)?,
            EvidenceLevel::Unsupported,
            "{name} input {index}"
        );
    }
    Ok(())
}

#[test]
fn solution_step_binds_equations_and_unknowns() {
    use verin_api::SolvingOperations;
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let f = ctx.add(ctx.power(x, int(ctx, 2))?, int(ctx, -4))?;
        let (answer, log) = record(ctx, |ctx| ctx.solve(f, &[x], Default::default()));
        check_modified_inputs(
            ctx,
            "solve",
            answer,
            &log,
            &[
                (0, Value::Expr(x)),
                (1, Value::List(vec![Value::Expr(symbol(ctx, "y"))])),
            ],
        )
    });
}

#[test]
fn limit_step_binds_point_and_side() {
    use verin_api::{CalculusOperations, LimitOptions};
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let f = ctx.add(x, int(ctx, 1))?;
        let to = Some(int(ctx, 0));
        let (answer, log) = record(ctx, |ctx| {
            ctx.limit(
                f,
                x,
                LimitOptions {
                    to,
                    ..Default::default()
                },
            )
        });
        check_modified_inputs(
            ctx,
            "limit",
            answer,
            &log,
            &[
                (2, Value::Expr(int(ctx, 1))),
                (3, Value::Text("left".into())),
            ],
        )
    });
}

#[test]
fn antiderivative_step_binds_integrand_and_variable() {
    use verin_api::IntegrationOperations;
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let (answer, log) = record(ctx, |ctx| ctx.integrate(x, x, Default::default()));
        check_modified_inputs(
            ctx,
            "integrate",
            answer,
            &log,
            &[
                (0, Value::Expr(int(ctx, 1))),
                (1, Value::Expr(symbol(ctx, "y"))),
            ],
        )
    });
}
