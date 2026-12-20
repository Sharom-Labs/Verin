//! Check the serialized claims themselves in Lean, without borrowing the
//! Rust checker's refutations. Each case includes one successful control.

use super::*;
use verin_api::GcdOptions;
use verin_checking::certificate::claim;
use verin_format::{read_certificate, write_certificate};

fn recorded_answer(
    ctx: &Ctx<'_>,
    name: &str,
    inputs: &[Value],
    output: Expr,
    certificate: Option<Certificate>,
) -> Result<Certificate, Error> {
    let (_, recording) = record(ctx, |ctx| {
        ctx.record(|| Step {
            operation: ctx.operation(name).unwrap(),
            inputs: inputs.to_vec(),
            output: Value::Expr(output),
            rule: None,
            certificate,
        });
    });
    recording.certificate(ctx, output)
}

#[test]
#[ignore = "slow: runs Lean"]
fn serialized_certificates_distinguish_values_and_both_directions_of_definedness() {
    use BuiltinFunction as B;
    let encoded = with_ctx(|ctx| {
        let mut cases = Vec::new();
        let x = symbol(ctx, "x");
        let (zero, one, two, seven, nine) = (
            int(ctx, 0),
            int(ctx, 1),
            int(ctx, 2),
            int(ctx, 7),
            int(ctx, 9),
        );
        let eq = |a, b| ctx.claim_call(B::Equal, &[a, b]);
        let gt = |a| relation(ctx, B::Greater, x, a);
        let ne = |a| relation(ctx, B::NotEqual, x, a);
        let at_zero = relation(ctx, B::Equal, x, zero);
        let pos = gt(zero);
        let too_narrow = gt(one);
        let guard = |e, g| ctx.guarded(e, &[g]);
        let tuple = |args: &[Expr]| ctx.claim_call(B::Tuple, args);
        let add = |cases: &mut Vec<_>, name, index, cert: Certificate| -> Result<(), Error> {
            cases.push((name, index, write_certificate(ctx, &cert)?));
            Ok(())
        };

        // Compare the returned values of a round-tripped lambda at the
        // boundary against the branch decision on a symbolic argument.
        let slot = ctx.slot(0)?;
        let inv = ctx.power(slot, int(ctx, -1))?;
        let truth = ctx.construct_builtin(B::True, &[])?;
        for (case, test, good, expected_guard) in [
            (
                "dead lambda branch",
                relation(ctx, B::NotEqual, slot, zero),
                zero,
                at_zero,
            ),
            (
                "partial reflexive condition",
                relation(ctx, B::Equal, inv, inv),
                two,
                ne(zero),
            ),
        ] {
            let reciprocal_arm = good == zero;
            let body = ctx.construct_builtin(
                B::Piecewise,
                &[
                    if reciprocal_arm { inv } else { seven },
                    test,
                    if reciprocal_arm { seven } else { nine },
                    truth,
                ],
            )?;
            let lambda = ctx.lambda(1, body)?;
            let holder = rewrite_chain(ctx, eq(lambda, lambda)?, &[])?;
            let holder = read_certificate(ctx, &write_certificate(ctx, &holder)?)?;
            let NodeView::Call {
                arguments: &[lambda, _],
                ..
            } = ctx.view(holder.claim)?
            else {
                panic!("lambda was lost")
            };
            let actual = ctx.apply(lambda, &[good])?;
            assert_eq!(actual, seven, "{case}");
            let symbolic = ctx.apply(lambda, &[x])?;
            let reference = if reciprocal_arm {
                guard(symbolic, at_zero)?
            } else {
                symbolic
            };
            if !reciprocal_arm {
                assert!(matches!(
                    ctx.apply(lambda, &[zero]).unwrap_err().kind,
                    ErrorKind::Undefined { .. }
                ));
            }
            for (i, result) in [
                guard(actual, expected_guard)?,
                guard(nine, expected_guard)?,
                actual,
                ctx.guarded(actual, &[expected_guard, too_narrow])?,
            ]
            .into_iter()
            .enumerate()
            {
                add(
                    &mut cases,
                    case,
                    i,
                    rewrite_chain(ctx, eq(reference, result)?, &[])?,
                )?;
            }
        }

        let xp1 = ctx.add(x, one)?;
        let assume_inputs = [Value::Expr(x), Value::Expr(pos)];
        for (i, output) in [guard(x, pos)?, guard(xp1, pos)?, x, guard(x, too_narrow)?]
            .into_iter()
            .enumerate()
        {
            add(
                &mut cases,
                "assume",
                i,
                recorded_answer(ctx, "assume", &assume_inputs, output, None)?,
            )?;
        }

        // Match the simplify identity header, even when the answer is
        // false. Comparison of the header and claim is not a proof.
        let subject = guard(x, pos)?;
        let square_root = ctx.power(ctx.power(x, two)?, fraction(ctx, 1, 2))?;
        for (i, (bare, guards)) in [
            (x, &[pos][..]),
            (xp1, &[pos][..]),
            (square_root, &[][..]),
            (x, &[too_narrow][..]),
        ]
        .into_iter()
        .enumerate()
        {
            let output = ctx.guarded(bare, guards)?;
            let asserted = claim(
                ctx,
                "simplify",
                &[Value::Expr(subject)],
                &Value::Expr(output),
            )?;
            let mut cert = rewrite_chain(ctx, asserted, &[])?;
            cert.payload
                .push(tuple(&[x, bare, tuple(&[pos])?, tuple(guards)?])?);
            add(&mut cases, "simplify", i, cert)?;
        }

        let a = ctx.add(ctx.power(x, two)?, int(ctx, -1))?;
        let b = ctx.add(x, int(ctx, -1))?;
        let input = ctx.multiply(a, ctx.power(b, int(ctx, -1))?)?;
        let (gcd, recording) = record(ctx, |ctx| ctx.gcd(a, b, GcdOptions::default()));
        let gcd = recording.certificate(ctx, gcd?)?;
        let pole = ne(one);
        for (i, output) in [
            guard(xp1, pole)?,
            guard(ctx.add(x, two)?, pole)?,
            xp1,
            ctx.guarded(xp1, &[pole, too_narrow])?,
        ]
        .into_iter()
        .enumerate()
        {
            add(
                &mut cases,
                "cancel",
                i,
                recorded_answer(
                    ctx,
                    "cancel",
                    &[Value::Expr(input)],
                    output,
                    Some(gcd.clone()),
                )?,
            )?;
        }

        let input = guard(x, ne(zero))?;
        for (i, (step_output, overall_output)) in [
            (input, input),
            (guard(xp1, ne(zero))?, input),
            (x, x),
            (ctx.guarded(x, &[ne(zero), too_narrow])?, input),
        ]
        .into_iter()
        .enumerate()
        {
            let step = ConstructionStep {
                function: B::Power.id(),
                arguments: vec![x, one],
                output: step_output,
                conditions: vec![ne(zero)],
                assumed: Vec::new(),
                theorems: vec![theorem("Verin.Rules.exponentOne")],
            };
            add(
                &mut cases,
                "rewrite step",
                i,
                rewrite_chain(ctx, eq(input, overall_output)?, &[step])?,
            )?;
        }
        Ok(cases)
    });
    let claims = with_ctx(|ctx| {
        encoded
            .iter()
            .map(|(name, i, bytes)| {
                let certificate = read_certificate(ctx, bytes)?;
                let result = verin_checking::check_certificate(ctx, &certificate);
                if *i != 0 {
                    assert!(
                        !matches!(
                            result,
                            Ok(EvidenceLevel::VerinProved | EvidenceLevel::LeanCertified)
                        ),
                        "{name} {i}: {result:?}"
                    );
                }
                lean_claim(ctx, &certificate)
            })
            .collect::<Result<Vec<_>, _>>()
    });
    let checked = verin_lean::check(&lean_project(), &claims, None).unwrap();
    assert_eq!(checked.verdicts.len(), encoded.len());
    let failures: Vec<_> = encoded
        .iter()
        .zip(&checked.verdicts)
        .zip(&claims)
        .filter(|(((_, i, _), verdict), _)| (*i == 0) != matches!(verdict, Verdict::Accepted))
        .map(|(((name, i, _), verdict), claim)| format!("{name} {i}: {verdict:?}: {claim:?}"))
        .collect();
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}
