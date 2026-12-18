use super::*;
use verin_api::{
    CalculusOperations, LimitOptions, LimitSide, SeriesExpansionOptions, SeriesExpansionSide,
};

fn examples(ctx: &Ctx<'_>, limit: bool) -> Result<Vec<Certificate>, Error> {
    let mut claims = vec![];
    let x = symbol(ctx, "x");
    let one = int(ctx, 1);
    let minus = int(ctx, -1);
    for sign in [0, 1, -1] {
        let at = match sign {
            0 => int(ctx, 0),
            1 => ctx.construct_builtin(BuiltinFunction::Infinity, &[])?,
            _ => ctx.construct_builtin(BuiltinFunction::NegativeInfinity, &[])?,
        };
        let t = if sign == 0 { x } else { ctx.power(x, minus)? };
        let inv = if sign == 0 { ctx.power(t, minus)? } else { x };
        let unit = ctx.add(one, t)?;
        let exp = ctx.construct_builtin(BuiltinFunction::Exp, &[t])?;
        let log = ctx.construct_builtin(BuiltinFunction::Log, &[unit])?;
        let sin = ctx.construct_builtin(BuiltinFunction::Sin, &[t])?;
        let mut fs = vec![
            ctx.power(unit, minus)?,
            ctx.multiply(ctx.add(exp, minus)?, inv)?,
            ctx.multiply(log, inv)?,
            ctx.multiply(sin, inv)?,
        ];
        if sign == 0 {
            fs.extend([
                ctx.multiply(exp, inv)?,
                ctx.power(t, fraction(ctx, 1, 2))?,
                ctx.power(t, fraction(ctx, -1, 2))?,
                ctx.construct_builtin(BuiltinFunction::Log, &[t])?,
            ]);
            if !limit {
                fs.extend([
                    ctx.power(x, x)?,
                    ctx.multiply(
                        ctx.construct_builtin(
                            BuiltinFunction::Exp,
                            &[ctx.multiply(symbol(ctx, "a"), x)?],
                        )?,
                        inv,
                    )?,
                    ctx.power(ctx.add(t, ctx.power(t, int(ctx, 2))?)?, fraction(ctx, 1, 2))?,
                    ctx.power(
                        ctx.construct_builtin(BuiltinFunction::Log, &[t])?,
                        int(ctx, 2),
                    )?,
                ]);
            }
        }
        for (i, f) in fs.into_iter().enumerate() {
            let right = sign == 0 && i >= 4;
            let c = if limit {
                operation(ctx, "limit", |ctx| {
                    ctx.limit(
                        f,
                        x,
                        LimitOptions {
                            to: Some(at),
                            side: if right {
                                LimitSide::Right
                            } else {
                                LimitSide::Both
                            },
                            ..Default::default()
                        },
                    )
                })?
            } else {
                operation(ctx, "series_expansion", |ctx| {
                    ctx.series_expansion(
                        f,
                        x,
                        SeriesExpansionOptions {
                            at: Some(at),
                            up_to: Some(int(ctx, if i >= 4 { 1 } else { 2 })),
                            side: if right {
                                SeriesExpansionSide::Right
                            } else {
                                SeriesExpansionSide::Both
                            },
                            ..Default::default()
                        },
                    )
                })?
            };
            claims.push(c);
        }
    }
    // A translated, left-hand removable singularity.
    let h = ctx.add(x, int(ctx, -2))?;
    let f = ctx.multiply(
        ctx.construct_builtin(BuiltinFunction::Sin, &[h])?,
        ctx.power(h, minus)?,
    )?;
    claims.push(if limit {
        operation(ctx, "limit", |ctx| {
            ctx.limit(
                f,
                x,
                LimitOptions {
                    to: Some(int(ctx, 2)),
                    side: LimitSide::Left,
                    ..Default::default()
                },
            )
        })?
    } else {
        operation(ctx, "series_expansion", |ctx| {
            ctx.series_expansion(
                f,
                x,
                SeriesExpansionOptions {
                    at: Some(int(ctx, 2)),
                    up_to: Some(int(ctx, 2)),
                    side: SeriesExpansionSide::Left,
                    ..Default::default()
                },
            )
        })?
    });
    Ok(claims)
}

#[test]
#[ignore = "slow: runs Lean"]
fn series_and_limit_replay() {
    with_ctx(|ctx| {
        let series = examples(ctx, false)?;
        let limits = examples(ctx, true)?;
        for (kind, cs) in [("series", &series), ("limit", &limits)] {
            let result = lean_certify(ctx, cs, &lean_project(), None)?;
            for (i, level) in result.levels.iter().enumerate() {
                assert_eq!(
                    *level,
                    EvidenceLevel::LeanCertified,
                    "{kind} {i}: {:?}",
                    result.reasons[i]
                );
            }
        }
        // Rebuild the tuple as well, so the rejection checks the mathematics.
        let mut wrong = series[0].clone();
        let NodeView::Call {
            function,
            arguments,
        } = ctx.view(wrong.payload[5])?
        else {
            unreachable!()
        };
        let mut args = arguments.to_vec();
        *args.last_mut().unwrap() = int(ctx, 3);
        wrong.payload[5] = ctx.construct(function, &args)?;
        wrong.claim = ctx.construct_builtin(BuiltinFunction::Tuple, &wrong.payload)?;
        assert!(matches!(
            verin_checking::check_certificate(ctx, &wrong),
            Err(Error {
                kind: ErrorKind::ClaimRefuted { .. },
                ..
            })
        ));
        let mut pole = limits[4].clone();
        pole.payload[4] = ctx.construct_builtin(BuiltinFunction::NegativeInfinity, &[])?;
        pole.claim = ctx.construct_builtin(BuiltinFunction::Tuple, &pole.payload)?;
        let rejected = verin_lean::check(
            &lean_project(),
            &[lean_claim(ctx, &wrong)?, lean_claim(ctx, &pole)?],
            None,
        )
        .unwrap();
        assert!(
            rejected
                .verdicts
                .iter()
                .all(|v| matches!(v, Verdict::Rejected(_)))
        );
        Ok(())
    });
}
