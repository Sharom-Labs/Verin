use crate::engine::*;

use crate::support::*;

#[test]
fn numeric_inverses_round_trip() {
    with_ctx(|ctx| {
        let a = integers(ctx, &[&[1, 2], &[3, 4]]);
        let inverse = inverse(ctx, a)?;
        assert_eq!(text(ctx, inverse), "matrix((-2, 1), (3/2, -1/2))");
        assert_eq!(
            text(ctx, product(ctx, a, inverse)?),
            "matrix((1, 0), (0, 1))"
        );
        Ok(())
    });
}

#[test]
fn symbolic_inverses_are_guarded_by_a_nonzero_determinant() {
    with_ctx(|ctx| {
        let s = matrix(ctx, &[&["a", "b"], &["c", "d"]]);
        assert_eq!(
            text(ctx, inverse(ctx, s)?),
            "matrix((d/(-b·c + a·d), -b/(-b·c + a·d)), (-c/(-b·c + a·d), a/(-b·c + a·d)))  (-b·c + a·d ≠ 0)"
        );
        Ok(())
    });
}

#[test]
fn exactly_singular_matrices_raise() {
    with_ctx(|ctx| {
        let numeric = integers(ctx, &[&[1, 2], &[2, 4]]);
        assert_eq!(
            kind(inverse(ctx, numeric).unwrap_err()),
            ErrorKind::SingularMatrix
        );
        let symbolic = matrix(ctx, &[&["x", "x"], &["1", "1"]]);
        assert_eq!(
            kind(inverse(ctx, symbolic).unwrap_err()),
            ErrorKind::SingularMatrix
        );
        Ok(())
    });
}

#[test]
#[ignore = "slow: regression for dense symbolic rational-function systems"]
fn rational_function_inverse_and_solve_specialize() {
    with_plain_ctx(|ctx| {
        let a = matrix(
            ctx,
            &[
                &[
                    "(2*a*b^2-3*a^2-b)/(a+1)",
                    "(-5*a^2*b+a*b^2-4*a)/(a+1)",
                    "5*a^2+4*b-5",
                    "2*a^2+3*b",
                ],
                &[
                    "-2*a^2+2*a+3*b",
                    "(-3*a^2*b^2-b^2+3*a^2)/(a+3)",
                    "-a^2*b+3*a*b^2+5*b",
                    "(4*a*b^2-5*a)/(a+3)",
                ],
                &[
                    "-4*a*b^2+5*a^2*b+3",
                    "-a^2*b^2+a*b-5*a",
                    "-5*b^2-2*a^2",
                    "3*a*b^2+3*b",
                ],
                &[
                    "(-2*a^2*b^2+4*a^2)/(a+1)",
                    "2*a*b^2+3*b^2+a*b",
                    "-5*a^2*b^2+4*a^2*b+2*a^2",
                    "5*b^2+3*a+4",
                ],
            ],
        );
        let b = integers(ctx, &[&[1], &[0], &[0], &[0]]);
        let (inv, solution) = ctx.with_time_budget(std::time::Duration::from_secs(3), |ctx| {
            let inv = inverse(ctx, a);
            let solution = solve(ctx, a, b).and_then(|x| ctx.force(x));
            (inv, solution)
        });
        assert!(
            inv.is_ok() && solution.is_ok(),
            "inverse: {inv:?}; solve: {solution:?}"
        );
        let identity = integers(
            ctx,
            &[&[1, 0, 0, 0], &[0, 1, 0, 0], &[0, 0, 1, 0], &[0, 0, 0, 1]],
        );
        let pole = [
            (parse(ctx, "a"), parse(ctx, "-1")),
            (parse(ctx, "b"), parse(ctx, "2")),
        ];
        let at_pole = |e| {
            ctx.substitute_exact(e, &pole, Default::default())
                .and_then(|value| ctx.force(value))
        };
        for value in [inv.clone()?, solution.clone()?] {
            assert!(matches!(
                at_pole(value).unwrap_err().kind,
                ErrorKind::Undefined { .. }
            ));
        }
        for (x, y) in [("2", "3"), ("0", "2")] {
            let point = [
                (parse(ctx, "a"), parse(ctx, x)),
                (parse(ctx, "b"), parse(ctx, y)),
            ];
            let at = |e| ctx.force(ctx.substitute_exact(e, &point, Default::default())?);
            let concrete = at(a)?;
            assert_eq!(product(ctx, concrete, at(inv.clone()?)?)?, identity);
            assert_eq!(product(ctx, concrete, at(solution.clone()?)?)?, b);
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: specializes random rational-function matrices through size six"]
fn random_rational_function_systems_agree_with_exact_specializations() {
    with_plain_ctx(|ctx| {
        let a = parse(ctx, "a");
        let b = parse(ctx, "b");
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        let mut random = |range: i64| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            (state % range as u64) as i64
        };
        let exact = |n| ctx.integer(Integer::from_i64(n));
        for n in 1..=6 {
            for _ in 0..2 {
                let mut rows = vec![Vec::new(); n];
                let mut rhs = vec![Vec::new(); n];
                let mut eye = vec![vec![exact(0)?; n]; n];
                for row in 0..n {
                    eye[row][row] = exact(1)?;
                    let first = ctx.add(a, exact(1 + random(3))?)?;
                    let second = ctx.add(b, exact(4 + random(3))?)?;
                    for col in 0..n {
                        let u = random(5) - 2;
                        let v = random(5) - 2;
                        let polynomial = ctx.add(ctx.multiply(exact(u)?, a)?, exact(v)?)?;
                        let fraction = ctx.multiply(
                            polynomial,
                            ctx.power(if col % 2 == 0 { first } else { second }, exact(-1)?)?,
                        )?;
                        rows[row].push(if col == row {
                            ctx.add(exact(20)?, fraction)?
                        } else {
                            fraction
                        });
                    }
                    let denom = ctx.multiply(first, second)?;
                    rhs[row]
                        .push(ctx.multiply(exact(random(5) - 2)?, ctx.power(denom, exact(-1)?)?)?);
                }
                let matrix = ctx.matrix(&rows, Default::default())?;
                let right = ctx.matrix(&rhs, Default::default())?;
                let identity = ctx.matrix(&eye, Default::default())?;
                let inverse = inverse(ctx, matrix)?;
                let solution = ctx.force(solve(ctx, matrix, right)?)?;
                // Positive points avoid all source poles. At these points the
                // diagonal outweighs the other coefficients even at size six.
                for _ in 0..3 {
                    let point = [(a, exact(1 + random(4))?), (b, exact(1 + random(4))?)];
                    let at = |e| ctx.force(ctx.substitute_exact(e, &point, Default::default())?);
                    let input = at(matrix)?;
                    assert_eq!(product(ctx, input, at(inverse)?)?, identity);
                    assert_eq!(product(ctx, input, at(solution)?)?, at(right)?);
                }
            }
        }
        Ok(())
    });
}

#[test]
fn callers_set_the_time_limit_for_fraction_systems() {
    use std::{sync::Arc, time::Duration};
    use verin_execution::{EngineMemory, FakeClock};

    // Drive the clock with observed work so the test needs no sleep and
    // does not depend on how quickly a particular machine clears a row.
    struct ClockRecorder(Arc<FakeClock>);
    impl Recorder for ClockRecorder {
        fn record(&self, _: Step) {
            self.0.advance(Duration::from_secs(3));
        }
    }

    let _test = verin_test_support::start();
    for invert in [true, false] {
        let clock = FakeClock::new();
        let run = Run::new(
            Limits {
                time_limit: Some(Duration::from_secs(300)),
                ..Limits::default()
            },
            Clock::Fake(clock.clone()),
            CancelToken::new(),
            EngineMemory::new(),
            1,
        );
        Workspace::new(registry())
            .run(
                Arc::new(Settings {
                    recording: true,
                    ..Settings::default()
                }),
                &run,
                |ctx| -> Result<(), Error> {
                    let a = matrix(ctx, &[&["1/(x+1)"]]);
                    let b = integers(ctx, &[&[2]]);
                    let output =
                        ctx.with_recorder(Arc::new(ClockRecorder(clock.clone())), |ctx| {
                            if invert {
                                inverse(ctx, a)
                            } else {
                                ctx.force(solve(ctx, a, b)?)
                            }
                        })?;
                    assert!(clock.elapsed() > Duration::from_secs(2));
                    let x = parse(ctx, "x");
                    let at_x = ctx.force(ctx.substitute_exact(
                        output,
                        &[(x, parse(ctx, "1"))],
                        Default::default(),
                    )?)?;
                    assert_eq!(at_x, integers(ctx, &[&[if invert { 2 } else { 4 }]]));
                    Ok(())
                },
            )
            .unwrap();
    }
}

#[test]
fn small_univariate_fraction_inverse_is_reduced() {
    with_ctx(|ctx| {
        let a = matrix(ctx, &[&["x/(x+1)", "0"], &["0", "x"]]);
        let inverse = inverse(ctx, a)?;
        let NodeView::Guarded { value, .. } = ctx.view(inverse)? else {
            panic!("inverse lost the source domain");
        };
        assert_eq!(value, matrix(ctx, &[&["(x+1)/x", "0"], &["0", "1/x"]]));
        Ok(())
    });
}
