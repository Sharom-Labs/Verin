use verin::*;

use crate::support::with_ctx;

#[test]
fn decimal_literals_keep_digits_beyond_binary_float_precision() {
    with_ctx(|ctx| {
        let literal = ctx.exact("-0.1000000000000000000001", ExactOptions::default())?;
        let ratio = ctx.parse(
            "-1000000000000000000001/10000000000000000000000",
            ParseOptions::default(),
        )?;
        assert_eq!(literal, ratio);
        assert_ne!(literal, ctx.exact("-0.1", ExactOptions::default())?);
        Ok(())
    });
}

/// A closed interval for a positive square root must straddle the radicand
/// after squaring its exact endpoints (no floating-point oracle needed).
#[test]
fn guaranteed_square_root_enclosures_hold_at_each_precision() {
    with_ctx(|ctx| {
        for (radicand, bits) in [(2, 6), (3, 12), (11, 28)] {
            let n = Integer::from_i64(radicand);
            let root = ctx.construct_builtin(BuiltinFunction::Sqrt, &[ctx.integer(n.clone())?])?;
            let value = ctx.numeric(
                root,
                NumericOptions {
                    bits: Some(Integer::from_i64(bits)),
                    ..NumericOptions::default()
                },
            )?;
            let interval = ctx.enclosure(value, EnclosureOptions::default())?;
            let NodeView::Call {
                arguments: [lo, hi, ..],
                ..
            } = ctx.view(interval)?
            else {
                panic!("expected an interval")
            };
            let number = |e| {
                Ok::<_, Error>(match ctx.view(e)? {
                    NodeView::Rational(r) => r.clone(),
                    NodeView::Integer(n) => Rational::from_integer(n.clone()),
                    _ => panic!("endpoint is not exact"),
                })
            };
            let (lo, hi) = (number(*lo)?, number(*hi)?);
            let exact = Rational::from_integer(n);
            assert!(lo.signum() > 0);
            assert!(lo.multiply(&lo, ctx.run())? <= exact);
            assert!(hi.multiply(&hi, ctx.run())? >= exact);
            assert!(
                hi.subtract(&lo, ctx.run())?
                    < Rational::new(Integer::ONE, Integer::from_i64(1 << bits), ctx.run())?
            );
        }
        Ok(())
    });
}

#[test]
fn adding_rounded_operands_uses_current_precision_once() {
    with_ctx(|ctx| {
        let value = |literal| {
            ctx.float(
                Value::Expr(ctx.exact(literal, ExactOptions::default())?),
                FloatOptions {
                    bits: Some(Integer::from_i64(6)),
                    ..FloatOptions::default()
                },
            )
        };
        let (a, b) = (value("1.0")?, value("0.125")?);
        let settings = std::sync::Arc::new(Settings {
            precision_bits: 3,
            ..Settings::default()
        });
        ctx.with_settings(settings, |ctx| {
            let one = ctx.float(
                Value::Expr(ctx.integer(Integer::ONE)?),
                FloatOptions::default(),
            )?;
            assert_eq!(ctx.add(a, b)?, one); // ties to an even mantissa
            Ok(())
        })
    });
}

#[test]
fn complex_enclosure_at_low_precision() {
    assert_complex_enclosure(2, 3, 4);
}

#[test]
fn complex_enclosure_at_medium_precision() {
    assert_complex_enclosure(3, 11, 7);
}

#[test]
fn complex_enclosure_at_high_precision() {
    assert_complex_enclosure(11, 7, 11);
}

/// Squaring positive rational bounds supplies an exact oracle, and finer
/// evaluation must fit inside the coarser box in both components.
fn assert_complex_enclosure(a: i64, b: i64, digits: i64) {
    with_ctx(|ctx| {
        let source = ctx.parse(&format!("sqrt({a}) + I*sqrt({b})"), ParseOptions::default())?;
        let enclosure = |digits| {
            ctx.enclosure(
                ctx.numeric(
                    source,
                    NumericOptions {
                        digits: Some(Integer::from_i64(digits)),
                        ..NumericOptions::default()
                    },
                )?,
                EnclosureOptions::default(),
            )
        };
        let coarse = enclosure(digits)?;
        let fine = enclosure(digits + 24)?;
        let real = |e| ctx.complex_interval_real(e, ComplexIntervalRealOptions::default());
        let imaginary =
            |e| ctx.complex_interval_imaginary(e, ComplexIntervalImaginaryOptions::default());
        let endpoints = |interval| -> Result<(Rational, Rational), Error> {
            let NodeView::Call {
                arguments: [lo, hi, ..],
                ..
            } = ctx.view(interval)?
            else {
                panic!("expected a real interval");
            };
            let number = |e| {
                Ok::<_, Error>(match ctx.view(e)? {
                    NodeView::Rational(q) => q.clone(),
                    NodeView::Integer(n) => Rational::from_integer(n.clone()),
                    _ => panic!("expected exact endpoints"),
                })
            };
            Ok((number(*lo)?, number(*hi)?))
        };
        for (radicand, coarse, fine) in [
            (a, real(coarse)?, real(fine)?),
            (b, imaginary(coarse)?, imaginary(fine)?),
        ] {
            let radicand = Rational::from_integer(Integer::from_i64(radicand));
            let (lo, hi) = endpoints(coarse)?;
            let (fine_lo, fine_hi) = endpoints(fine)?;
            assert!(lo.signum() > 0 && lo <= fine_lo && fine_lo <= fine_hi && fine_hi <= hi);
            assert!(fine_lo.multiply(&fine_lo, ctx.run())? <= radicand);
            assert!(fine_hi.multiply(&fine_hi, ctx.run())? >= radicand);
            let unit = Rational::new(
                Integer::ONE,
                Integer::from_i64(10).power(digits as u32 - 1, ctx.run())?,
                ctx.run(),
            )?;
            assert!(hi.subtract(&lo, ctx.run())? < unit);
        }
        Ok(())
    });
}

#[test]
fn reconstructing_an_approximation_rejects_another_values_interval() {
    with_ctx(|ctx| {
        let approximate = |n| {
            let root = ctx
                .construct_builtin(BuiltinFunction::Sqrt, &[ctx.integer(Integer::from_i64(n))?])?;
            ctx.numeric(root, NumericOptions::default())
        };
        let value = approximate(2)?;
        let other = approximate(3)?;
        let replacement = ctx.enclosure(other, EnclosureOptions::default())?;
        let NodeView::Call {
            function,
            arguments: [source, request, _],
        } = ctx.view(value)?
        else {
            panic!("expected a stored approximation");
        };
        let rejected = ctx.construct(function, &[*source, *request, replacement]);
        assert!(matches!(
            rejected,
            Err(Error {
                kind: ErrorKind::InvalidArgument { .. },
                ..
            })
        ));
        Ok(())
    });
}

#[test]
fn numeric_refines_guarded_values_without_accepting_an_unproved_guard() {
    with_ctx(|ctx| {
        // The decimal is below pi, but too close to decide at the
        // starting precision. The other guard is immediately true.
        let pi = ctx.parse("pi", ParseOptions::default())?;
        let near = ctx.exact(
            "3.14159265358979323846264338327950288419716939937510",
            ExactOptions::default(),
        )?;
        let make = |cmp| -> Result<Expr, Error> {
            let three = ctx.integer(Integer::from_i64(3))?;
            let known = ctx.construct_builtin(BuiltinFunction::Less, &[three, pi])?;
            let near = ctx.construct_builtin(cmp, &[near, pi])?;
            ctx.guarded(pi, &[known, near])
        };
        let options = NumericOptions::default();
        let actual = ctx.numeric(make(BuiltinFunction::Less)?, options.clone())?;
        let enclosure = ctx.enclosure(actual, EnclosureOptions::default())?;
        let NodeView::Call {
            arguments: [lo, hi, ..],
            ..
        } = ctx.view(enclosure)?
        else {
            panic!("expected a real interval");
        };
        let exact = |e| match ctx.view(e).unwrap() {
            NodeView::Rational(value) => value.clone(),
            _ => panic!("expected rational endpoints"),
        };
        assert!(exact(near) < exact(*lo) && exact(*lo) <= exact(*hi));
        let rejected = ctx.numeric(make(BuiltinFunction::Greater)?, options);
        assert!(matches!(
            rejected,
            Err(Error {
                kind: ErrorKind::Undefined { .. },
                ..
            })
        ));
        Ok(())
    });
}

#[test]
#[ignore = "slow: check high-precision eigenvalue enclosures against an exact quadratic oracle"]
fn symmetric_matrix_eigenvalues_enclose_the_quadratic_roots() {
    with_ctx(|ctx| {
        let run = ctx.run();
        let x = ctx.symbol("x", SymbolOptions::default())?;
        let zero = ctx.integer(Integer::ZERO)?;
        // Include very large roots, both signs, and two close roots after
        // adding a common large shift. A zero block makes every case singular.
        for (shift, a, b) in [
            (
                Integer::ZERO,
                Integer::ONE.shift_left(257),
                Integer::ONE.shift_left(256),
            ),
            (
                Integer::ONE.shift_left(257),
                Integer::ONE,
                Integer::from_i64(2),
            ),
            (
                Integer::ONE.shift_left(257).negate(),
                Integer::from_i64(2),
                Integer::ONE,
            ),
        ] {
            let off = ctx.integer(b.clone())?;
            let matrix = ctx.matrix(
                &[
                    vec![ctx.integer(shift.add(&a))?, off, zero],
                    vec![off, ctx.integer(shift.subtract(&a))?, zero],
                    vec![zero, zero, zero],
                ],
                MatrixOptions::default(),
            )?;
            let p = ctx.force(ctx.characteristic_polynomial(
                matrix,
                x,
                CharacteristicPolynomialOptions::default(),
            )?)?;
            let roots = ctx.real_roots(p, x, RealRootsOptions::default())?;
            assert_eq!(roots.len(), 3);
            let mut signs = Vec::new();
            let mut saw_zero = false;
            for root in roots {
                if root == zero {
                    assert!(!saw_zero);
                    saw_zero = true;
                    continue;
                }
                let (lo, hi) = eigenvalue_bounds(ctx, root)?;
                let center = Rational::from_integer(shift.clone());
                let (lo, hi) = (lo.subtract(&center, run)?, hi.subtract(&center, run)?);
                let radicand =
                    Rational::from_integer(a.multiply(&a, run)?.add(&b.multiply(&b, run)?));
                assert_eq!(lo.signum(), hi.signum());
                assert_ne!(lo.signum(), 0);
                signs.push(lo.signum());
                let (near, far) = if lo.signum() < 0 {
                    (&hi, &lo)
                } else {
                    (&lo, &hi)
                };
                assert!(
                    near.multiply(near, run)? <= radicand && radicand <= far.multiply(far, run)?
                );
                let width_limit = Rational::new(Integer::ONE, Integer::ONE.shift_left(378), run)?;
                assert!(hi.subtract(&lo, run)? <= width_limit);
            }
            assert!(saw_zero);
            signs.sort_unstable();
            assert_eq!(signs, [-1, 1]);
        }
        Ok(())
    });
}

fn eigenvalue_bounds(ctx: &Ctx<'_>, root: Expr) -> Result<(Rational, Rational), Error> {
    let approx = ctx.numeric(
        root,
        NumericOptions {
            bits: Some(Integer::from_i64(640)),
            ..Default::default()
        },
    )?;
    let enclosure = ctx.enclosure(approx, EnclosureOptions::default())?;
    let NodeView::Call {
        arguments: [lo, hi, ..],
        ..
    } = ctx.view(enclosure)?
    else {
        panic!("expected a real interval");
    };
    let exact = |e| -> Result<Rational, Error> {
        Ok(match ctx.view(e)? {
            NodeView::Rational(q) => q.clone(),
            NodeView::Integer(n) => Rational::from_integer(n.clone()),
            _ => panic!("expected an exact bound"),
        })
    };
    Ok((exact(*lo)?, exact(*hi)?))
}

#[test]
#[ignore = "slow: refine irrational cubic eigenvalues at high precision"]
fn symmetric_matrix_eigenvalues_enclose_the_cubic_roots() {
    with_ctx(|ctx| {
        let run = ctx.run();
        let x = ctx.symbol("x", SymbolOptions::default())?;
        let zero = ctx.integer(Integer::ZERO)?;
        let minus_two = Rational::from_integer(Integer::from_i64(-2));
        for exponent in [0, 41] {
            let scale = Integer::ONE.shift_left(exponent);
            let s = ctx.integer(scale.clone())?;
            let matrix = ctx.matrix(
                &[vec![zero, s, zero], vec![s, zero, s], vec![zero, s, s]],
                MatrixOptions::default(),
            )?;
            let p = ctx.force(ctx.characteristic_polynomial(
                matrix,
                x,
                CharacteristicPolynomialOptions::default(),
            )?)?;
            let roots = ctx.real_roots(p, x, RealRootsOptions::default())?;
            assert_eq!(roots.len(), 3);
            let scale = Rational::from_integer(scale);
            // In units of `scale`, expanding along the first row gives
            // u³ − u² − 2u + 1. The signs at -2, -1, 0, 1, 2 isolate
            // one root in each interval below, exhausting the degree.
            let evaluate = |u: &Rational| -> Result<Rational, Error> {
                let value = u.subtract(&Rational::ONE, run)?.multiply(u, run)?;
                let value = value.add(&minus_two, run)?.multiply(u, run)?;
                Ok(value.add(&Rational::ONE, run)?)
            };
            let width = Rational::new(Integer::ONE, Integer::ONE.shift_left(635), run)?;
            for (root, (left, right)) in roots.into_iter().zip([(-2, -1), (0, 1), (1, 2)]) {
                let (lo, hi) = eigenvalue_bounds(ctx, root)?;
                let (lo, hi) = (lo.divide(&scale, run)?, hi.divide(&scale, run)?);
                let (left, right) = (
                    Rational::from_integer(Integer::from_i64(left)),
                    Rational::from_integer(Integer::from_i64(right)),
                );
                assert!(left < lo && lo < hi && hi < right);
                assert!(hi.subtract(&lo, run)? <= width);
                assert!(evaluate(&lo)?.signum() * evaluate(&hi)?.signum() < 0);
            }
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: refine clustered double eigenvalues from a rational matrix"]
fn clustered_matrix_eigenvalues_keep_their_algebraic_multiplicities() {
    with_ctx(|ctx| {
        let run = ctx.run();
        let x = ctx.symbol("x", SymbolOptions::default())?;
        let unit = Integer::ONE.shift_left(270);
        let epsilon = Rational::new(Integer::ONE, unit.clone(), run)?;
        let center = Rational::ONE.negate();
        let zero = ctx.integer(Integer::ZERO)?;
        let middle = ctx.rational(center.clone())?;
        let above = ctx.rational(center.add(&epsilon, run)?)?;
        let below = ctx.rational(center.subtract(&epsilon, run)?)?;
        let off = ctx.rational(epsilon)?;
        // Two copies of -I + ε [[1,1],[1,-1]], with a singleton -1
        // in between. Each 2x2 block has discriminant 8ε², not zero.
        let matrix = ctx.matrix(
            &[
                vec![above, off, zero, zero, zero],
                vec![off, below, zero, zero, zero],
                vec![zero, zero, middle, zero, zero],
                vec![zero, zero, zero, above, off],
                vec![zero, zero, zero, off, below],
            ],
            MatrixOptions::default(),
        )?;
        let p = ctx.force(ctx.characteristic_polynomial(
            matrix,
            x,
            CharacteristicPolynomialOptions::default(),
        )?)?;
        let roots = ctx.real_roots(p, x, RealRootsOptions::default())?;
        assert_eq!(roots.len(), 5);
        assert_eq!(roots[2], middle);
        let two = Rational::from_integer(Integer::from_i64(2));
        let unit = Rational::from_integer(unit);
        let width = Rational::new(Integer::ONE, Integer::ONE.shift_left(635), run)?;
        for (root, side) in roots.into_iter().zip([-1, -1, 0, 1, 1]) {
            if side == 0 {
                continue;
            }
            let (lo, hi) = eigenvalue_bounds(ctx, root)?;
            assert!(lo < hi && hi.subtract(&lo, run)? <= width);
            let scaled_lo = lo.subtract(&center, run)?.multiply(&unit, run)?;
            let scaled_hi = hi.subtract(&center, run)?.multiply(&unit, run)?;
            assert_eq!(scaled_lo.signum(), side);
            assert_eq!(scaled_hi.signum(), side);
            let (near, far) = if side < 0 {
                (scaled_hi, scaled_lo)
            } else {
                (scaled_lo, scaled_hi)
            };
            assert!(near.multiply(&near, run)? < two && two < far.multiply(&far, run)?);
        }
        Ok(())
    });
}
