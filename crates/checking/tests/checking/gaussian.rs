//! The real-only shortcuts agree with their independent complex-coordinate
//! paths. A native proposal cannot authorize a different principal branch.

use cedar_arithmetic::{Integer, Rational};
use cedar_checking::core::gaussian::{Gaussian, PowerResult};
use cedar_execution::Run;

fn rational(n: i64, d: i64, run: &Run) -> Rational {
    Rational::new(Integer::from_i64(n), Integer::from_i64(d), run).unwrap()
}

#[test]
fn real_shortcuts_agree_with_complex_arithmetic() {
    let test = cedar_test_support::start();
    let run = Run::unlimited();
    for n in -3..=3 {
        for m in [-7, -1, 1, 7] {
            let (a, b) = (rational(n, 5, &run), rational(m, 3, &run));
            let (x, y) = (Gaussian::real(a.clone()), Gaussian::real(b.clone()));
            let (xi, yi) = (
                Gaussian {
                    real: Rational::ZERO,
                    imaginary: a,
                },
                Gaussian {
                    real: Rational::ZERO,
                    imaginary: b,
                },
            );
            assert_eq!(
                x.add(&y, &run).unwrap().real,
                xi.add(&yi, &run).unwrap().imaginary
            );
            assert_eq!(
                x.multiply(&y, &run).unwrap(),
                xi.multiply(&yi, &run).unwrap().negate()
            );
            assert_eq!(x.divide(&y, &run).unwrap(), xi.divide(&yi, &run).unwrap());
        }
    }
    test.finish();
}

#[test]
fn a_root_proposal_must_have_the_exact_magnitude_and_the_principal_sign() {
    let test = cedar_test_support::start();
    let run = Run::unlimited();
    for (n, d) in [(1, 3), (3, 2), (4, 5)] {
        let r = rational(n, d, &run);
        let square = rational(n * n, d * d, &run);
        for (base, expected) in [
            (Gaussian::real(square.clone()), Gaussian::real(r.clone())),
            (
                Gaussian::real(square.negate()),
                Gaussian {
                    real: Rational::ZERO,
                    imaginary: r.clone(),
                },
            ),
        ] {
            assert_eq!(
                base.power_with_root(1, 2, Some(r.clone()), &run).unwrap(),
                PowerResult::Value(expected)
            );
            for bad in [r.negate(), rational(n + 1, d, &run), Rational::ZERO] {
                assert_eq!(
                    base.power_with_root(1, 2, Some(bad), &run).unwrap(),
                    PowerResult::NotExact
                );
            }
        }
    }
    assert_eq!(
        Gaussian::from_i64(-8)
            .power_with_root(1, 3, Some(rational(2, 1, &run)), &run)
            .unwrap(),
        PowerResult::NotExact
    );
    test.finish();
}

#[test]
fn native_exact_real_powers_agree_with_the_core() {
    crate::support::with_ctx(|ctx| {
        for numerator in 1_i64..=4 {
            for denominator in 1_i64..=3 {
                let root = rational(numerator, denominator, ctx.run());
                for degree in [2_u32, 3, 5] {
                    let base = rational(numerator.pow(degree), denominator.pow(degree), ctx.run());
                    let exact = Gaussian::real(base.clone());
                    let base = ctx.rational(base)?;
                    for p in [-1, 1] {
                        let PowerResult::Value(checked) = exact.power_with_root(
                            p,
                            i64::from(degree),
                            Some(root.clone()),
                            ctx.run(),
                        )?
                        else {
                            panic!("exact root proposal was declined");
                        };
                        assert!(checked.is_real());
                        let exponent = crate::support::fraction(ctx, p, i64::from(degree));
                        assert_eq!(ctx.power(base, exponent)?, ctx.rational(checked.real)?);
                    }
                }
            }
        }
        Ok(())
    });
}
