//! Generate proper fractions by clearing denominators from prescribed
//! principal parts. This uses global polynomial products, not Taylor jets
//! or another call to the decomposition under test.

use std::collections::BTreeMap;

use verin_api::*;
use verin_kernel::{
    BuiltinFunction as B, Ctx, Error, ErrorKind, Expr, Integer, NodeView, Rational,
};

use crate::support::with_checked_ctx;

struct Affine(Integer, Integer, u32);
struct Pole {
    factors: Vec<Affine>,
    parts: Vec<(u32, Rational)>,
}

type Parts = BTreeMap<(Rational, u32), Rational>;

fn int(n: i64) -> Integer {
    Integer::from_i64(n)
}

fn rat(n: i64) -> Rational {
    Rational::from_integer(int(n))
}

fn factor(a: i64, b: i64, order: u32) -> Affine {
    Affine(int(a), int(b), order)
}

fn root(ctx: &Ctx<'_>, a: &Affine) -> Result<Rational, Error> {
    Ok(Rational::new(a.1.negate(), a.0.clone(), ctx.run())?)
}

fn fraction(ctx: &Ctx<'_>, x: Expr, poles: &[Pole]) -> Result<(Expr, Parts), Error> {
    let run = ctx.run();
    let mut numerator = Vec::new();
    let mut expected = Parts::new();
    for (i, pole) in poles.iter().enumerate() {
        for (order, coefficient) in &pole.parts {
            expected.insert((root(ctx, &pole.factors[0])?, *order), coefficient.clone());
            let mut product = vec![coefficient.clone()];
            let mut remove = *order;
            for (j, other) in poles.iter().enumerate() {
                for Affine(a, b, n) in &other.factors {
                    let (a, b) = (
                        Rational::from_integer(a.clone()),
                        Rational::from_integer(b.clone()),
                    );
                    for _ in 0..*n {
                        if i == j && remove > 0 {
                            // L(x)/(x-r) is the slope of this removed factor.
                            for c in &mut product {
                                *c = c.multiply(&a, run)?;
                            }
                            remove -= 1;
                        } else {
                            let mut next = vec![Rational::ZERO; product.len() + 1];
                            for (k, c) in product.iter().enumerate() {
                                next[k] = next[k].add(&b.multiply(c, run)?, run)?;
                                next[k + 1] = next[k + 1].add(&a.multiply(c, run)?, run)?;
                            }
                            product = next;
                        }
                    }
                }
            }
            assert_eq!(remove, 0, "fixture requests a nonexistent pole order");
            numerator.resize(numerator.len().max(product.len()), Rational::ZERO);
            for (a, b) in numerator.iter_mut().zip(product) {
                *a = a.add(&b, run)?;
            }
        }
    }
    let mut input = ctx.integer(Integer::ZERO)?;
    for (degree, coefficient) in numerator.into_iter().enumerate() {
        let power = ctx.power(x, ctx.integer(Integer::from_u64(degree as u64))?)?;
        input = ctx.add(input, ctx.multiply(ctx.rational(coefficient)?, power)?)?;
    }
    for pole in poles {
        for Affine(a, b, order) in &pole.factors {
            let affine = ctx.add(
                ctx.multiply(ctx.integer(a.clone())?, x)?,
                ctx.integer(b.clone())?,
            )?;
            let power = ctx.power(affine, ctx.integer(int(-i64::from(*order)))?)?;
            input = ctx.multiply(input, power)?;
        }
    }
    Ok((input, expected))
}

fn exact(ctx: &Ctx<'_>, e: Expr) -> Result<Rational, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Integer(n) => Rational::from_integer(n.clone()),
        NodeView::Rational(q) => q.clone(),
        _ => panic!(
            "expected a rational number: {}",
            crate::support::text(ctx, e)
        ),
    })
}

fn arguments(ctx: &Ctx<'_>, e: Expr, op: B) -> Result<Vec<Expr>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if function == op.id() => arguments.to_vec(),
        _ => vec![e],
    })
}

/// Read a sum of principal parts as coefficient data, not a preferred
/// spelling: accept nonmonic bases and combine duplicated powers.
fn principal_parts(ctx: &Ctx<'_>, x: Expr, value: Expr) -> Result<Parts, Error> {
    let mut parts = Parts::new();
    let run = ctx.run();
    let at = |base, n| {
        let point = ctx.integer(int(n))?;
        exact(ctx, verin_rewriting::substitute(ctx, base, &[(x, point)])?)
    };
    for term in arguments(ctx, value, B::Add)? {
        let mut coefficient = Rational::ONE;
        let mut pole = None;
        for factor in arguments(ctx, term, B::Multiply)? {
            if let NodeView::Call {
                function,
                arguments: [base, power],
            } = ctx.view(factor)?
                && function == B::Power.id()
            {
                let NodeView::Integer(exponent) = ctx.view(*power)? else {
                    panic!("nonintegral pole order");
                };
                let order = u32::try_from(-exponent.to_i64().unwrap()).unwrap();
                assert!(order > 0 && pole.is_none());
                let intercept = at(*base, 0)?;
                let slope = at(*base, 1)?.subtract(&intercept, run)?;
                // Confirm the returned base really is affine, rather than
                // trusting two evaluation points to identify it.
                let affine = ctx.add(
                    ctx.multiply(ctx.rational(slope.clone())?, x)?,
                    ctx.rational(intercept.clone())?,
                )?;
                assert_eq!(*base, affine);
                pole = Some((intercept.negate().divide(&slope, run)?, order));
                coefficient = coefficient.divide(&slope.power(i64::from(order), run)?, run)?;
            } else {
                coefficient = coefficient.multiply(&exact(ctx, factor)?, run)?;
            }
        }
        let entry = parts
            .entry(pole.expect("expected a proper fraction term"))
            .or_insert(Rational::ZERO);
        *entry = entry.add(&coefficient, run)?;
    }
    parts.retain(|_, coefficient| !coefficient.is_zero());
    Ok(parts)
}

fn check(ctx: &Ctx<'_>, poles: &[Pole]) -> Result<(), Error> {
    let x = crate::support::parse(ctx, "x");
    let (input, expected) = fraction(ctx, x, poles)?;
    let result = ctx.force(ctx.apart(input, x, ApartOptions::default())?)?;
    let value = match ctx.view(result)? {
        NodeView::Guarded { value, .. } => value,
        _ => result,
    };
    assert_eq!(principal_parts(ctx, x, value)?, expected);
    let at = |expr, point| verin_rewriting::substitute(ctx, expr, &[(x, point)]);
    for pole in poles {
        let point = ctx.rational(root(ctx, &pole.factors[0])?)?;
        assert!(
            matches!(
                at(result, point),
                Err(Error {
                    kind: ErrorKind::Undefined { .. },
                    ..
                })
            ),
            "lost a domain exclusion at {}",
            crate::support::text(ctx, point)
        );
    }
    let point = ctx.integer(int(3))?;
    assert_eq!(
        exact(ctx, at(result, point)?)?,
        exact(ctx, at(input, point)?)?
    );
    Ok(())
}

#[test]
fn repeated_poles_recover_sparse_principal_parts_after_cancellation() {
    with_checked_ctx(|ctx| {
        check(
            ctx,
            &[
                Pole {
                    factors: vec![factor(2, -1, 2), factor(-4, 2, 1)],
                    parts: vec![(2, rat(5)), (1, rat(-1))],
                },
                Pole {
                    factors: vec![factor(3, 2, 3)],
                    parts: vec![(3, rat(2)), (1, rat(-7))],
                },
                Pole {
                    factors: vec![factor(1, -4, 3)],
                    parts: vec![],
                },
                Pole {
                    factors: vec![factor(1, 0, 1)],
                    parts: vec![(1, rat(3))],
                },
            ],
        )
    })
}

#[test]
#[ignore = "slow: dense exact witness for clustered, high-order rational poles"]
fn clustered_repeated_poles_recover_large_laurent_coefficients() {
    with_checked_ctx(|ctx| {
        let s = Integer::ONE.shift_left(171);
        let huge = Rational::from_integer(Integer::ONE.shift_left(310).add(&int(7)));
        check(
            ctx,
            &[
                Pole {
                    factors: vec![Affine(s.clone(), s.add(&int(1)).negate(), 8)],
                    parts: vec![(8, huge), (5, rat(-2)), (1, rat(1))],
                },
                Pole {
                    factors: vec![Affine(s.clone(), s.add(&int(2)).negate(), 4)],
                    parts: vec![(4, rat(3)), (2, rat(-1))],
                },
                Pole {
                    factors: vec![factor(3, 2, 4)],
                    parts: vec![(3, rat(7)), (1, rat(-9))],
                },
                Pole {
                    factors: vec![factor(1, 6, 2)],
                    parts: vec![],
                },
            ],
        )
    })
}
