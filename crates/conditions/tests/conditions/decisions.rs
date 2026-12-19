//! Public decision contracts, including both directions of a decided claim.
use crate::support::*;
use verin_api::{AssumeOptions, ConditionsOperations, LazyCalls};
use verin_kernel::{BuiltinFunction as F, Truth};

#[test]
fn witnesses_obey_all_guards_and_the_declared_domain() {
    with_ctx(|ctx| {
        let n = member(ctx, "n", "Naturals");
        let zero = int(ctx, 0);
        let positive = relation(ctx, F::Greater, n, zero);
        assert_eq!(ctx.always(positive, Default::default())?, Truth::False);
        assert_eq!(ctx.sometimes(positive, Default::default())?, Truth::True);
        let domain = relation(ctx, F::NotEqual, n, zero);
        let restricted = assume(ctx, positive, domain)?;
        assert_eq!(ctx.always(restricted, Default::default())?, Truth::True);
        assert_eq!(
            ctx.allows(
                quotient(ctx, n)?,
                relation(ctx, F::Equal, n, zero),
                Default::default()
            )?,
            Truth::False
        );
        Ok(())
    });
}

#[test]
fn incompatible_bounds_exclude_points_but_do_not_invent_them() {
    with_ctx(|ctx| {
        let x = member(ctx, "x", "Reals");
        let above = relation(ctx, F::Greater, x, int(ctx, 5));
        let below = relation(ctx, F::LessOrEqual, x, int(ctx, 4));
        let impossible = ctx.construct_builtin(F::And, &[above, below])?;
        assert_eq!(ctx.sometimes(impossible, Default::default())?, Truth::False);
        let value = assume(ctx, x, above)?;
        assert_eq!(ctx.allows(value, below, Default::default())?, Truth::False);
        assert!(is_undefined(assume(ctx, value, below)));
        Ok(())
    });
}

#[test]
fn a_strict_order_cycle_excludes_every_real_point() {
    with_ctx(|ctx| {
        let [x, y, z] = ["x", "y", "z"].map(|name| member(ctx, name, "Reals"));
        let below = relation(ctx, F::Less, x, y);
        let middle = relation(ctx, F::LessOrEqual, y, z);
        let back = relation(ctx, F::LessOrEqual, z, x);
        let impossible = ctx.construct_builtin(F::And, &[below, middle, back])?;
        assert_eq!(ctx.sometimes(impossible, Default::default())?, Truth::False);
        let value = assume(ctx, x, below)?;
        let closing = ctx.construct_builtin(F::And, &[middle, back])?;
        assert_eq!(
            ctx.allows(value, closing, Default::default())?,
            Truth::False
        );
        assert!(is_undefined(assume(ctx, value, closing)));
        assert_eq!(
            ctx.always(relation(ctx, F::Less, x, z), Default::default())?,
            Truth::False
        );
        Ok(())
    });
}

#[test]
fn weak_order_cycles_allow_equality() {
    with_ctx(|ctx| {
        let x = member(ctx, "x", "Reals");
        let y = member(ctx, "y", "Reals");
        let conditions = ctx.construct_builtin(
            F::And,
            &[
                relation(ctx, F::LessOrEqual, x, y),
                relation(ctx, F::LessOrEqual, y, x),
            ],
        )?;
        assert_eq!(ctx.sometimes(conditions, Default::default())?, Truth::True);
        assert_eq!(parts(ctx, assume(ctx, x, conditions)?).0, x);
        Ok(())
    });
}

#[test]
fn refinement_is_local_even_when_an_older_fact_would_enable_a_rewrite() {
    with_ctx(|ctx| {
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        let root = root_of_square(ctx, y)?;
        let earlier = relation(ctx, F::Less, y, int(ctx, 0));
        let constrained = assume(ctx, ctx.add(x, root)?, earlier)?;
        let later = relation(ctx, F::Equal, x, int(ctx, 3));
        let pending = ctx.lazy().assume(
            constrained,
            later,
            AssumeOptions {
                refine: true,
                ..Default::default()
            },
        )?;
        let (value, guards) = parts(ctx, ctx.force(pending)?);
        assert_eq!(value, ctx.add(int(ctx, 3), root)?);
        assert!(guards.contains(&earlier) && guards.contains(&later));
        assert_eq!(root_of_square(ctx, y)?, root);
        Ok(())
    });
}

// The domain is finite. Independent integer enumeration checks universal
// answers *and* every existential/counterexample claim, not just true ones.
#[test]
#[ignore = "slow: exhaustive integer-domain property"]
fn decisions_agree_with_complete_sampling_on_guarded_integer_domains() {
    with_ctx(|ctx| {
        let x = member(ctx, "x", "Integers");
        let mut witnessed = [false; 2];
        for lo in -3..=0 {
            for hi in 0..=3 {
                let domain = ctx.construct_builtin(
                    F::And,
                    &[
                        relation(ctx, F::GreaterOrEqual, x, int(ctx, lo)),
                        relation(ctx, F::LessOrEqual, x, int(ctx, hi)),
                    ],
                )?;
                for a in -2..=2 {
                    let affine = ctx.add(ctx.multiply(int(ctx, a), x)?, int(ctx, 1))?;
                    for b in -3..=3 {
                        // Compare two presentations, including a nonconstant
                        // right-hand side. Samples use independent arithmetic.
                        for slope in [0, 1] {
                            let rhs = if slope == 0 {
                                int(ctx, b)
                            } else {
                                ctx.add(x, int(ctx, b))?
                            };
                            let test = assume(ctx, relation(ctx, F::Greater, affine, rhs), domain)?;
                            let samples = (lo..=hi).map(|n| a * n + 1 > slope * n + b);
                            for (i, (answer, expected)) in [
                                (
                                    ctx.always(test, Default::default())?,
                                    samples.clone().all(|v| v),
                                ),
                                (
                                    ctx.sometimes(test, Default::default())?,
                                    samples.clone().any(|v| v),
                                ),
                            ]
                            .into_iter()
                            .enumerate()
                            {
                                if answer != Truth::Unknown {
                                    witnessed[i] = true;
                                    assert_eq!(
                                        answer == Truth::True,
                                        expected,
                                        "{lo}..={hi}, {a}x + 1 > {slope}x + {b}"
                                    );
                                }
                            }
                        }
                    }
                }
            }
        }
        assert!(witnessed.into_iter().all(|v| v));
        Ok(())
    });
}

#[test]
#[ignore = "slow: all pairs of shared subexpressions and scoped replacements"]
fn assumptions_never_change_an_unrelated_target() {
    with_ctx(|ctx| {
        let symbols: Vec<_> = (0..8).map(|i| symbol(ctx, &format!("x{i}"))).collect();
        for &x in &symbols {
            for &y in &symbols {
                if x == y {
                    continue;
                }
                let root = root_of_square(ctx, y)?;
                for k in -3..=3 {
                    let c = relation(ctx, F::Equal, x, int(ctx, k));
                    let value = ctx.add(x, root)?;
                    let restricted = ctx.assume(
                        value,
                        c,
                        AssumeOptions {
                            refine: true,
                            ..Default::default()
                        },
                    )?;
                    assert_eq!(
                        parts(ctx, restricted),
                        (ctx.add(int(ctx, k), root)?, vec![c])
                    );
                    assert_eq!(ctx.add(x, root_of_square(ctx, y)?)?, value);
                    assert_eq!(ctx.always(c, Default::default())?, Truth::False);
                }
            }
        }
        Ok(())
    });
}

#[test]
fn affine_bounds_can_prove_implications_across_different_forms() {
    with_ctx(|ctx| {
        let x = member(ctx, "x", "Reals");
        // 3 - 2x < -97 implies x > 50, hence 3x - 2 > 148.
        let premise = relation(
            ctx,
            F::Less,
            ctx.add(int(ctx, 3), ctx.multiply(int(ctx, -2), x)?)?,
            int(ctx, -97),
        );
        let conclusion = relation(
            ctx,
            F::Greater,
            ctx.add(ctx.multiply(int(ctx, 3), x)?, int(ctx, -2))?,
            int(ctx, 148),
        );
        let claim = ctx.construct_builtin(F::Implies, &[premise, conclusion])?;
        assert_eq!(ctx.always(claim, Default::default())?, Truth::True);
        assert_eq!(ctx.always(premise, Default::default())?, Truth::False);
        Ok(())
    });
}

#[test]
fn a_narrow_affine_region_has_a_checked_interior_witness() {
    with_ctx(|ctx| {
        let x = member(ctx, "x", "Reals");
        let y = ctx.add(ctx.multiply(int(ctx, 5), x)?, int(ctx, 1))?;
        let a = relation(ctx, F::Greater, y, int(ctx, 251));
        let b = relation(ctx, F::Less, y, int(ctx, 252));
        let test = ctx.construct_builtin(F::And, &[a, b])?;
        assert_eq!(ctx.sometimes(test, Default::default())?, Truth::True);
        let irrational = relation(ctx, F::Equal, ctx.power(x, int(ctx, 2))?, int(ctx, 2));
        assert_eq!(
            ctx.sometimes(irrational, Default::default())?,
            Truth::Unknown
        );
        Ok(())
    });
}

fn in_interval(
    ctx: &verin_kernel::Ctx<'_>,
    name: &str,
    lo: i64,
    hi: i64,
    open: bool,
) -> verin_kernel::Expr {
    use verin_kernel::SymbolOptions;
    let flag = ctx
        .construct_builtin(if open { F::True } else { F::False }, &[])
        .unwrap();
    let domain = ctx
        .construct(
            ctx.registry().function("Interval").unwrap(),
            &[int(ctx, lo), int(ctx, hi), flag, flag],
        )
        .unwrap();
    ctx.symbol(
        name,
        SymbolOptions {
            domain: Some(domain),
            ..Default::default()
        },
    )
    .unwrap()
}

#[test]
fn a_box_bounds_products_powers_and_sums_in_several_symbols() {
    with_ctx(|ctx| {
        let x = in_interval(ctx, "x", -3, 2, true);
        let y = in_interval(ctx, "y", 2, 4, false);
        let z = in_interval(ctx, "z", 1, 2, false);
        let e = ctx.add(ctx.multiply(ctx.power(x, int(ctx, 2))?, y)?, z)?;
        // The worst endpoint x = -3 is omitted, but the lower 1 is attained.
        let upper = relation(ctx, F::Less, e, int(ctx, 38));
        let lower = relation(ctx, F::Less, e, int(ctx, 1));
        assert_eq!(ctx.always(upper, Default::default())?, Truth::True);
        assert_eq!(ctx.sometimes(lower, Default::default())?, Truth::False);
        let edge = relation(ctx, F::Equal, e, int(ctx, 1));
        assert_eq!(ctx.sometimes(edge, Default::default())?, Truth::True);
        Ok(())
    });
}

#[test]
fn signed_unbounded_factors_can_have_a_strict_finite_bound() {
    with_ctx(|ctx| {
        let x = member(ctx, "x", "Reals");
        let y = member(ctx, "y", "Reals");
        let guard = ctx.construct_builtin(
            F::And,
            &[
                relation(ctx, F::Less, x, int(ctx, -2)),
                relation(ctx, F::GreaterOrEqual, y, int(ctx, 3)),
            ],
        )?;
        let product = ctx.multiply(x, y)?;
        let claim = relation(ctx, F::Less, product, int(ctx, -6));
        let guarded = assume(ctx, claim, guard)?;
        assert_eq!(ctx.always(guarded, Default::default())?, Truth::True);
        let v = assume(ctx, product, guard)?;
        assert_eq!(
            ctx.allows(
                v,
                relation(ctx, F::Equal, product, int(ctx, -6)),
                Default::default()
            )?,
            Truth::False
        );
        Ok(())
    });
}

#[test]
#[ignore = "slow: exhaustively checks a family of integer boxes"]
fn box_decisions_agree_with_independent_point_enumeration() {
    with_ctx(|ctx| {
        let mut decided = [false; 4];
        for lo in [-3, -1, 1] {
            for hi in [2, 3] {
                let x = in_interval(ctx, &format!("x{lo}_{hi}"), lo, hi, false);
                let y = in_interval(ctx, "y", -2, 1, false);
                let z = in_interval(ctx, "z", 1, 2, false);
                // Finite integer grids make witness claims checkable too.
                let integers = set(ctx, "Integers");
                let guard = ctx.construct_builtin(
                    F::And,
                    &[x, y, z].map(|s| relation(ctx, F::Element, s, integers)),
                )?;
                for n in [1, 2, 3] {
                    let formula = ctx.add(ctx.multiply(ctx.power(x, int(ctx, n))?, y)?, z)?;
                    for cut in [-60, -4, 0, 2, 7, 30] {
                        let query =
                            assume(ctx, relation(ctx, F::Less, formula, int(ctx, cut)), guard)?;
                        let samples = (lo..=hi).flat_map(|i| {
                            (-2..=1).flat_map(move |j| {
                                (1..=2).map(move |k| i.pow(n as u32) * j + k < cut)
                            })
                        });
                        let checks = [
                            (
                                ctx.always(query, Default::default())?,
                                samples.clone().all(|v| v),
                            ),
                            (
                                ctx.sometimes(query, Default::default())?,
                                samples.clone().any(|v| v),
                            ),
                        ];
                        for (i, (got, exact)) in checks.into_iter().enumerate() {
                            if matches!(got, Truth::True | Truth::False) {
                                decided[2 * i + usize::from(got == Truth::True)] = true;
                                assert_eq!(
                                    got == Truth::True,
                                    exact,
                                    "[{lo},{hi}], n={n}, cut={cut}"
                                );
                            }
                        }
                    }
                }
            }
        }
        assert!(decided.into_iter().all(|v| v));
        Ok(())
    });
}

#[test]
fn four_distinct_open_intervals_can_supply_a_joint_witness() {
    with_ctx(|ctx| {
        let x = in_interval(ctx, "x", 10, 11, true);
        let y = in_interval(ctx, "y", 20, 21, true);
        let z = in_interval(ctx, "z", 30, 31, true);
        let w = in_interval(ctx, "w", 40, 41, true);
        let e = ctx.add(ctx.add(x, y)?, ctx.add(z, w)?)?;
        let midpoint = relation(ctx, F::Equal, e, int(ctx, 102));
        assert_eq!(ctx.sometimes(midpoint, Default::default())?, Truth::True);
        let open_edge = relation(ctx, F::Equal, e, int(ctx, 104));
        assert_eq!(ctx.sometimes(open_edge, Default::default())?, Truth::False);
        Ok(())
    });
}
