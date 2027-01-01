//! `root_of`, `all_roots`, `real_roots`.

use crate::engine::*;

use crate::support::*;

#[test]
fn quadratics_fold_to_radicals_in_root_order() {
    with_ctx(|ctx| {
        assert_eq!(all_roots(ctx, "x^2 - 2"), ["-√2", "√2"]);
        assert_eq!(all_roots(ctx, "x^2 + 1"), ["-ⅈ", "ⅈ"]);
        assert_eq!(all_roots(ctx, "x^2 - x - 1"), ["-√5/2 + 1/2", "√5/2 + 1/2"]);
        Ok(())
    });
}

#[test]
fn rational_roots_and_multiplicity() {
    with_ctx(|ctx| {
        assert_eq!(all_roots(ctx, "(x - 1)^2*(2*x + 1)"), ["-1/2", "1", "1"]);
        assert_eq!(all_roots(ctx, "-x^2 + x/2 + 3/2"), ["-1", "3/2"]);
        assert_eq!(all_roots(ctx, "9*x^2 - 12*x + 4"), ["2/3", "2/3"]);
        let real = ctx.real_roots(
            parse(ctx, "2*x^2 - x - 3"),
            parse(ctx, "x"),
            RealRootsOptions::default(),
        )?;
        assert_eq!(real, [parse(ctx, "-1"), parse(ctx, "3/2")]);
        Ok(())
    });
}

#[test]
fn binomials_fold_to_radicals() {
    with_ctx(|ctx| {
        let roots = all_roots(ctx, "x^3 - 2");
        assert_eq!(roots[0], "∛2");
        assert_eq!(roots.len(), 3);
        Ok(())
    });
}

#[test]
fn cubics_stay_root_values() {
    with_ctx(|ctx| {
        let roots = all_roots(ctx, "x^3 - x - 1");
        assert_eq!(roots.len(), 3);
        assert_eq!(roots[0], "root((t ↦ -t + t³ - 1), 0)");
        assert_eq!(roots[2], "root((t ↦ -t + t³ - 1), 2)");
        let x = parse(ctx, "x");
        let p = parse(ctx, "x^3 - x - 1");
        let real = ctx.real_roots(p, x, RealRootsOptions::default())?;
        assert_eq!(real.len(), 1);
        Ok(())
    });
}

fn repeated_irreducible_factor(degree: usize) {
    with_ctx(|ctx| {
        // For an odd degree, the graph of x^degree - x - 1 has only one real zero, which is positive.
        let x = parse(ctx, "x");
        let base = &format!("x^{degree} - x - 1");
        let square = parse(ctx, &format!("({base})^2"));
        let roots = ctx.all_roots(square, x, AllRootsOptions::default())?;
        assert_eq!(roots.len(), 2 * degree);
        for (index, &pair) in roots.as_chunks::<2>().0.iter().enumerate() {
            let root = root_of(ctx, base, index as i64)?;
            assert_eq!(pair, [root, root]);
            assert_eq!(
                ctx.facts(root)?
                    .domain
                    .standard
                    .contains(StandardDomain::REALS),
                index == 0
            );
        }
        assert_eq!(
            ctx.real_roots(square, x, RealRootsOptions::default())?,
            roots[..2]
        );
        Ok(())
    });
}

#[test]
fn one_irreducible_factor_keeps_root_order_and_multiplicity() {
    repeated_irreducible_factor(11);
}

#[test]
#[ignore = "slow: 38 indexed roots"]
fn one_irreducible_factor_of_higher_degree_keeps_root_order_and_multiplicity() {
    repeated_irreducible_factor(19);
}

#[test]
fn reducible_input_picks_the_owning_factor() {
    with_ctx(|ctx| {
        // (x^3 - x - 1)(x - 2): the real roots are 1.32... and 2.
        let factored = root_of(ctx, "(x^3 - x - 1)*(x - 2)", 0)?;
        let direct = root_of(ctx, "x^3 - x - 1", 0)?;
        assert_eq!(factored, direct);
        assert_eq!(text(ctx, root_of(ctx, "(x^3 - x - 1)*(x - 2)", 1)?), "2");
        // Rational coefficients and a negative leading coefficient.
        assert_eq!(root_of(ctx, "-x^3/2 + x/2 + 1/2", 0)?, direct);
        Ok(())
    });
}

#[test]
fn bad_indices_raise() {
    with_ctx(|ctx| {
        let error = root_of(ctx, "x^3 - x - 1", 3).unwrap_err();
        assert!(matches!(error.kind, ErrorKind::InvalidArgument { .. }));
        let error = root_of(ctx, "x^3 - x - 1", -1).unwrap_err();
        assert!(matches!(error.kind, ErrorKind::InvalidArgument { .. }));
        Ok(())
    });
}

#[test]
#[ignore = "slow: enumerates approximately a thousand exact roots"]
fn high_degree_binomial_all_roots() {
    with_ctx(|ctx| {
        let x = parse(ctx, "x");
        for degree in [999, 1001] {
            let p = parse(ctx, &format!("x^{degree} - 2"));
            let roots = ctx.with_time_budget(std::time::Duration::from_secs(3), |ctx| {
                ctx.all_roots(p, x, Default::default())
            })?;
            assert_eq!(roots.len(), degree);
            assert_eq!(roots[0], parse(ctx, &format!("2^(1/{degree})")));
            assert_eq!(
                roots
                    .iter()
                    .copied()
                    .collect::<std::collections::HashSet<_>>()
                    .len(),
                degree
            );
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: checks degree-10000 input without a dense Sturm calculation"]
fn high_degree_binomial_real_roots() {
    with_ctx(|ctx| {
        let x = parse(ctx, "x");
        for (polynomial, expected) in [
            ("x^10007-2", &["2^(1/10007)"][..]),
            ("x^10008-2", &["-2^(1/10008)", "2^(1/10008)"]),
            ("x^10008+2", &[]),
            ("3*x^10007+2", &["-(2/3)^(1/10007)"]),
        ] {
            let p = parse(ctx, polynomial);
            let roots = ctx.with_time_budget(std::time::Duration::from_secs(2), |ctx| {
                ctx.real_roots(p, x, Default::default())
            })?;
            assert_eq!(
                roots,
                expected.iter().map(|e| parse(ctx, e)).collect::<Vec<_>>()
            );
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: checks the indexed root beyond the old factorization ceiling"]
fn indexed_root_of_large_eisenstein_binomial() {
    with_ctx(|ctx| {
        let root = ctx.with_time_budget(std::time::Duration::from_secs(2), |ctx| {
            root_of(ctx, "x^4100-2", 0)
        })?;
        assert_eq!(root, parse(ctx, "-2^(1/4100)"));
        Ok(())
    });
}

#[test]
fn sparse_real_roots_keep_zero_and_repeated_roots_when_recorded() {
    with_ctx(|ctx| {
        let x = parse(ctx, "x");
        for (poly, expected) in [
            ("x^10008-2*x", &["0", "2^(1/10007)"][..]),
            ("(x^10007-2)^2", &["2^(1/10007)", "2^(1/10007)"]),
            ("x^514-4*x^257+4", &["2^(1/257)", "2^(1/257)"]),
        ] {
            let p = parse(ctx, poly);
            let compute = |ctx: &Ctx<'_>| {
                ctx.with_time_budget(std::time::Duration::from_millis(100), |ctx| {
                    ctx.real_roots(p, x, Default::default())
                })
            };
            let expected = expected.iter().map(|e| parse(ctx, e)).collect::<Vec<_>>();
            assert_eq!(compute(ctx)?, expected);
            assert_eq!(verin_checking::record(ctx, compute).0?, expected);
        }
        Ok(())
    });
}

fn repeated_binomial(count: usize) {
    with_ctx(|ctx| {
        let x = parse(ctx, "x");
        let roots = |p: &str| ctx.all_roots(parse(ctx, p), x, Default::default());
        let once = roots("x^3-8")?;
        let repeated = roots(&format!("(x^3-8)^{count}"))?;
        let expected = once
            .into_iter()
            .flat_map(|root| std::iter::repeat_n(root, count));
        assert!(repeated.into_iter().eq(expected));
        Ok(())
    });
}

#[test]
fn repeating_a_small_binomial_keeps_its_root_forms() {
    repeated_binomial(3);
}

#[test]
#[ignore = "slow: a polynomial of degree 66"]
fn repeating_a_small_binomial_often_keeps_its_root_forms() {
    repeated_binomial(22);
}

#[test]
fn sparse_roots_respect_the_list_budget() {
    with_ctx(|ctx| {
        let x = parse(ctx, "x");
        let p = parse(ctx, "x^1000000000*(x-1)");
        for result in [
            ctx.real_roots(p, x, Default::default()),
            ctx.all_roots(p, x, Default::default()),
        ] {
            assert_eq!(result.unwrap_err().kind, ErrorKind::SolutionNotFound);
        }
        Ok(())
    });
}
