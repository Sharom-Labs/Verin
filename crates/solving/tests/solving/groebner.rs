//! Polynomial systems through lexicographic Gröbner bases.
use crate::support::*;

#[test]
fn a_triangular_system_with_rational_roots() {
    assert_eq!(
        solved("a^2 - 1 = 0 ∧ b - a - 2 = 0", "a, b"),
        "FiniteSet((-1, 1), (1, 3))"
    );
}

#[test]
#[ignore = "slow: a lexicographic basis, then four root values substituted into the shape"]
fn a_system_in_shape_position_gives_root_values() {
    assert_eq!(
        solved("x^2 + y^2 - 4 = 0 ∧ x*y - 1 = 0", "x, y"),
        "FiniteSet((root((t ↦ -4·t² + t⁴ + 1), 1), root((t ↦ -4·t² + t⁴ + 1), 0)), (root((t ↦ -4·t² + t⁴ + 1), 0), root((t ↦ -4·t² + t⁴ + 1), 1)), (root((t ↦ -4·t² + t⁴ + 1), 3), root((t ↦ -4·t² + t⁴ + 1), 2)), (root((t ↦ -4·t² + t⁴ + 1), 2), root((t ↦ -4·t² + t⁴ + 1), 3)))"
    );
}

#[test]
fn high_degree_shape_coordinates_share_the_projection_root() {
    use crate::engine::*;
    with_ctx(|ctx| {
        let result = solve_with(ctx, "x = y^2 ∧ y^5 - y - 1 = 0", "x, y", "groebner")?;
        assert!(ctx.is_complete(result, IsCompleteOptions::default())?);
        let set = ctx.force(ctx.solution_set(result, SolutionSetOptions::default())?)?;
        let NodeView::Call {
            function,
            arguments,
        } = ctx.view(set)?
        else {
            panic!("expected a finite set, got {}", text(ctx, set));
        };
        assert_eq!(Some(function), ctx.registry().function("FiniteSet"));
        assert_eq!(arguments.len(), 5);
        for &element in arguments {
            let NodeView::Call {
                arguments: &[x, y], ..
            } = ctx.view(element)?
            else {
                panic!("expected a coordinate pair, got {}", text(ctx, element));
            };
            assert_eq!(x, ctx.power(y, ctx.integer(Integer::from_i64(2))?)?);
        }
        Ok(())
    });
}

#[test]
fn an_inconsistent_system_has_no_solution() {
    assert_eq!(solved("x*y - 1 = 0 ∧ x = 0", "x, y"), "FiniteSet()");
}

#[test]
#[ignore = "slow: six-variable certified basis and complete solution lifting"]
fn dense_equations_with_hidden_linear_relations_give_complete_solutions() {
    use crate::engine::*;
    with_ctx(|ctx| {
        let quadratic = "(a^2+b^2+c^2+d^2+e^2+t^2-6*t)";
        // Subtracting the first equation gives a=b=c=d=t and a^2=a.
        // Substitution into the first gives e^2=t.
        let system = [format!("{quadratic}=0"), format!("{quadratic}-a^2+a=0")]
            .into_iter()
            .chain(["a", "b", "c", "d"].map(|x| format!("{quadratic}+{x}-t=0")))
            .collect::<Vec<_>>()
            .join(" ∧ ");
        let result = solve_with(ctx, &system, "a,b,c,d,e,t", "groebner")?;
        assert!(ctx.is_complete(result, IsCompleteOptions::default())?);
        assert_eq!(
            ctx.solution_set(result, SolutionSetOptions::default())?,
            parse(ctx, "FiniteSet((0,0,0,0,0,0),(1,1,1,1,-1,1),(1,1,1,1,1,1))"),
        );
        Ok(())
    });
}

#[test]
fn a_positive_dimensional_system_is_unsolved() {
    assert_eq!(
        solved("x^2 - y^2 = 0 ∧ x^3 - x*y^2 = 0", "x, y"),
        "solve((-y² + x² = 0, -x·y² + x³ = 0), (x, y))"
    );
}

#[test]
#[ignore = "slow: a lexicographic basis, then each root solved again"]
fn rational_roots_are_solved_again_below() {
    let answer = with_ctx(|ctx| {
        let result = solve_with(ctx, "x^2 - y = 0 ∧ y^2 - 1 = 0", "x, y", "groebner")?;
        Ok(cases_text(ctx, result))
    });
    assert_eq!(answer, "FiniteSet((-ⅈ, -1), (ⅈ, -1), (-1, 1), (1, 1))");
}

#[test]
#[ignore = "slow: each root of the eliminated equation solved again"]
fn elimination_by_substitution_finds_the_same_solutions() {
    assert_eq!(
        solved("x^2 - y = 0 ∧ y^2 - 1 = 0", "x, y"),
        "FiniteSet((-1, 1), (1, 1), (-ⅈ, -1), (ⅈ, -1))"
    );
}

#[test]
#[ignore = "slow: two independent exact eliminations with irrational lifts"]
fn resultant_lifts_irrational_coordinates_without_a_pole() {
    let input = "x^2 + y^2 = 4 ∧ x*y = 1";
    with_ctx(|ctx| {
        let expected = solve_with(ctx, input, "x, y", "groebner")?;
        assert_eq!(solve_with(ctx, input, "x, y", "resultant")?, expected);
        Ok(())
    });
}

#[test]
#[ignore = "slow: exact lexicographic basis and algebraic fibre solving"]
fn a_quadratic_fibre_over_an_irrational_root_keeps_exactly_the_real_solutions() {
    use crate::engine::*;
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals"), ("y", "Reals")]);
        let result = solve_with(ctx, "x^2 = y ∧ y^2 = 2", "x, y", "groebner")?;
        assert!(
            ctx.is_complete(result, IsCompleteOptions::default())?,
            "{}",
            cases_text(ctx, result)
        );
        let actual = ctx.solution_set(result, Default::default())?;
        assert_eq!(
            actual,
            parse(ctx, "FiniteSet((-2^(1/4), sqrt(2)), (2^(1/4), sqrt(2)))"),
            "{}",
            text(ctx, actual)
        );
        Ok(())
    });
}

#[test]
#[ignore = "slow: a lexicographic basis with two nested algebraic fibres"]
fn successive_irrational_fibres_keep_the_right_real_branches() {
    use crate::engine::*;
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals"), ("y", "Reals"), ("z", "Reals")]);
        let result = solve_with(ctx, "x^2 = y ∧ y^2 = z ∧ z^2 = 2", "x, y, z", "groebner")?;
        assert!(
            ctx.is_complete(result, IsCompleteOptions::default())?,
            "{}",
            cases_text(ctx, result)
        );
        let actual = ctx.solution_set(result, Default::default())?;
        assert_eq!(
            actual,
            parse(
                ctx,
                "FiniteSet((-2^(1/8), 2^(1/4), sqrt(2)), (2^(1/8), 2^(1/4), sqrt(2)))"
            ),
            "{}",
            text(ctx, actual)
        );
        Ok(())
    });
}

#[test]
fn a_nonzero_residual_excludes_the_vanishing_pivot_fibre() {
    use crate::engine::*;
    with_ctx(|ctx| {
        let result = solve_with(ctx, "(t^2 - 1)*y = 3", "t, y", "auto")?;
        assert!(ctx.is_complete(result, IsCompleteOptions::default())?);
        let actual = ctx.solution_set(result, Default::default())?;
        let expected = parse(ctx, "ImageSet((t, 3/(t^2 - 1)), t, where=t^2 - 1 != 0)");
        assert_eq!(actual, expected, "{}", text(ctx, actual));
        assert_eq!(parse(ctx, &text(ctx, actual)), actual);
        Ok(())
    });
}

#[test]
#[ignore = "slow: exact solution and coordinate verification of a four-variable system"]
fn linear_lifting_does_not_require_a_new_minimal_polynomial() {
    use crate::engine::*;
    use std::{sync::Arc, time::Duration};

    // The three lower coordinates have degree-six root representations.
    // Composing them as independent generators used to take over half an
    // hour, even though the eliminated coordinate is just their linear sum.
    let workspace = Workspace::new(registry());
    let run = Run::unlimited().within(Duration::from_secs(5));
    workspace
        .run(
            Arc::new(Settings::default()),
            &run,
            |ctx| -> Result<(), Error> {
                let result = solve_with(
                    ctx,
                    "a + 2*b + 2*c + 2*d = 1 ∧ 2*(b^2 + c^2 + d^2) + a^2 = a \
                 ∧ 2*(c*d + b*c + a*b) = b ∧ 2*(b*d + a*c) + b^2 = c",
                    "a, b, c, d",
                    "auto",
                )?;
                assert!(ctx.is_complete(result, IsCompleteOptions::default())?);
                let set = ctx.force(ctx.solution_set(result, SolutionSetOptions::default())?)?;
                let NodeView::Call {
                    function,
                    arguments,
                } = ctx.view(set)?
                else {
                    panic!("expected the finite solution set, got {}", text(ctx, set));
                };
                assert_eq!(Some(function), ctx.registry().function("FiniteSet"));
                assert_eq!(arguments.len(), 8);
                for &tuple in arguments {
                    let NodeView::Call {
                        arguments: [a, b, c, d],
                        ..
                    } = ctx.view(tuple)?
                    else {
                        panic!("expected four coordinates, got {}", text(ctx, tuple));
                    };
                    let form = parse(ctx, "1 - 2*b - 2*c - 2*d");
                    let at = [("b", b), ("c", c), ("d", d)]
                        .map(|(name, &value)| (parse(ctx, name), value));
                    assert_eq!(
                        ctx.force(ctx.substitute(form, &at, SubstituteOptions::default())?)?,
                        *a
                    );
                }
                Ok(())
            },
        )
        .unwrap();
}

#[test]
#[ignore = "slow: two systems with exact algebraic fibres"]
fn exact_algebraic_fibres_complete_coupled_polynomial_systems() {
    use crate::engine::*;
    for (variables, forms, count) in [
        ("x, y", vec!["x^2-2*y^2", "y^2-y+1"], 4),
        ("x, y, z", vec!["x^2+y+z-1", "x+y^2+z-1", "x+y+z^2-1"], 5),
    ] {
        with_ctx(|ctx| {
            let system = forms
                .iter()
                .map(|f| format!("{f}=0"))
                .collect::<Vec<_>>()
                .join(" ∧ ");
            let result = solve_with(ctx, &system, variables, "auto")?;
            assert!(
                ctx.is_complete(result, Default::default())?,
                "{}",
                cases_text(ctx, result)
            );
            let set = ctx.force(ctx.solution_set(result, Default::default())?)?;
            let NodeView::Call {
                function,
                arguments: members,
            } = ctx.view(set)?
            else {
                panic!("expected a finite set, got {}", text(ctx, set));
            };
            assert_eq!(Some(function), ctx.registry().function("FiniteSet"));
            assert_eq!(members.len(), count);
            Ok(())
        });
    }
}

#[test]
fn a_family_restricted_to_one_point_is_not_called_infinite() {
    use crate::engine::*;
    with_ctx(|ctx| {
        let free = solve_with(ctx, "x*y = 1", "x, y", "auto")?;
        assert_eq!(
            ctx.solution_is_finite(free, Default::default())?,
            Truth::False
        );
        // The only solution is (2, 1/2).
        let one = solve_with(ctx, "x*y = 1 ∧ x ∈ FiniteSet(2)", "x, y", "auto")?;
        assert_ne!(
            ctx.solution_is_finite(one, Default::default())?,
            Truth::False,
            "{}",
            cases_text(ctx, one)
        );
        Ok(())
    });
}
