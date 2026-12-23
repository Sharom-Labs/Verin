//! Ordered cases select their own domains before their solutions are united.
use crate::{engine::*, support::*};

#[test]
fn a_later_arm_does_not_add_a_root_in_an_earlier_arms_region() {
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let out = solve_with(
            ctx,
            "Piecewise((x-1, x>=0), (x-2, x>=-2), otherwise=x+3) = 0",
            "x",
            "auto",
        )?;
        assert!(ctx.is_complete(out, Default::default())?);
        let roots = ctx.solution_values(out, Default::default())?;
        assert_eq!(roots.len(), 2);
        assert!(roots.contains(&vec![parse(ctx, "-3")]));
        assert!(roots.contains(&vec![parse(ctx, "1")]));
        Ok(())
    });
}

#[test]
fn a_pole_in_an_unselected_arm_does_not_restrict_a_solution() {
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals"), ("a", "Reals")]);
        let out = solve_with(ctx, "Piecewise((x/a, x>0), otherwise=x+1) = 0", "x", "auto")?;
        assert!(ctx.is_complete(out, Default::default())?);
        assert_eq!(
            ctx.solution_values(out, Default::default())?,
            vec![vec![parse(ctx, "-1")]]
        );
        assert_eq!(
            ctx.solution_definedness(out, Default::default())?,
            parse(ctx, "true")
        );
        Ok(())
    });
}

#[test]
fn a_piecewise_inequality_can_leave_one_open_ray() {
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let out = solve_with(ctx, "Piecewise((1, x>10), otherwise=0) > 0", "x", "auto")?;
        assert!(ctx.is_complete(out, Default::default())?);
        let vars = ctx.solution_introduced_symbols(out, Default::default())?;
        let [parameter] = vars.as_slice() else {
            panic!("expected an open ray: {}", cases_text(ctx, out))
        };
        let NodeView::Symbol(id) = ctx.view(*parameter)? else {
            unreachable!()
        };
        assert_eq!(
            ctx.symbol_definition(id)?.domain,
            Some(parse(ctx, "Interval(10, infinity, true, true)"))
        );
        Ok(())
    });
}

#[test]
fn a_parameter_constraint_qualifies_the_roots_of_both_arms() {
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals"), ("y", "Reals")]);
        let out = solve_with(
            ctx,
            "Piecewise((x-3, x>=3), otherwise=3-x) = y ∧ y>0",
            "x",
            "auto",
        )?;
        assert!(ctx.is_complete(out, Default::default())?);
        let set = ctx.solution_set(out, Default::default())?;
        let y = parse(ctx, "y");
        for (input, expected) in [("2", &["1", "5"][..]), ("0", &[]), ("-2", &[])] {
            let selected = ctx.substitute(set, &[(y, parse(ctx, input))], Default::default())?;
            let selected = ctx.force(selected)?;
            let NodeView::Call {
                function,
                arguments,
            } = ctx.view(selected)?
            else {
                panic!(
                    "expected a finite set at y={input}: {}",
                    text(ctx, selected)
                );
            };
            assert_eq!(Some(function), ctx.registry().function("FiniteSet"));
            assert_eq!(arguments.len(), expected.len(), "y={input}");
            for member in expected {
                assert!(
                    arguments.contains(&parse(ctx, member)),
                    "at y={input}, missing {member}"
                );
            }
        }
        Ok(())
    });
}

#[test]
fn distinct_piecewise_intervals_keep_their_own_domains() {
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let out = solve_with(
            ctx,
            "Piecewise((1, x<0), (2, x>2), otherwise=0) > 0",
            "x",
            "auto",
        )?;
        assert!(ctx.is_complete(out, Default::default())?);
        let mut domains = Vec::new();
        for parameter in ctx.solution_introduced_symbols(out, Default::default())? {
            let NodeView::Symbol(id) = ctx.view(parameter)? else {
                unreachable!()
            };
            domains.push(ctx.symbol_definition(id)?.domain);
        }
        assert_eq!(domains.len(), 2);
        for interval in [
            "Interval(-infinity, 0, true, true)",
            "Interval(2, infinity, true, true)",
        ] {
            assert!(domains.contains(&Some(parse(ctx, interval))));
        }
        Ok(())
    });
}
