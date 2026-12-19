//! Canonical linear congruence solutions, including composite moduli and
//! moduli far larger than the number of returned residue representatives.
use crate::{engine::*, support::*};

#[test]
fn a_composite_modulus_can_give_more_than_one_or_no_residue() {
    with_ctx(|ctx| {
        let x = parse(ctx, "x");
        let solve = |text| {
            ctx.force(ctx.solve(
                parse(ctx, text),
                &[x],
                SolveOptions {
                    modulus: Some(Integer::from_i64(12)),
                    ..Default::default()
                },
            )?)
        };
        assert_eq!(
            ctx.solution_set(solve("4*x = 8")?, Default::default())?,
            parse(ctx, "FiniteSet(2,5,8,11)")
        );
        assert_eq!(
            ctx.solution_set(solve("4*x = 2")?, Default::default())?,
            parse(ctx, "FiniteSet()")
        );
        Ok(())
    });
}

#[test]
fn an_invertible_linear_congruence_does_not_scan_the_modulus() {
    with_ctx(|ctx| {
        let x = parse(ctx, "x");
        let modulus = parse(ctx, "1000000000000000000000000000000000000002");
        let NodeView::Integer(m) = ctx.view(modulus)? else {
            unreachable!()
        };
        let answer = ctx.solve(
            parse(ctx, "5*x = -5"),
            &[x],
            SolveOptions {
                modulus: Some(m.clone()),
                ..Default::default()
            },
        )?;
        assert_eq!(
            ctx.solution_values(answer, Default::default())?,
            vec![vec![parse(ctx, "1000000000000000000000000000000000000001")]]
        );
        Ok(())
    });
}
