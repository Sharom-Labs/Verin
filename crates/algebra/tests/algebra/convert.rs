//! The expression-polynomial bridge, seen through the operations.

use crate::support::*;

#[test]
fn powers_of_one_base_share_a_generator() {
    with_ctx(|ctx| {
        let (a, b) = (parse(ctx, "x-1"), parse(ctx, "x**(1/2)-1"));
        assert_eq!(text(ctx, gcd(ctx, a, b)?), "√x - 1");
        Ok(())
    });
}

#[test]
fn non_polynomial_parts_are_generators() {
    assert_eq!(
        after("(sin(x)+cos(x))**2", expand),
        "2·cos(x)·sin(x) + cos(x)² + sin(x)²"
    );
}

#[test]
fn expanded_polynomials_convert_back_unchanged() {
    with_ctx(|ctx| {
        let e = parse(ctx, "x**3*y - 2*x*y**2 + 5");
        assert_eq!(expand(ctx, e)?, e);
        Ok(())
    });
}

#[test]
fn a_ring_refuses_an_operator_over_its_indeterminate() {
    use verin_api::AlgebraOperations;
    use verin_kernel::{ErrorKind, Integer, SymbolOptions};
    with_ctx(|ctx| {
        let registered = |name| ctx.registry().function(name).unwrap();
        let complexes = ctx.construct(registered("Complexes"), &[])?;
        let one = ctx.integer(Integer::ONE)?;
        let space = ctx.construct(registered("Functions"), &[complexes, one])?;
        let options = SymbolOptions {
            domain: Some(space),
            ..SymbolOptions::default()
        };
        let f = ctx.symbol("f", options)?;
        let ring = ctx.polynomial_ring("x", complexes, Default::default())?[0];
        // f of the operator that gives the symbol for every function.
        let value = |name| {
            let operator = ctx.build_operator(None, ctx.lambda(1, parse(ctx, name))?)?;
            ctx.apply(f, &[operator])
        };
        let convert = |e| ctx.polynomial_ring_apply(ring, e, Default::default());
        assert!(convert(value("y")?).is_ok());
        assert!(
            convert(value("x")?)
                .is_err_and(|e| matches!(e.kind, ErrorKind::InvalidArgument { .. }))
        );
        Ok(())
    });
}
