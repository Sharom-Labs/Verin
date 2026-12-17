use cedar_kernel::*;

use crate::support::*;

#[test]
#[ignore = "kernel not implemented yet"]
fn interning_makes_equal_structure_one_handle() {
    with_ctx(|ctx| {
        let x = sym(ctx, "x");
        let one = int(ctx, 1);
        assert_eq!(ctx.add(x, one)?, ctx.add(x, one)?);
        Ok(())
    });
}

#[test]
#[ignore = "kernel not implemented yet"]
fn commutative_arguments_are_sorted_canonically() {
    with_ctx(|ctx| {
        let (x, y) = (sym(ctx, "x"), sym(ctx, "y"));
        assert_eq!(ctx.add(x, y)?, ctx.add(y, x)?);
        Ok(())
    });
}

#[test]
#[ignore = "kernel not implemented yet"]
fn associative_calls_flatten_and_identities_vanish() {
    with_ctx(|ctx| {
        let (x, y, z) = (sym(ctx, "x"), sym(ctx, "y"), sym(ctx, "z"));
        assert_eq!(ctx.add(ctx.add(x, y)?, z)?, ctx.add(x, ctx.add(y, z)?)?);
        assert_eq!(ctx.add(x, int(ctx, 0))?, x);
        Ok(())
    });
}

#[test]
#[ignore = "kernel not implemented yet"]
fn symbols_are_scalar_complex_by_default() {
    with_ctx(|ctx| {
        let facts = ctx.facts(sym(ctx, "x"))?;
        assert!(facts.domain.standard.contains(StandardDomain::COMPLEXES));
        assert!(!facts.domain.standard.contains(StandardDomain::REALS));
        assert!(facts.bits.contains(FactBits::SCALAR));
        Ok(())
    });
}
