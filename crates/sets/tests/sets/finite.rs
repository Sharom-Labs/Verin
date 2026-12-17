use cedar_kernel::*;

use crate::support::*;

fn call(ctx: &Ctx<'_>, name: &str, arguments: &[Expr]) -> Result<Expr, Error> {
    let function = ctx.registry().function(name).unwrap();
    ctx.construct(function, arguments)
}

fn symbol(ctx: &Ctx<'_>, name: &str) -> Expr {
    ctx.symbol(name, SymbolOptions::default()).unwrap()
}

#[test]
fn a_finite_set_keeps_its_order_and_lists_each_member_once() {
    with_ctx(|ctx| {
        let (one, two) = (int(ctx, 1), int(ctx, 2));
        let set = call(ctx, "FiniteSet", &[two, one, two])?;
        assert_eq!(set, call(ctx, "FiniteSet", &[two, one])?);
        assert_ne!(set, call(ctx, "FiniteSet", &[one, two])?);
        Ok(())
    });
}

#[test]
fn a_union_merges_finite_sets_and_drops_empty_ones() {
    with_ctx(|ctx| {
        let (one, two, three) = (int(ctx, 1), int(ctx, 2), int(ctx, 3));
        let x = symbol(ctx, "x");
        let family = call(ctx, "ImageSet", &[x, x])?;
        let empty = call(ctx, "FiniteSet", &[])?;
        let a = call(ctx, "FiniteSet", &[one, two])?;
        let b = call(ctx, "FiniteSet", &[two, three])?;
        let inner = call(ctx, "Union", &[family, b])?;
        let union = call(ctx, "Union", &[a, empty, inner])?;
        let merged = call(ctx, "FiniteSet", &[one, two, three])?;
        assert_eq!(union, call(ctx, "Union", &[merged, family])?);
        assert_eq!(call(ctx, "Union", &[a, empty])?, a);
        assert_eq!(call(ctx, "Union", &[])?, empty);
        Ok(())
    });
}

#[test]
fn an_image_set_ranges_over_symbols() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        assert!(call(ctx, "ImageSet", &[x]).is_err());
        assert!(call(ctx, "ImageSet", &[x, int(ctx, 1)]).is_err());
        assert!(call(ctx, "ImageSet", &[x, x]).is_ok());
        Ok(())
    });
}
