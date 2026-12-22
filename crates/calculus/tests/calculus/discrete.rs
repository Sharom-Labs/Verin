use crate::{engine::*, support::*};

#[test]
fn finite_integer_folds_and_lexical_ranges() {
    with_ctx(|ctx| {
        let k = parse(ctx, "k");
        let j = parse(ctx, "j");
        let n = parse(ctx, "n");
        let one = parse(ctx, "1");
        let four = parse(ctx, "4");
        assert_eq!(
            ctx.force(ctx.sum(parse(ctx, "k^2"), k, (one, four), Default::default())?)?,
            parse(ctx, "30")
        );
        assert_eq!(
            ctx.product(k, k, (one, four), Default::default())?,
            parse(ctx, "24")
        );
        let inner = ctx.sum(parse(ctx, "j+k"), j, (one, n), Default::default())?;
        let outer = ctx.sum(inner, k, (one, n), Default::default())?;
        assert_eq!(ctx.free_symbols(outer, Default::default())?, vec![n]);
        assert_eq!(ctx.force(parse(ctx, &text(ctx, outer)))?, ctx.force(outer)?);
        Ok(())
    });
}

#[test]
fn rational_telescope_keeps_symbolic_upper_endpoint() {
    with_ctx(|ctx| {
        let ans = ctx.sum(
            parse(ctx, "(2*k+3)/(k*(k+1)*(k+2))"),
            parse(ctx, "k"),
            (parse(ctx, "1"), parse(ctx, "n")),
            Default::default(),
        )?;
        assert!(
            ctx.is_complete(ans, Default::default())?,
            "{}",
            text(ctx, ans)
        );
        Ok(())
    });
}

#[test]
fn finite_rational_sum_preserves_poles_and_negative_denominators() {
    with_ctx(|ctx| {
        let k = parse(ctx, "k");
        let bounds = (parse(ctx, "-4"), parse(ctx, "3"));
        // The reciprocals 1/(2k+1) cancel in pairs on this interval.
        let regular = parse(ctx, "(k-2)/(2*k+1) + 1/3");
        assert_eq!(
            ctx.force(ctx.sum(regular, k, bounds, Default::default())?)?,
            parse(ctx, "20/3"),
        );
        let singular = parse(ctx, "1/(k-2)");
        let error = ctx
            .sum(singular, k, bounds, Default::default())
            .and_then(|sum| ctx.force(sum))
            .unwrap_err();
        assert!(matches!(error.kind, ErrorKind::Undefined { .. }));
        Ok(())
    });
}
