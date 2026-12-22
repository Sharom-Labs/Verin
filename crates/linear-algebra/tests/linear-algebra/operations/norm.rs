use crate::{engine::*, support::*};

#[test]
fn vector_shaped_matrices_distinguish_the_induced_norms() {
    with_ctx(|ctx| {
        let a = integers(ctx, &[&[3], &[-4]]);
        let norm = |a, p| {
            ctx.norm(
                a,
                NormOptions {
                    p,
                    ..NormOptions::default()
                },
            )
        };
        let one = Some(ctx.integer(Integer::ONE)?);
        let two = Some(ctx.integer(Integer::from_i64(2))?);
        let infinity = Some(ctx.construct_builtin(BuiltinFunction::Infinity, &[])?);
        assert_eq!(norm(a, None)?, parse(ctx, "5"));
        assert_eq!(norm(a, one)?, parse(ctx, "7"));
        assert_eq!(norm(a, two)?, parse(ctx, "5"));
        assert_eq!(norm(a, infinity)?, parse(ctx, "4"));
        let transposed = ctx.transpose(a, TransposeOptions::default())?;
        assert_eq!(norm(transposed, one)?, parse(ctx, "4"));
        assert_eq!(norm(transposed, two)?, parse(ctx, "5"));
        assert_eq!(norm(transposed, infinity)?, parse(ctx, "7"));
        Ok(())
    });
}

#[test]
fn spectral_norm_uses_only_the_largest_singular_value() {
    with_ctx(|ctx| {
        // Orthogonal rows with lengths 5 and 12. This is not diagonal, and
        // the smaller Gram matrix switches sides upon transposition.
        let a = integers(ctx, &[&[0, 3, -4], &[12, 0, 0]]);
        let at = ctx.transpose(a, TransposeOptions::default())?;
        let two = Some(ctx.integer(Integer::from_i64(2))?);
        for matrix in [a, at] {
            assert_eq!(ctx.norm(matrix, NormOptions::default())?, parse(ctx, "13"));
            let spectral = ctx.norm(
                matrix,
                NormOptions {
                    p: two,
                    ..NormOptions::default()
                },
            )?;
            assert_eq!(spectral, parse(ctx, "12"));
        }
        Ok(())
    });
}
