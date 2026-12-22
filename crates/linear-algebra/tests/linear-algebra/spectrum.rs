use crate::engine::*;
use crate::support::{integers, matrix, product, with_ctx};

#[test]
fn rational_spectrum_counts_algebraic_multiplicity() {
    with_ctx(|ctx| {
        let a = matrix(
            ctx,
            &[&["-1/2", "0", "0"], &["0", "2/3", "1"], &["0", "0", "2/3"]],
        );
        let seq = ctx.eigenvalues(a, EigenvaluesOptions::default())?;
        let terms = ctx.math_sequence_prefix(
            seq,
            &Integer::from_i64(3),
            MathSequencePrefixOptions::default(),
        )?;
        assert_eq!(
            terms,
            vec![
                crate::support::parse(ctx, "-1/2"),
                crate::support::parse(ctx, "2/3"),
                crate::support::parse(ctx, "2/3")
            ]
        );
        let spaces = ctx.eigenvectors(a, EigenvectorsOptions::default())?;
        let two_thirds = crate::support::parse(ctx, "2/3");
        let space = spaces
            .into_iter()
            .find(|&s| ctx.eigenvalue(s, EigenvalueOptions::default()) == Ok(two_thirds))
            .unwrap();
        assert_eq!(
            ctx.algebraic_multiplicity(space, AlgebraicMultiplicityOptions::default())?,
            ctx.integer(Integer::from_i64(2))?
        );
        assert_eq!(
            ctx.dimension(space, DimensionOptions::default())?,
            ctx.integer(Integer::ONE)?
        );
        Ok(())
    });
}

#[test]
fn jordan_chains_for_repeated_nonreal_roots() {
    with_ctx(|ctx| {
        // Two coupled copies of the real rotation. Over C each eigenvalue
        // has algebraic multiplicity two but only one independent eigenvector.
        let a = integers(
            ctx,
            &[&[0, -1, 1, 0], &[1, 0, 0, 1], &[0, 0, 0, -1], &[0, 0, 1, 0]],
        );
        assert_eq!(
            ctx.is_diagonalizable(a, IsDiagonalizableOptions::default())?,
            Truth::False
        );
        assert!(matches!(
            ctx.diagonalize(a, DiagonalizeOptions::default()),
            Err(Error {
                kind: ErrorKind::NotDiagonalizable,
                ..
            })
        ));
        let form = ctx.jordan_form(a, JordanFormOptions::default())?;
        let p = ctx.jordan_p(form, JordanPOptions::default())?;
        let j = ctx.jordan_j(form, JordanJOptions::default())?;
        assert_eq!(product(ctx, a, p)?, product(ctx, p, j)?);
        assert_eq!(crate::support::rank(ctx, p)?, 4);
        for (r, c) in [(0, 1), (2, 3)] {
            assert_eq!(
                ctx.entry(
                    j,
                    &Integer::from_i64(r),
                    &Integer::from_i64(c),
                    EntryOptions::default()
                )?,
                ctx.integer(Integer::ONE)?
            );
        }
        Ok(())
    });
}
