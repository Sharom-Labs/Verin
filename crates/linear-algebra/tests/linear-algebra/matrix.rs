use crate::engine::*;

use crate::support::*;

#[test]
fn matrices_are_calls_with_their_shape_as_a_fact() {
    with_ctx(|ctx| {
        let m = matrix(ctx, &[&["1", "x"], &["3", "4"], &["5", "6"]]);
        assert_eq!(text(ctx, m), "matrix((1, x), (3, 4), (5, 6))");
        let shape = ctx.shape(m, ShapeOptions::default())?;
        assert_eq!(shown(ctx, &shape), ["3", "2"]);
        assert!(!ctx.facts(m)?.bits.contains(FactBits::SCALAR));
        Ok(())
    });
}

#[test]
fn entry_domains_are_facts() {
    with_ctx(|ctx| {
        let integral = integers(ctx, &[&[1, 2], &[3, 4]]);
        let standard = ctx.facts(integral)?.domain.standard;
        assert!(standard.contains(StandardDomain::INTEGERS));
        let mixed = matrix(ctx, &[&["1", "1/2"]]);
        let standard = ctx.facts(mixed)?.domain.standard;
        assert!(standard.contains(StandardDomain::RATIONALS));
        assert!(!standard.contains(StandardDomain::INTEGERS));
        Ok(())
    });
}

#[test]
fn ragged_rows_are_a_shape_mismatch() {
    with_ctx(|ctx| {
        let rows = vec![
            vec![parse(ctx, "1"), parse(ctx, "2")],
            vec![parse(ctx, "3")],
        ];
        let error = ctx.matrix(&rows, MatrixOptions::default()).unwrap_err();
        assert_eq!(error.kind, ErrorKind::ShapeMismatch);
        Ok(())
    });
}

#[test]
fn guarded_entries_guard_the_matrix() {
    with_ctx(|ctx| {
        let m = matrix(ctx, &[&["x/x", "2"]]);
        assert_eq!(text(ctx, m), "matrix((1, 2))  (x ≠ 0)");
        let entry = ctx.entry(m, &Integer::ZERO, &Integer::ONE, EntryOptions::default())?;
        assert_eq!(text(ctx, entry), "2  (x ≠ 0)");
        Ok(())
    });
}

#[test]
fn invertibility_distinguishes_singular_regular_and_parameter_dependent_matrices() {
    with_ctx(|ctx| {
        for (rows, expected) in [
            ([&["x", "1"][..], &["1", "0"][..]], Truth::True),
            ([&["x", "1"][..], &["2*x", "2"][..]], Truth::False),
            ([&["x", "0"][..], &["0", "1"][..]], Truth::Unknown),
        ] {
            let m = matrix(ctx, &rows);
            assert_eq!(
                ctx.is_invertible(m, IsInvertibleOptions::default())?,
                expected
            );
        }
        let rectangular = integers(ctx, &[&[1, 2]]);
        assert_eq!(
            ctx.is_invertible(rectangular, IsInvertibleOptions::default())?,
            Truth::False
        );
        Ok(())
    });
}
