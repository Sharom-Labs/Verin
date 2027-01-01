use crate::engine::*;

use crate::support::*;

#[test]
fn numeric_echelon_forms_are_fraction_free() {
    with_ctx(|ctx| {
        let a = integers(ctx, &[&[1, 2, 3], &[4, 5, 6], &[7, 8, 9]]);
        assert_eq!(
            text(ctx, echelon_form(ctx, a)?),
            "matrix((1, 2, 3), (0, -3, -6), (0, 0, 0))"
        );
        let span = ctx.row_space(a, Default::default())?;
        assert_eq!(
            ctx.dimension(span, Default::default())?,
            ctx.integer(Integer::from_i64(2))?
        );
        let span = ctx.column_space(a, Default::default())?;
        assert_eq!(
            ctx.basis(span, Default::default())?,
            [parse(ctx, "Vector(1, 4, 7)"), parse(ctx, "Vector(2, 5, 8)")]
        );
        Ok(())
    });
}

#[test]
fn pivot_columns_skip_dependent_columns() {
    with_ctx(|ctx| {
        let a = integers(ctx, &[&[0, 1, 2], &[0, 2, 4]]);
        assert_eq!(
            text(ctx, echelon_form(ctx, a)?),
            "matrix((0, 1, 2), (0, 0, 0))"
        );
        let span = ctx.column_space(a, Default::default())?;
        assert_eq!(
            ctx.basis(span, Default::default())?,
            [parse(ctx, "Vector(1, 2)")]
        );
        Ok(())
    });
}

#[test]
fn symbolic_echelon_forms_are_guarded_by_their_pivots() {
    with_ctx(|ctx| {
        let s = matrix(ctx, &[&["a", "b"], &["c", "d"]]);
        assert_eq!(
            text(ctx, echelon_form(ctx, s)?),
            "matrix((a, b), (0, -b·c + a·d))  (a ≠ 0, -b·c + a·d ≠ 0)"
        );
        Ok(())
    });
}

#[test]
fn calls_are_generators_of_the_domain() {
    with_ctx(|ctx| {
        // Fraction-free, as for symbols; the pivot that is a number first.
        let s = matrix(ctx, &[&["sin(x)", "1"], &["1", "cos(x)"]]);
        assert_eq!(
            text(ctx, echelon_form(ctx, s)?),
            "matrix((1, cos(x)), (0, -cos(x)·sin(x) + 1))  (-cos(x)·sin(x) + 1 ≠ 0)"
        );
        Ok(())
    });
}

#[test]
fn entries_outside_the_domain_use_the_reduced_form() {
    with_ctx(|ctx| {
        let s = matrix(ctx, &[&["x^(1/2)", "1"], &["1", "y^(1/2)"]]);
        assert_eq!(
            text(ctx, echelon_form(ctx, s)?),
            "matrix((1, 0), (0, 1))  (√x·√y - 1 ≠ 0)"
        );
        Ok(())
    });
}

#[test]
fn a_rectangular_lazy_echelon_has_shape_before_observation() {
    with_ctx(|ctx| {
        let a = integers(ctx, &[&[0, 1, 2], &[0, 2, 4]]);
        let pending = ctx.lazy().echelon_form(a, Default::default())?;
        assert_eq!(
            ctx.shape(pending, Default::default())?,
            ctx.shape(a, Default::default())?
        );
        assert!(ctx.is_deferred(pending)?);
        assert_eq!(ctx.force(pending)?, echelon_form(ctx, a)?);
        Ok(())
    });
}

#[test]
fn an_echelon_form_keeps_the_conditions_of_entries_it_erases() {
    with_ctx(|ctx| {
        let x = parse(ctx, "x");
        for (input, expected) in [
            (matrix(ctx, &[&["1/x"]]), integers(ctx, &[&[1]])),
            (
                matrix(ctx, &[&["1", "1"], &["log(x)", "log(x)"]]),
                integers(ctx, &[&[1, 1], &[0, 0]]),
            ),
        ] {
            let value = echelon_form(ctx, input)?;
            let at = |n| {
                ctx.force(ctx.substitute_exact(
                    value,
                    &[(x, ctx.integer(Integer::from_i64(n))?)],
                    SubstituteExactOptions::default(),
                )?)
            };
            assert_eq!(at(2)?, expected);
            assert!(matches!(
                kind(at(0).unwrap_err()),
                ErrorKind::Undefined { .. }
            ));
        }
        Ok(())
    });
}

#[test]
fn an_entry_that_elimination_removes_keeps_its_domain() {
    with_ctx(|ctx| {
        let guarded = |e: Expr| {
            assert!(
                matches!(ctx.view(e).unwrap(), NodeView::Guarded { .. }),
                "{}",
                text(ctx, e)
            );
        };
        guarded(echelon_form(ctx, matrix(ctx, &[&["1/x"]]))?);
        let nilpotent = matrix(ctx, &[&["0", "log(x)"], &["0", "0"]]);
        guarded(power(ctx, nilpotent, 2)?);
        // The square still shows the logarithm.
        let diagonal = matrix(ctx, &[&["log(x)", "0"], &["0", "1"]]);
        let square = power(ctx, diagonal, 2)?;
        assert!(!matches!(ctx.view(square)?, NodeView::Guarded { .. }));
        Ok(())
    });
}
