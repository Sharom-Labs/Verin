use crate::engine::*;

use crate::support::*;

fn rows(ctx: &Ctx<'_>, m: Expr) -> Result<Vec<String>, Error> {
    Ok(shown(ctx, &ctx.row_space(m, RowSpaceOptions::default())?))
}

fn columns(ctx: &Ctx<'_>, m: Expr) -> Result<Vec<String>, Error> {
    Ok(shown(
        ctx,
        &ctx.column_space(m, ColumnSpaceOptions::default())?,
    ))
}

#[test]
fn numeric_echelon_forms_are_fraction_free() {
    with_ctx(|ctx| {
        let a = integers(ctx, &[&[1, 2, 3], &[4, 5, 6], &[7, 8, 9]]);
        assert_eq!(
            text(ctx, echelon_form(ctx, a)?),
            "matrix((1, 2, 3), (0, -3, -6), (0, 0, 0))"
        );
        assert_eq!(rows(ctx, a)?, ["matrix((1, 2, 3))", "matrix((0, -3, -6))"]);
        assert_eq!(
            columns(ctx, a)?,
            ["matrix((1,), (4,), (7,))", "matrix((2,), (5,), (8,))"]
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
        assert_eq!(columns(ctx, a)?, ["matrix((1,), (2,))"]);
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
        // The columns need only the last pivot.
        assert_eq!(
            columns(ctx, s)?,
            [
                "matrix((a,), (c,))  (-b·c + a·d ≠ 0)",
                "matrix((b,), (d,))  (-b·c + a·d ≠ 0)"
            ]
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
