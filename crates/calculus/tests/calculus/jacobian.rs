use crate::engine::{EntryOptions, ErrorKind, Integer, LinearAlgebraOperations};
use crate::support::*;

#[test]
fn jacobian_of_a_column() {
    with_ctx(|ctx| {
        let f = matrix(ctx, &[&["x*y"], &["x + y**2"]]);
        let result = jacobian(ctx, f, &["x", "y"])?;
        assert_eq!(text(ctx, result), "matrix((y, x), (1, 2·y))");
        Ok(())
    });
}

#[test]
fn jacobian_of_a_row_has_one_row_per_entry() {
    with_ctx(|ctx| {
        let f = matrix(ctx, &[&["x", "y", "x*y"]]);
        let result = jacobian(ctx, f, &["x"])?;
        assert_eq!(text(ctx, result), "matrix((1,), (0,), (y,))");
        Ok(())
    });
}

#[test]
fn jacobian_guards_are_on_the_matrix() {
    with_ctx(|ctx| {
        let f = matrix(ctx, &[&["x + log(y)"]]);
        let result = jacobian(ctx, f, &["x"])?;
        assert_eq!(text(ctx, result), "matrix((1,))  (y ≠ 0)");
        Ok(())
    });
}

#[test]
fn repeated_variables_keep_every_requested_column() {
    with_ctx(|ctx| {
        let f = matrix(ctx, &[&["x*y"]]);
        // Repeats within and across batches still request distinct columns.
        let mut variables = vec!["x"; 64];
        variables.extend(["y", "z", "x"]);
        let result = jacobian(ctx, f, &variables)?;
        for (column, &variable) in variables.iter().enumerate() {
            let entry = ctx.entry(
                result,
                &Integer::ZERO,
                &Integer::from_i64(column as i64),
                EntryOptions::default(),
            )?;
            assert_eq!(
                text(ctx, entry),
                match variable {
                    "x" => "y",
                    "y" => "x",
                    _ => "0",
                }
            );
        }
        Ok(())
    });
}

#[test]
fn jacobian_needs_a_vector() {
    with_ctx(|ctx| {
        let f = matrix(ctx, &[&["x", "y"], &["1", "2"]]);
        let error = jacobian(ctx, f, &["x"]).unwrap_err();
        assert_eq!(error.kind, ErrorKind::ShapeMismatch);
        Ok(())
    });
}
