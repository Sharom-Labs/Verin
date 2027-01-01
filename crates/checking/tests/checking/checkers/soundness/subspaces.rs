//! A subspace answer holds a basis and its source matrix, which decides
//! the ambient dimension and, for a null space, membership. A correct basis
//! does not vouch for another matrix.

use verin_kernel::*;

use super::{call, checked, not_proved, tuple};
use crate::support::*;

fn matrix(ctx: &Ctx<'_>, rows: &[&[i64]]) -> Expr {
    let rows: Vec<Expr> = rows
        .iter()
        .map(|row| {
            let entries: Vec<Expr> = row.iter().map(|&entry| int(ctx, entry)).collect();
            tuple(ctx, &entries)
        })
        .collect();
    call(ctx, "matrix", &rows)
}

fn claim(
    ctx: &Ctx<'_>,
    operation: &str,
    head: &str,
    input: Expr,
    basis: &[Expr],
    source: Expr,
) -> Result<EvidenceLevel, Error> {
    let space = call(ctx, head, &[tuple(ctx, basis), source]);
    checked(ctx, operation, &[Value::Expr(input)], Value::Expr(space))
}

#[test]
fn a_null_space_keeps_the_kernel_of_its_matrix() {
    with_ctx(|ctx| {
        let input = matrix(ctx, &[&[1, 0]]);
        let basis = [call(ctx, "Vector", &[int(ctx, 0), int(ctx, 1)])];
        let null = |source| claim(ctx, "null_space", "subspace", input, &basis, source);
        assert_eq!(null(input)?, EvidenceLevel::VerinProved);
        assert_eq!(
            null(matrix(ctx, &[&[2, 0], &[3, 0]]))?,
            EvidenceLevel::VerinProved
        );
        // The kernel of (0 1) is spanned by (1, 0), not by (0, 1).
        assert!(not_proved(null(matrix(ctx, &[&[0, 1]]))));
        assert!(not_proved(null(matrix(ctx, &[&[0, 0]]))));
        Ok(())
    });
}

#[test]
fn an_empty_basis_keeps_the_ambient_dimension() {
    with_ctx(|ctx| {
        let input = matrix(ctx, &[&[0, 0]]);
        let row = |source| claim(ctx, "row_space", "row_subspace", input, &[], source);
        assert_eq!(row(input)?, EvidenceLevel::VerinProved);
        assert!(not_proved(row(matrix(ctx, &[&[0, 0, 0]]))));
        let column = |source| claim(ctx, "column_space", "column_subspace", input, &[], source);
        assert_eq!(column(input)?, EvidenceLevel::VerinProved);
        assert!(not_proved(column(matrix(ctx, &[&[0], &[0]]))));
        Ok(())
    });
}
