//! SymPy's benchmark suite: `slow_benchmarks/matrices.py`, the echelon
//! form, row and column spaces, cofactors, and nilpotency of its `6 × 6`
//! matrices `A` to `D` (`TimeEchelonForm`, `TimeRowSpace`,
//! `TimeColumnSpace`, `TimeCoFactor` at `(0, 0)`, `TimeCoFactorMatrix`,
//! `TimeIsNilpotent`). The matrices are built in setup, as the original
//! builds them at import time; only the operation is measured.

use verin::*;

use super::linear_algebra::six;
use super::text;
use crate::session::{Program, Session};

fn texts(ctx: &Ctx<'_>, items: &[Expr]) -> Result<String, Error> {
    let mut parts = Vec::with_capacity(items.len());
    for &item in items {
        parts.push(text(ctx, item)?);
    }
    Ok(parts.join("; "))
}

fn echelon_form(session: &Session<'_, '_>, letter: char) -> Result<String, Error> {
    let ctx = session.ctx();
    let m = six(ctx, letter)?;
    let result =
        session.measure(|| ctx.force(ctx.echelon_form(m, EchelonFormOptions::default())?))?;
    text(ctx, result)
}

fn row_space(session: &Session<'_, '_>, letter: char) -> Result<String, Error> {
    let ctx = session.ctx();
    let m = six(ctx, letter)?;
    let result = session.measure(|| {
        let space = ctx.row_space(m, RowSpaceOptions::default())?;
        ctx.basis(space, BasisOptions::default())
    })?;
    texts(ctx, &result)
}

fn column_space(session: &Session<'_, '_>, letter: char) -> Result<String, Error> {
    let ctx = session.ctx();
    let m = six(ctx, letter)?;
    let result = session.measure(|| {
        let space = ctx.column_space(m, ColumnSpaceOptions::default())?;
        ctx.basis(space, BasisOptions::default())
    })?;
    texts(ctx, &result)
}

fn cofactor(session: &Session<'_, '_>, letter: char) -> Result<String, Error> {
    let ctx = session.ctx();
    let m = six(ctx, letter)?;
    let result = session.measure(|| {
        ctx.cofactor(
            m,
            &Integer::ZERO,
            &Integer::ZERO,
            CofactorOptions::default(),
        )
    })?;
    text(ctx, result)
}

fn cofactor_matrix(session: &Session<'_, '_>, letter: char) -> Result<String, Error> {
    let ctx = session.ctx();
    let m = six(ctx, letter)?;
    let result =
        session.measure(|| ctx.force(ctx.cofactor_matrix(m, CofactorMatrixOptions::default())?))?;
    text(ctx, result)
}

fn is_nilpotent(session: &Session<'_, '_>, letter: char) -> Result<String, Error> {
    let ctx = session.ctx();
    let m = six(ctx, letter)?;
    let result = session.measure(|| ctx.is_nilpotent(m, IsNilpotentOptions::default()))?;
    text(ctx, result)
}

macro_rules! by_letter {
    ($($operation:ident => [$a:ident, $b:ident, $c:ident, $d:ident];)*) => {
        $(
            fn $a(session: &Session<'_, '_>) -> Result<String, Error> {
                $operation(session, 'A')
            }
            fn $b(session: &Session<'_, '_>) -> Result<String, Error> {
                $operation(session, 'B')
            }
            fn $c(session: &Session<'_, '_>) -> Result<String, Error> {
                $operation(session, 'C')
            }
            fn $d(session: &Session<'_, '_>) -> Result<String, Error> {
                $operation(session, 'D')
            }
        )*
    };
}

by_letter! {
    echelon_form => [echelon_form_a, echelon_form_b, echelon_form_c, echelon_form_d];
    row_space => [row_space_a, row_space_b, row_space_c, row_space_d];
    column_space => [column_space_a, column_space_b, column_space_c, column_space_d];
    cofactor => [cofactor_a, cofactor_b, cofactor_c, cofactor_d];
    cofactor_matrix => [cofactor_matrix_a, cofactor_matrix_b, cofactor_matrix_c, cofactor_matrix_d];
    is_nilpotent => [is_nilpotent_a, is_nilpotent_b, is_nilpotent_c, is_nilpotent_d];
}

pub(crate) fn programs() -> Vec<(String, Program)> {
    const SLOW: &str = "sympy-bench:slow_benchmarks.matrices:";
    let classes: [(&str, [Program; 4]); 6] = [
        (
            "TimeEchelonForm",
            [
                echelon_form_a,
                echelon_form_b,
                echelon_form_c,
                echelon_form_d,
            ],
        ),
        (
            "TimeRowSpace",
            [row_space_a, row_space_b, row_space_c, row_space_d],
        ),
        (
            "TimeColumnSpace",
            [
                column_space_a,
                column_space_b,
                column_space_c,
                column_space_d,
            ],
        ),
        (
            "TimeCoFactor",
            [cofactor_a, cofactor_b, cofactor_c, cofactor_d],
        ),
        (
            "TimeCoFactorMatrix",
            [
                cofactor_matrix_a,
                cofactor_matrix_b,
                cofactor_matrix_c,
                cofactor_matrix_d,
            ],
        ),
        (
            "TimeIsNilpotent",
            [
                is_nilpotent_a,
                is_nilpotent_b,
                is_nilpotent_c,
                is_nilpotent_d,
            ],
        ),
    ];
    let mut all = Vec::new();
    for (class, programs) in classes {
        for (letter, program) in ["A", "B", "C", "D"].iter().zip(programs) {
            all.push((format!("{SLOW}{class}.time_{letter}[0]"), program));
        }
    }
    all
}
