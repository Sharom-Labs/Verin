//! `echelon_form`: fraction-free in the entry domain.
//!
//! In the entry domain the echelon form is fraction-free (Bareiss below
//! the pivots: polynomial entries, guarded by its pivots); elsewhere it is
//! the reduced row echelon form, which is also an echelon form.

use verin_core_functions::border::{Answer, Input, keeping};
use verin_kernel::{Ctx, Error, Expr, Value};

use super::reduction::reduce;
use super::{expression, expression_of, open_elimination};
use crate::matrix::{Dense, build};

/// An echelon form of a matrix with its row-equivalence guards.
struct Form {
    entries: Vec<Expr>,
    /// Where the form is row-equivalent to the input.
    guards: Vec<Expr>,
}

fn form(ctx: &Ctx<'_>, dense: &Dense) -> Result<Form, Error> {
    if let Some(echelon) = crate::domain::echelon::echelon(ctx, dense)? {
        return Ok(Form {
            entries: echelon.entries,
            guards: echelon.guards,
        });
    }
    let reduced = reduce(ctx, dense, false)?;
    let matrix = reduced.reduced(ctx)?;
    let read = crate::matrix::read_dense(ctx, "echelon_form", matrix)?;
    let guards = reduced.guards().to_vec();
    Ok(Form {
        entries: read.entries,
        guards,
    })
}

pub(crate) fn echelon_form_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    keeping(ctx, arguments, echelon_form)
}

fn echelon_form(ctx: &Ctx<'_>, mut input: Input<'_>) -> Result<Answer, Error> {
    let arguments = input.arguments();
    let dense = open_elimination(ctx, "echelon_form", &mut input, 0)?;
    let form = form(ctx, &dense)?;
    input.require(form.guards);
    let result = build(ctx, dense.rows, dense.columns, &form.entries)?;
    let output = input.attach(ctx, result)?;
    let matrix = expression("echelon_form", arguments, 0)?;
    crate::certificates::record(
        ctx,
        "echelon_form",
        arguments,
        output.value(),
        "echelon_form",
        || Ok(vec![matrix, expression_of(&output)?]),
    )?;
    Ok(output)
}
