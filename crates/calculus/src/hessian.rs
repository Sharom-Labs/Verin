//! Mixed second derivatives of a scalar, with only the proved symmetric
//! triangle stored. A conditional entry never becomes unconditional merely
//! because it is returned inside a matrix.

use verin_kernel::{Ctx, Error, ErrorKind, StaticNotation, StaticNotations, Value};

use crate::derivative::{Definedness, derivative, guard, strip};
use crate::matrices;

static ROWS: [StaticNotation; 1] = [StaticNotation::operation("hessian", operation, 0)];
pub(crate) const NOTATIONS: StaticNotations = StaticNotations::new(&ROWS);

fn operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let [Value::Expr(source), variables] = arguments else {
        return Err(crate::invalid(
            "variables",
            "hessian takes a scalar expression and its differentiation variables",
        ));
    };
    let variables = crate::jacobian::variables_of(ctx, "hessian", variables)?;
    let mut definedness = Definedness::default();
    let source = ctx.force_tree(*source)?;
    let source = strip(ctx, &mut definedness, source)?;
    if !ctx.facts(source)?.is_finite_scalar() {
        return Err(crate::invalid(
            "expression",
            "hessian needs a finite scalar expression",
        ));
    }
    definedness.add_term(ctx, source)?;
    let gradient = variables
        .iter()
        .map(|&variable| derivative(ctx, source, variable, 1).map(|(value, _)| value))
        .collect::<Result<Vec<_>, _>>()?;
    let mut lower = Vec::new();
    for (i, &a) in variables.iter().enumerate() {
        ctx.check()?;
        for (j, &b) in variables[..=i].iter().enumerate() {
            let (entry, _) = derivative(ctx, gradient[i], b, 1)?;
            let entry = strip(ctx, &mut definedness, entry)?;
            definedness.add_term(ctx, entry)?;
            if i != j && a != b {
                let (other, _) = derivative(ctx, gradient[j], a, 1)?;
                let other = strip(ctx, &mut definedness, other)?;
                if entry != other {
                    return Err(Error::new(
                        ErrorKind::InsufficientEvidence,
                        "hessian could not establish that the mixed partial derivatives agree",
                    ));
                }
            }
            lower.push(entry);
        }
    }
    // A projection may keep none of the entries that encode a source
    // pole. Carry the requirements on the matrix, so they survive there too.
    let guards = definedness.guards_for(ctx, &[])?;
    let result = matrices::build_symmetric(ctx, variables.len(), &lower)?;
    Ok(Value::Expr(guard(ctx, result, &guards)?))
}
