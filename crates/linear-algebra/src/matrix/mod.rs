//! The `matrix` function: an explicit matrix is the call
//! `matrix(tuple(row 1 entries...), tuple(row 2 entries...), ...)`.
//!
//! Why a function call and not a new node kind: the kernel already has
//! everything a matrix needs. A call keeps its arguments in order (the
//! function is not commutative), `tuple` holds its arguments as given, and
//! the kernel's build-time facts have a shape slot (`DomainFact::shape`)
//! and a `SCALAR` bit that matrices leave off, so `Multiply` never reorders
//! them. Rows as tuples print and parse as nested lists. The only shape a
//! row list cannot spell is `0 × n` with `n > 0`, encoded as `matrix(n)`.
//! `symmetric_matrix` stores the lower triangle as rows of increasing
//! length, with the same logical square shape and entry access.
//!
//! Construction checks the rows (each a tuple, all of one length, entries
//! scalars). The facts rule gives the shape `[rows, columns]` and the
//! entries' common standard domain ("entry domains are facts by default").

mod read;
pub(crate) mod strict;

pub(crate) use read::{Dense, Rows, explicit_rows, read_dense, split_guards, with_guards};

use verin_kernel::{
    BuiltinFunction, Construction, Ctx, Decorations, Error, ErrorKind, Expr, FactBits, Facts,
    FunctionDescriptor, FunctionId, FunctionProperties, Integer, NodeView, NotationMetadata,
    PropertyValue, RegistrationError, RegistryBuilder, RuleOutcome, Shape, StandardDomain,
    StaticNotation, StaticNotations,
};

/// The function's exact name.
pub const MATRIX: &str = "matrix";

pub(crate) const SYMMETRIC_MATRIX: &str = "symmetric_matrix";
static ROWS: [StaticNotation; 1] = [StaticNotation::head(SYMMETRIC_MATRIX, 0)
    .with_variable_arity()
    .with_metadata(symmetric_metadata)];
pub(crate) const NOTATIONS: StaticNotations = StaticNotations::new(&ROWS);

fn symmetric_metadata(_: &str) -> NotationMetadata {
    NotationMetadata {
        construct: Some(construct_symmetric),
        facts: Some(facts_symmetric),
        properties: &[
            (
                verin_algebraic_numbers::MINIMAL_POLYNOMIAL_HOOK,
                PropertyValue::Native(crate::operations::spectral::minimal_polynomial),
            ),
            (
                verin_core_functions::border::DEFINED_BY_ENTRIES,
                PropertyValue::Flag(true),
            ),
        ],
    }
}

pub(crate) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    let id = builder.function(FunctionDescriptor {
        name: MATRIX.into(),
        decorations: Decorations::default(),
        arity: None,
        properties: FunctionProperties::default(),
        construct: Some(construct),
        facts: Some(facts),
    })?;
    let key = builder.property_key(verin_algebraic_numbers::MINIMAL_POLYNOMIAL_HOOK);
    builder.function_property(
        id,
        key,
        PropertyValue::Native(crate::operations::spectral::minimal_polynomial),
    )?;
    let key = builder.property_key(verin_core_functions::border::DEFINED_BY_ENTRIES);
    builder.function_property(id, key, PropertyValue::Flag(true))?;
    strict::register(builder)?;
    crate::deferred::register(builder, id)
}

/// The registered `matrix` function.
pub(crate) fn matrix_function(ctx: &Ctx<'_>) -> Result<FunctionId, Error> {
    ctx.registry()
        .function(MATRIX)
        .ok_or_else(|| Error::new(ErrorKind::Internal, "the matrix function is not registered"))
}

/// The entries of a row argument, if it is a tuple.
pub(crate) fn row_entries<'w>(ctx: &Ctx<'w>, row: Expr) -> Result<Option<&'w [Expr]>, Error> {
    Ok(match ctx.view(row)? {
        NodeView::Call {
            function,
            arguments,
        } if function == BuiltinFunction::Tuple.id() => Some(arguments),
        _ => None,
    })
}

// A positive integer instead of a row tuple encodes the column count
// when there are no rows to carry it.
fn empty_width(ctx: &Ctx<'_>, args: &[Expr]) -> Result<Option<usize>, Error> {
    if let &[width] = args
        && let NodeView::Integer(n) = ctx.view(width)?
    {
        return n
            .to_i64()
            .and_then(|n| u32::try_from(n).ok())
            .filter(|&n| n > 0)
            .map(|n| Some(n as usize))
            .ok_or_else(|| {
                Error::new(
                    ErrorKind::InvalidArgument {
                        parameter: "columns".into(),
                    },
                    "the column count of an empty matrix must be a positive integer",
                )
            });
    }
    Ok(None)
}

fn construct(construction: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    construct_rows(construction, false)
}

fn construct_symmetric(construction: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    construct_rows(construction, true)
}

fn construct_rows(
    construction: &mut Construction<'_, '_>,
    packed: bool,
) -> Result<RuleOutcome, Error> {
    let ctx = construction.ctx();
    if !packed && empty_width(ctx, construction.arguments())?.is_some() {
        return Ok(RuleOutcome::Keep);
    }
    let mut width: Option<usize> = None;
    for (index, &row) in construction.arguments().iter().enumerate() {
        let Some(entries) = row_entries(ctx, row)? else {
            return Err(Error::new(
                ErrorKind::InvalidArgument {
                    parameter: "rows".into(),
                },
                "each row of a matrix must be a list of entries",
            ));
        };
        if packed && entries.len() != index + 1 {
            return Err(Error::new(
                ErrorKind::ShapeMismatch,
                "packed symmetric matrix rows must have lengths 1, 2, …, n",
            ));
        }
        if !packed && width.is_some_and(|width| width != entries.len()) {
            return Err(Error::new(
                ErrorKind::ShapeMismatch,
                "the rows of a matrix must all have the same length",
            ));
        }
        width = Some(entries.len());
        for &entry in entries {
            let entry_facts = ctx.facts(entry)?;
            if entry_facts.domain.shape.is_some() {
                return Err(Error::new(
                    ErrorKind::InvalidArgument {
                        parameter: "rows".into(),
                    },
                    "matrix entries must be scalars; block matrices are not supported yet",
                ));
            }
        }
    }
    Ok(RuleOutcome::Keep)
}

/// Shape `[rows, columns]`; entries' common standard domain; never scalar.
fn facts(ctx: &Ctx<'_>, _: FunctionId, rows: &[Expr]) -> Facts {
    infer(ctx, rows, false).unwrap_or_default()
}

fn facts_symmetric(ctx: &Ctx<'_>, _: FunctionId, rows: &[Expr]) -> Facts {
    infer(ctx, rows, true).unwrap_or_default()
}

fn infer(ctx: &Ctx<'_>, rows: &[Expr], packed: bool) -> Result<Facts, Error> {
    let empty = if packed {
        None
    } else {
        empty_width(ctx, rows)?
    };
    let rows = if empty.is_some() { &[] } else { rows };
    let mut columns = empty.unwrap_or(0);
    let mut common = u16::MAX;
    for &row in rows {
        let entries = row_entries(ctx, row)?.unwrap_or(&[]);
        columns = entries.len();
        for &entry in entries {
            common &= standard_closure(ctx.facts(entry)?.domain.standard.0);
        }
    }
    if rows.is_empty() || columns == 0 {
        common = 0;
    }
    let shape = Shape(vec![
        ctx.integer(Integer::from_i64(rows.len() as i64))?,
        ctx.integer(Integer::from_i64(columns as i64))?,
    ]);
    let mut result = Facts::default();
    result.domain.shape = Some(shape);
    result.domain.standard = StandardDomain(common);
    // Not SCALAR: matrices do not commute under multiplication.
    result.bits = FactBits(0);
    Ok(result)
}

/// A standard-domain flag set closed upward (an integer is also rational,
/// real, and complex), so intersecting entries keeps the common superset.
fn standard_closure(flags: u16) -> u16 {
    let mut closed = flags;
    // This runs once per entry. Propagate flags in inclusion order,
    // without constructing and walking the chain for every scalar.
    if closed & StandardDomain::NATURALS != 0 {
        closed |= StandardDomain::INTEGERS;
    }
    if closed & StandardDomain::INTEGERS != 0 {
        closed |= StandardDomain::RATIONALS;
    }
    if closed & StandardDomain::RATIONALS != 0 {
        closed |= StandardDomain::REALS;
    }
    if closed & StandardDomain::REALS != 0 {
        closed |= StandardDomain::COMPLEXES | StandardDomain::EXTENDED_REALS;
    }
    if closed & StandardDomain::COMPLEXES != 0 {
        closed |= StandardDomain::EXTENDED_COMPLEXES;
    }
    closed
}

/// Builds the explicit matrix with these entries, row-major.
pub(crate) fn build(
    ctx: &Ctx<'_>,
    rows: usize,
    columns: usize,
    entries: &[Expr],
) -> Result<Expr, Error> {
    if rows == 0 && columns > 0 {
        let width = ctx.integer(Integer::from_u64(columns as u64))?;
        return ctx.construct(matrix_function(ctx)?, &[width]);
    }
    let mut row_tuples = Vec::with_capacity(rows);
    for row in 0..rows {
        let slice = &entries[row * columns..(row + 1) * columns];
        row_tuples.push(ctx.construct_builtin(BuiltinFunction::Tuple, slice)?);
    }
    ctx.construct(matrix_function(ctx)?, &row_tuples)
}
