//! Eigenspaces of triangular matrices and matrices with a quadratic
//! characteristic polynomial. Equality of eigenvalues and rank of
//! `A - λI` are tested independently: either can change on specialization.

use verin_core_functions::border::{Cases, keeping_cases};
use verin_kernel::{
    BuiltinFunction as F, Ctx, Error, ErrorKind, Expr, FactBits, StandardDomain, Truth, Value,
};

use super::{eigenspace, sequence, singular, source};
use crate::matrix::{Dense, read_dense};
use crate::operations::{parameter_cases, reduction::Reduced};
use crate::symbolic::{
    expand, integer, is_zero,
    reduction_cases::{ReductionCases, consistent},
    subtract,
};

#[derive(Clone)]
struct Group {
    root: Expr,
    multiplicity: usize,
}

#[derive(Clone)]
struct Partition {
    groups: Vec<Group>,
    guards: Vec<Expr>,
}

/// Structural proofs that do not require deciding every parameter case.
pub(super) fn diagonalizable(ctx: &Ctx<'_>, a: &Dense) -> Result<Truth, Error> {
    let mut real_symmetric = true;
    for &entry in &a.entries {
        ctx.check()?;
        let facts = ctx.facts(entry)?;
        if !facts.is_finite_scalar() {
            return Ok(Truth::Unknown);
        }
        real_symmetric &= facts.domain.standard.contains(StandardDomain::REALS);
    }
    let (mut upper, mut lower, mut off_diagonal_nonzero) = (true, true, false);
    for i in 1..a.rows {
        ctx.check()?;
        for j in 0..i {
            let (b, c) = (a.entry(i, j), a.entry(j, i));
            let b_facts = ctx.facts(b)?.bits;
            let c_facts = ctx.facts(c)?.bits;
            upper &= b_facts.contains(FactBits::ZERO);
            lower &= c_facts.contains(FactBits::ZERO);
            off_diagonal_nonzero |= (b_facts.0 | c_facts.0) & FactBits::NONZERO != 0;
            real_symmetric &= b == c;
        }
    }
    if upper && lower || real_symmetric {
        return Ok(Truth::True);
    }
    if !upper && !lower {
        if a.rows == 2 {
            // A complex 2×2 matrix with distinct roots has a basis. With
            // a double root it has a basis only if it is scalar.
            let delta = expand(ctx, discriminant(ctx, a)?)?;
            let facts = ctx.facts(delta)?.bits;
            if facts.contains(FactBits::NONZERO) {
                return Ok(Truth::True);
            }
            if facts.contains(FactBits::ZERO) && off_diagonal_nonzero {
                return Ok(Truth::False);
            }
        }
        return Ok(Truth::Unknown);
    }
    // A triangular matrix with distinct diagonal entries has n distinct
    // eigenvalues. With just one eigenvalue it is diagonalizable only if
    // it is already a scalar matrix.
    let (mut all_distinct, mut all_equal) = (true, true);
    for i in 1..a.rows {
        ctx.check()?;
        for j in 0..i {
            let delta = subtract(ctx, a.entry(i, i), a.entry(j, j))?;
            let facts = normalized_zero_facts(ctx, delta)?;
            all_distinct &= facts.contains(FactBits::NONZERO);
            all_equal &= facts.contains(FactBits::ZERO);
            if !all_distinct && !all_equal {
                return if a.rows == 3 {
                    triangular_repeated_root(ctx, a, upper)
                } else {
                    Ok(Truth::Unknown)
                };
            }
        }
    }
    Ok(if all_distinct {
        Truth::True
    } else if all_equal && off_diagonal_nonzero {
        Truth::False
    } else {
        Truth::Unknown
    })
}

pub(super) enum SquareRelation {
    Idempotent,
    ScalarSquare(Expr),
}

/// A uniform annihilating relation in the finite entry domain.
pub(super) fn square_relation(ctx: &Ctx<'_>, a: &Dense) -> Result<Option<SquareRelation>, Error> {
    // This fallback is cubic; keep it to bounded dense symbolic problems.
    if !a.is_square() || !(3..=8).contains(&a.rows) {
        return Ok(None);
    }
    for &entry in &a.entries {
        ctx.check()?;
        let facts = ctx.facts(entry)?;
        if !facts.is_finite_scalar() {
            return Ok(None);
        }
    }
    let Some(square) = crate::domain::power::power(ctx, a, 2)? else {
        return Ok(None);
    };
    let zero = integer(ctx, 0)?;
    let scalar = square[0];
    let equal = |left, right| -> Result<bool, Error> {
        Ok(left == right
            || normalized_zero_facts(ctx, subtract(ctx, left, right)?)?.contains(FactBits::ZERO))
    };
    let (mut idempotent, mut scalar_square) = (true, true);
    for (index, (&previous, &computed)) in a.entries.iter().zip(&square).enumerate() {
        ctx.check()?;
        idempotent = idempotent && equal(computed, previous)?;
        let diagonal = index / a.rows == index % a.rows;
        scalar_square = scalar_square && equal(computed, if diagonal { scalar } else { zero })?;
        if !idempotent && !scalar_square {
            return Ok(None);
        }
    }
    Ok(Some(if idempotent {
        SquareRelation::Idempotent
    } else {
        SquareRelation::ScalarSquare(scalar)
    }))
}

/// An idempotent, or a matrix squaring to a nonzero scalar times I, is
/// annihilated by a polynomial with distinct roots. A nonzero matrix
/// squaring to zero instead has a nontrivial Jordan block.
pub(super) fn square_relation_diagonalizable(ctx: &Ctx<'_>, a: &Dense) -> Result<Truth, Error> {
    let scalar = match square_relation(ctx, a)? {
        Some(SquareRelation::Idempotent) => return Ok(Truth::True),
        Some(SquareRelation::ScalarSquare(value)) => value,
        None => return Ok(Truth::Unknown),
    };
    let facts = normalized_zero_facts(ctx, scalar)?;
    if facts.contains(FactBits::NONZERO) {
        return Ok(Truth::True);
    }
    if facts.contains(FactBits::ZERO) {
        for &entry in &a.entries {
            ctx.check()?;
            if ctx.facts(entry)?.bits.contains(FactBits::NONZERO) {
                return Ok(Truth::False);
            }
        }
    }
    Ok(Truth::Unknown)
}

fn normalized_zero_facts(ctx: &Ctx<'_>, value: Expr) -> Result<FactBits, Error> {
    let facts = ctx.facts(value)?.bits;
    if facts.0 & (FactBits::ZERO | FactBits::NONZERO) != 0 {
        return Ok(facts);
    }
    // A difference may only cancel after normalization, e.g. x − (x + 1).
    Ok(ctx.facts(expand(ctx, value)?)?.bits)
}

/// A triangular 3×3 matrix with a double root λ and a simple root μ is
/// diagonalizable exactly when A − λI has rank one. Eliminate the proved
/// nonzero pivot μ − λ. In the resulting 2×2 Schur complement, triangularity
/// and the two zero diagonal entries leave only one possible nonzero entry.
fn triangular_repeated_root(ctx: &Ctx<'_>, a: &Dense, upper: bool) -> Result<Truth, Error> {
    for [i, j, k] in [[0, 1, 2], [0, 2, 1], [1, 2, 0]] {
        let repeat = subtract(ctx, a.entry(i, i), a.entry(j, j))?;
        if !normalized_zero_facts(ctx, repeat)?.contains(FactBits::ZERO) {
            continue;
        }
        let pivot = subtract(ctx, a.entry(k, k), a.entry(i, i))?;
        if !normalized_zero_facts(ctx, pivot)?.contains(FactBits::NONZERO) {
            continue;
        }
        let (row, column) = if upper { (i, j) } else { (j, i) };
        // Test the remaining entry after clearing its nonzero denominator.
        let clear = subtract(
            ctx,
            ctx.multiply(pivot, a.entry(row, column))?,
            ctx.multiply(a.entry(row, k), a.entry(k, column))?,
        )?;
        let facts = normalized_zero_facts(ctx, clear)?;
        return Ok(if facts.contains(FactBits::ZERO) {
            Truth::True
        } else if facts.contains(FactBits::NONZERO) {
            Truth::False
        } else {
            Truth::Unknown
        });
    }
    Ok(Truth::Unknown)
}

fn discriminant(ctx: &Ctx<'_>, a: &Dense) -> Result<Expr, Error> {
    let difference = subtract(ctx, a.entry(0, 0), a.entry(1, 1))?;
    let product = ctx.multiply(a.entry(0, 1), a.entry(1, 0))?;
    ctx.add(
        ctx.multiply(difference, difference)?,
        ctx.multiply(integer(ctx, 4)?, product)?,
    )
}

pub(super) fn roots(ctx: &Ctx<'_>, dense: &Dense) -> Result<Vec<Expr>, Error> {
    for &entry in &dense.entries {
        ctx.check()?;
        if !ctx.facts(entry)?.is_finite_scalar() {
            return Err(Error::new(
                ErrorKind::PrecisionNotReached,
                "the matrix entries must be finite scalars to compute an exact spectrum",
            ));
        }
    }
    let n = dense.rows;
    let mut upper = true;
    let mut lower = true;
    for i in 1..n {
        ctx.check()?;
        for j in 0..i {
            upper &= is_zero(ctx, dense.entry(i, j))?;
            lower &= is_zero(ctx, dense.entry(j, i))?;
        }
    }
    if upper || lower {
        return Ok((0..n).map(|i| dense.entry(i, i)).collect());
    }
    if n == 2 {
        let trace = ctx.add(dense.entry(0, 0), dense.entry(1, 1))?;
        let root = singular::root(ctx, discriminant(ctx, dense)?)?;
        let half = ctx.rational(verin_kernel::Rational::new(
            verin_kernel::Integer::ONE,
            verin_kernel::Integer::from_i64(2),
            ctx.run(),
        )?)?;
        return Ok(vec![
            ctx.multiply(half, ctx.add(trace, root)?)?,
            ctx.multiply(half, subtract(ctx, trace, root)?)?,
        ]);
    }
    Err(Error::new(
        ErrorKind::PrecisionNotReached,
        "no exact symbolic representation of this spectrum is available",
    ))
}

fn possible(ctx: &Ctx<'_>, guards: &[Expr], claim: Expr) -> Result<bool, Error> {
    let mut terms = guards.to_vec();
    terms.push(claim);
    consistent(ctx, integer(ctx, 0)?, &terms)
}

fn shifted_cases(
    ctx: &Ctx<'_>,
    work: &Dense,
    root: Expr,
    guards: &[Expr],
) -> Result<ReductionCases, Error> {
    let mut shifted = work.clone();
    for i in 0..work.rows {
        shifted.entries[i * work.columns + i] = subtract(ctx, shifted.entry(i, i), root)?;
    }
    ReductionCases::new(ctx, &shifted, guards)
}

fn matrices_at(
    ctx: &Ctx<'_>,
    work: &Dense,
    matrix: Expr,
    part: Partition,
    take: usize,
    out: &mut Cases,
) -> Result<(), Error> {
    let Some(first) = part.groups.first() else {
        out.add(ctx, sequence(ctx, &[])?, &part.guards)?;
        return Ok(());
    };
    // Every eigenspace in one answer must use compatible parameter
    // conditions. Walk one path through their reductions at a time.
    let mut pending = vec![shifted_cases(ctx, work, first.root, &part.guards)?];
    let mut seen = Vec::with_capacity(part.groups.len());
    while let Some(cases) = pending.last_mut() {
        ctx.check()?;
        let Some(case) = cases.next_case(ctx)? else {
            pending.pop();
            seen.pop();
            continue;
        };
        if case.pivots.len() == work.columns {
            // λ is a characteristic root, so A − λI cannot have full rank.
            continue;
        }
        let index = seen.len();
        let group = &part.groups[index];
        let reduced = Reduced::Symbolic(case);
        let space = eigenspace(
            ctx,
            matrix,
            group.root,
            group.multiplicity,
            &reduced.null_space(ctx)?,
        )?;
        seen.push(space);
        if let Some(next) = part.groups.get(index + 1) {
            pending.push(shifted_cases(ctx, work, next.root, reduced.guards())?);
        } else {
            out.add(ctx, sequence(ctx, &seen)?, reduced.guards())?;
            if out.count() >= take {
                break;
            }
            seen.pop();
        }
    }
    Ok(())
}

pub(crate) fn cases(ctx: &Ctx<'_>, args: &[Value], take: usize) -> Result<Expr, Error> {
    let values = keeping_cases(ctx, args, |ctx, mut input| {
        let (matrix, guards) = source(ctx, "eigenvectors", input.arguments())?;
        input.require(guards);
        eigenspace_cases(ctx, matrix, input.into_cases(ctx)?, take)
    })?;
    parameter_cases::join_as(ctx, "eigenspace_cases", &values)
}

fn eigenspace_cases(
    ctx: &Ctx<'_>,
    matrix: Expr,
    mut out: Cases,
    take: usize,
) -> Result<Cases, Error> {
    let dense = read_dense(ctx, "eigenvectors", matrix)?;
    let roots = match super::remembered_symbolic_roots(ctx, matrix)? {
        Some(roots) => roots,
        None => roots(ctx, &dense)?,
    };
    let mut pending = vec![(
        0,
        0,
        Partition {
            groups: Vec::new(),
            guards: out.conditions().to_vec(),
        },
    )];
    while let Some((at, candidate, mut part)) = pending.pop() {
        ctx.check()?;
        let Some(&root) = roots.get(at) else {
            matrices_at(ctx, &dense, matrix, part, take, &mut out)?;
            if out.count() >= take {
                break;
            }
            continue;
        };
        let Some(group) = part.groups.get(candidate) else {
            part.groups.push(Group {
                root,
                multiplicity: 1,
            });
            pending.push((at + 1, 0, part));
            continue;
        };
        if root == group.root {
            part.groups[candidate].multiplicity += 1;
            pending.push((at + 1, 0, part));
            continue;
        }
        let equal = ctx.construct_builtin(F::Equal, &[root, group.root])?;
        let different = ctx.construct_builtin(F::NotEqual, &[root, group.root])?;
        let sameness = match verin_core_functions::decide(ctx, equal)? {
            verin_kernel::Truth::True => Some(true),
            verin_kernel::Truth::False => Some(false),
            _ => None,
        };
        if sameness == Some(true) {
            part.groups[candidate].multiplicity += 1;
            pending.push((at + 1, 0, part));
        } else {
            if sameness.is_none() && possible(ctx, &part.guards, equal)? {
                let mut same = part.clone();
                same.guards.push(equal);
                same.groups[candidate].multiplicity += 1;
                pending.push((at + 1, 0, same));
            }
            if sameness == Some(false) || possible(ctx, &part.guards, different)? {
                if sameness.is_none() {
                    part.guards.push(different);
                }
                pending.push((at, candidate + 1, part));
            }
        }
    }
    Ok(out)
}
