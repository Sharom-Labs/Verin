//! Generalized eigenspaces and Jordan chains over a residue field.

use verin_kernel::{Error, ErrorKind};

use super::field::{Field, Scalar, Span};
use crate::exact::rational::RationalMatrix;

pub(super) type Matrix = Vec<Vec<Scalar>>;
pub(super) type Chain = Vec<Vec<Scalar>>;

pub(super) fn shifted(matrix: &RationalMatrix, field: &Field<'_>) -> Result<Matrix, Error> {
    let root = field.root()?;
    let n = matrix.rows;
    let mut rows = Vec::with_capacity(n);
    for (i, entries) in matrix.entries.chunks_exact(n.max(1)).enumerate() {
        field.run.check()?;
        let mut row: Vec<_> = entries.iter().cloned().map(Scalar::constant).collect();
        row[i] = row[i].subtract(&root, field.run)?;
        rows.push(row);
    }
    Ok(rows)
}

/// The columns of one chain are in bottom-to-top order, so the associated
/// Jordan block has ones on its superdiagonal.
pub(super) fn jordan_chains(
    field: &Field<'_>,
    shift: &Matrix,
    multiplicity: usize,
    eigenspace: Matrix,
) -> Result<Vec<Chain>, Error> {
    let n = shift.len();
    if eigenspace.len() == multiplicity {
        return Ok(eigenspace.into_iter().map(|v| vec![v]).collect());
    }
    let mut filtration = vec![eigenspace];
    let mut power = shift.clone();
    while filtration
        .last()
        .is_some_and(|basis| basis.len() < multiplicity)
    {
        field.run.check()?;
        if filtration.len() >= multiplicity {
            return Err(inconsistent());
        }
        // Transpose once to collect columns of N times the previous power.
        let columns = (0..n)
            .map(|j| {
                let column: Vec<_> = power.iter().map(|row| row[j].clone()).collect();
                field.apply(shift, &column)
            })
            .collect::<Result<Vec<_>, _>>()?;
        power = (0..n)
            .map(|i| (0..n).map(|j| columns[j][i].clone()).collect())
            .collect();
        let next = field.kernel(&power, n)?;
        if next.len() > multiplicity || filtration.last().is_some_and(|b| b.len() >= next.len()) {
            return Err(inconsistent());
        }
        filtration.push(next);
    }

    // The bottoms of chains of length >= s span N^(s-1) ker(N^s).
    // Start with the longest chains and extend that bottom span at each
    // length. Independence of the bottoms implies independence of every
    // chain vector (apply the highest power of N present in a relation).
    let mut bottoms = Span::new(n);
    let mut chains = Vec::new();
    let mut total = 0;
    for (index, kernel) in filtration.into_iter().enumerate().rev() {
        let length = index + 1;
        for head in kernel {
            field.run.check()?;
            let mut chain = vec![head];
            for _ in 1..length {
                chain.push(field.apply(shift, chain.last().ok_or_else(inconsistent)?)?);
            }
            if bottoms.insert(field, chain.last().ok_or_else(inconsistent)?.clone())? {
                chain.reverse();
                total += chain.len();
                chains.push(chain);
            }
        }
    }
    if total != multiplicity {
        return Err(inconsistent());
    }
    Ok(chains)
}

fn inconsistent() -> Error {
    Error::new(
        ErrorKind::Internal,
        "generalized eigenspace dimension disagrees with the characteristic polynomial",
    )
}
