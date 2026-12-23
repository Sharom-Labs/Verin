//! The first linear dependence among I, A, A², … over a prime field.

use verin_execution::Run;
use verin_kernel::{Error, ErrorKind};
use verin_number_theory::Modulus;

struct BasisRow {
    pivot: usize,
    power: Vec<u64>,
    relation: Vec<u64>,
}

/// Monic coefficients in descending order. `a` is a square, row-major
/// array of residues in the prime field of `field`.
pub(crate) fn coefficients(
    a: &[u64],
    n: usize,
    field: Modulus,
    run: &Run,
) -> Result<Vec<u64>, Error> {
    let mut power = vec![0; a.len()];
    for i in 0..n {
        power[i * n + i] = 1;
    }
    let mut basis: Vec<BasisRow> = Vec::new();
    for degree in 0..=n {
        run.check()?;
        let mut reduced = power.clone();
        let mut relation = vec![0; degree + 1];
        relation[degree] = 1;
        for row in &basis {
            run.check()?;
            let scale = reduced[row.pivot];
            if scale != 0 {
                subtract_scaled(&mut reduced, &row.power, scale, field);
                subtract_scaled(&mut relation, &row.relation, scale, field);
            }
        }
        let Some(pivot) = reduced.iter().position(|&value| value != 0) else {
            relation.reverse();
            return Ok(relation);
        };
        let inverse = field.inverse(reduced[pivot]).ok_or_else(|| {
            Error::new(
                ErrorKind::Internal,
                "nonunit pivot in prime-field elimination",
            )
        })?;
        for value in reduced.iter_mut().chain(&mut relation) {
            *value = field.multiply(*value, inverse);
        }
        basis.push(BasisRow {
            pivot,
            power: reduced,
            relation,
        });
        if degree != n {
            power = product(&power, a, n, field, run)?;
        }
    }
    Err(Error::new(
        ErrorKind::Internal,
        "no characteristic identity in prime-field elimination",
    ))
}

fn subtract_scaled(dst: &mut [u64], src: &[u64], scale: u64, field: Modulus) {
    for (value, &source) in dst.iter_mut().zip(src) {
        *value = field.subtract(*value, field.multiply(scale, source));
    }
}

fn product(
    left: &[u64],
    right: &[u64],
    n: usize,
    field: Modulus,
    run: &Run,
) -> Result<Vec<u64>, Error> {
    let mut result = vec![0; left.len()];
    for i in 0..n {
        run.check()?;
        for k in 0..n {
            let entry = left[i * n + k];
            if entry != 0 {
                for j in 0..n {
                    let cell = &mut result[i * n + j];
                    *cell = field.add(*cell, field.multiply(entry, right[k * n + j]));
                }
            }
        }
    }
    Ok(result)
}
