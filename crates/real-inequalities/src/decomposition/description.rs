//! A quantifier-free formula for the cells that hold, from the signs of the
//! projection factors.

use std::collections::HashMap;

use crate::decomposition::{FreeCell, Projection};
use crate::formula::Formula;
use crate::limits::{Stop, Work};
use crate::sign_set::SignSet;

/// One factor with the signs asked of it, by its place in the flat list.
type Literal = (usize, SignSet);

/// A formula that holds on exactly the cells that hold, or `None` when two
/// cells with the same signs differ in truth (then more polynomials are
/// needed).
///
/// Every point of the space lies in one of the cells, so a condition on the
/// factors is right as soon as it separates the cells listed. Each
/// conjunction starts from all signs of one cell; conditions are dropped and
/// then widened as long as no cell that fails satisfies it.
pub(crate) fn describe(
    projection: &Projection,
    free: usize,
    cells: &[FreeCell],
    work: &Work<'_>,
) -> Result<Option<Formula>, Stop> {
    let mut factors = Vec::new();
    for level in &projection.levels[..free] {
        factors.extend(level.iter());
    }
    let signature =
        |cell: &FreeCell| -> Vec<i32> { cell.signs.iter().take(free).flatten().copied().collect() };
    let mut truth: HashMap<Vec<i32>, bool> = HashMap::new();
    let mut holding: Vec<Vec<i32>> = Vec::new();
    let mut failing: Vec<Vec<i32>> = Vec::new();
    for cell in cells {
        let signs = signature(cell);
        match truth.get(&signs) {
            Some(known) if *known == cell.holds => continue,
            Some(_) => return Ok(None),
            None => {}
        }
        truth.insert(signs.clone(), cell.holds);
        if cell.holds {
            holding.push(signs);
        } else {
            failing.push(signs);
        }
    }
    if failing.is_empty() {
        return Ok(Some(Formula::from_bool(!holding.is_empty())));
    }
    // Try to drop the most complicated factors first.
    let mut order: Vec<usize> = (0..factors.len()).collect();
    order.sort_by_key(|&index| {
        let factor = factors[index];
        std::cmp::Reverse((factor.total_degree(), factor.terms().len()))
    });
    let mut covered = vec![false; holding.len()];
    let mut parts = Vec::new();
    for index in 0..holding.len() {
        work.run().check()?;
        if covered[index] {
            continue;
        }
        // Each factor is dropped or widened by a look at all cells that fail.
        work.polynomials((8 * (failing.len() + holding.len()) * factors.len()) as u64)?;
        let mut literals: Vec<Literal> = order
            .iter()
            .map(|&factor| (factor, SignSet::of(holding[index][factor])))
            .collect();
        let mut place = 0;
        while place < literals.len() {
            let literal = literals.remove(place);
            if failing.iter().any(|signs| satisfies(signs, &literals)) {
                literals.insert(place, literal);
                place += 1;
            }
        }
        for place in 0..literals.len() {
            for sign in [0, 1, -1] {
                let old = literals[place].1;
                literals[place].1 = old.union(SignSet::of(sign));
                if failing.iter().any(|signs| satisfies(signs, &literals)) {
                    literals[place].1 = old;
                }
            }
        }
        for (signs, done) in holding.iter().zip(covered.iter_mut()) {
            *done = *done || satisfies(signs, &literals);
        }
        let mut conditions = Vec::with_capacity(literals.len());
        for (factor, signs) in literals {
            conditions.push(Formula::sign(factors[factor], signs, work.run())?);
        }
        parts.push(Formula::all(conditions));
    }
    Ok(Some(Formula::any(parts)))
}

fn satisfies(signs: &[i32], literals: &[Literal]) -> bool {
    literals
        .iter()
        .all(|&(factor, wanted)| wanted.contains(signs[factor]))
}
