//! The search for the constants of a family that goes through given data.

use super::{Complex, Point, evaluate};
use crate::engine::{Ctx, Expr};
use crate::random::Random;

/// A common real zero of `functions` in `unknowns`, by Newton's method from
/// random starts.
pub fn zero_of(
    functions: &dyn Fn(&Point) -> Option<Vec<f64>>,
    unknowns: &[Expr],
    at: &Point,
    random: &mut Random,
    starts: usize,
) -> Option<Point> {
    let n = unknowns.len();
    for _ in 0..starts {
        let mut point = at.clone();
        // Starts of very different sizes.
        let scale = [0.001, 0.1, 1.0, 1.0, 10.0, 200.0, 2000.0][random.below(7)];
        for &unknown in unknowns {
            point.set(unknown, Complex::real(scale * random.coordinate()));
        }
        let norm = |values: &[f64]| values.iter().map(|v| v * v).sum::<f64>();
        let Some(mut values) = functions(&point) else {
            continue;
        };
        for _ in 0..40 {
            if norm(&values) < 1e-22 {
                return Some(point);
            }
            let here: Vec<f64> = unknowns.iter().map(|u| point.get(*u).unwrap().0).collect();
            // Gauss-Newton: (JᵀJ) d = -Jᵀ f
            let mut columns = Vec::new();
            for (unknown, value) in unknowns.iter().zip(&here) {
                let h = 1e-6 * (1.0 + value.abs());
                let column = functions(&point.with(&[(*unknown, value + h)])).map(|moved| {
                    moved
                        .iter()
                        .zip(&values)
                        .map(|(a, b)| (a - b) / h)
                        .collect::<Vec<_>>()
                });
                columns.push(column);
            }
            let Some(columns) = columns.into_iter().collect::<Option<Vec<_>>>() else {
                break;
            };
            let dot = |a: &[f64], b: &[f64]| a.iter().zip(b).map(|(a, b)| a * b).sum::<f64>();
            let mut matrix: Vec<Vec<f64>> = (0..n)
                .map(|i| {
                    let mut row: Vec<f64> = (0..n).map(|j| dot(&columns[i], &columns[j])).collect();
                    row.push(-dot(&columns[i], &values));
                    row
                })
                .collect();
            let Some(step) = linear_solution(&mut matrix) else {
                break;
            };
            let mut factor = 1.0;
            let mut moved = None;
            while factor > 1e-4 {
                let next: Vec<(Expr, f64)> = unknowns
                    .iter()
                    .zip(here.iter().zip(&step))
                    .map(|(u, (v, d))| (*u, v + factor * d))
                    .collect();
                let next = point.with(&next);
                if let Some(found) = functions(&next)
                    && norm(&found) < norm(&values)
                {
                    moved = Some((next, found));
                    break;
                }
                factor /= 2.0;
            }
            match moved {
                Some((next, found)) => (point, values) = (next, found),
                None => break,
            }
        }
        if norm(&values) < 1e-16 {
            return Some(point);
        }
    }
    None
}

fn linear_solution(rows: &mut [Vec<f64>]) -> Option<Vec<f64>> {
    let n = rows.len();
    for column in 0..n {
        let pivot =
            (column..n).max_by(|a, b| rows[*a][column].abs().total_cmp(&rows[*b][column].abs()))?;
        rows.swap(column, pivot);
        if rows[column][column].abs() < 1e-300 {
            return None;
        }
        let first = rows[column].clone();
        for row in rows.iter_mut().skip(column + 1) {
            let factor = row[column] / first[column];
            for (entry, other) in row.iter_mut().zip(&first) {
                *entry -= factor * other;
            }
        }
    }
    let mut solution = vec![0.0; n];
    for row in (0..n).rev() {
        let known: f64 = (row + 1..n).map(|j| rows[row][j] * solution[j]).sum();
        solution[row] = (rows[row][n] - known) / rows[row][row];
    }
    Some(solution)
}

pub fn root(
    ctx: &Ctx<'_>,
    zeros: &[Expr],
    unknowns: &[Expr],
    at: &Point,
    random: &mut Random,
    starts: usize,
) -> Option<Point> {
    let functions = |point: &Point| {
        let mut values = Vec::new();
        for zero in zeros {
            let value = evaluate(ctx, *zero, point).ok()?;
            values.push(value.0);
            if value.1.abs() > 1e-9 {
                return None;
            }
        }
        Some(values)
    };
    zero_of(&functions, unknowns, at, random, starts)
}

/// A zero of all `functions` in one unknown, by bisection of the first one
/// between the points of a grid in all orders of magnitude.
pub fn scanned(
    functions: &dyn Fn(&Point) -> Option<Vec<f64>>,
    unknown: Expr,
    at: &Point,
) -> Option<Point> {
    // Half powers of ten first, and where they miss a root eight steps for
    // each power.
    let coarse = scanned_on(
        (-60..280).map(|k| f64::from(k) / 2.0),
        functions,
        unknown,
        at,
    );
    coarse.or_else(|| {
        scanned_on(
            (-120..240).map(|k| f64::from(k) / 8.0),
            functions,
            unknown,
            at,
        )
    })
}

fn scanned_on(
    powers: impl Iterator<Item = f64>,
    functions: &dyn Fn(&Point) -> Option<Vec<f64>>,
    unknown: Expr,
    at: &Point,
) -> Option<Point> {
    let value = |c: f64| functions(&at.with(&[(unknown, c)]));
    let positive: Vec<f64> = powers.map(|k| 10f64.powf(k)).collect();
    let grid = positive.iter().rev().map(|c| -c);
    let grid = grid.chain([0.0]).chain(positive.iter().copied());
    // The second number is an imaginary part: the value is none of a real
    // solution there.
    let first = |c: f64| {
        value(c)
            .filter(|values| values[1].abs() < 1e-9 * (1.0 + values[0].abs()))
            .map(|values| values[0])
    };
    let is_root = |c: f64| value(c).is_some_and(|values| values.iter().all(|v| v.abs() < 1e-5));
    let mut before: Option<(f64, Option<f64>)> = None;
    let mut last = [None; 2];
    for c in grid {
        let here = (c, first(c));
        if let [Some(a), Some(b)] = last
            && let Some(value) = here.1
            && let Some(root) = beside_a_pole([a, b, (c, value)], &first)
            && is_root(root)
        {
            return Some(at.with(&[(unknown, root)]));
        }
        last = [last[1], here.1.map(|value| (c, value))];
        let bracket = match before {
            Some((low, Some(a))) if here.1.is_some_and(|b| (a > 0.0) != (b > 0.0)) => {
                Some((low, c, a))
            }
            Some(before) => edge(&first, before, here),
            None => None,
        };
        before = Some(here);
        let Some((mut low, mut high, sign)) = bracket else {
            continue;
        };
        for _ in 0..90 {
            let middle = (low + high) / 2.0;
            match first(middle) {
                Some(value) if (value > 0.0) == (sign > 0.0) => low = middle,
                _ => high = middle,
            }
        }
        for c in [low, high] {
            if is_root(c) {
                return Some(at.with(&[(unknown, c)]));
            }
        }
    }
    None
}

/// A zero between three points that a pole beside it may hide from their
/// signs: of the function `(a c + b)/(c + d)` with the same values.
fn beside_a_pole(
    mut points: [(f64, f64); 3],
    function: &dyn Fn(f64) -> Option<f64>,
) -> Option<f64> {
    let (low, high) = (points[0].0, points[2].0);
    for _ in 0..8 {
        let [(a, fa), (b, fb), (c, fc)] = points;
        let ratio = fb * (fa - fc) * (a - b) / (fc * (fa - fb) * (a - c));
        let root = (b - ratio * c) / (1.0 - ratio);
        if !(low < root && root < high) {
            return None;
        }
        let value = function(root)?;
        if value.abs() < 1e-9 {
            return Some(root);
        }
        points = [(b, fb), (c, fc), (root, value)];
    }
    None
}

/// Between a point where a function has a value and one where it has none:
/// two points with values of different signs on the way to the edge, and
/// the first value.
fn edge(
    function: &dyn Fn(f64) -> Option<f64>,
    one: (f64, Option<f64>),
    other: (f64, Option<f64>),
) -> Option<(f64, f64, f64)> {
    let (inside, sign, mut outside) = match (one, other) {
        ((c, Some(value)), (d, None)) | ((d, None), (c, Some(value))) => (c, value, d),
        _ => return None,
    };
    let mut last = inside;
    for _ in 0..50 {
        let middle = (last + outside) / 2.0;
        match function(middle) {
            None => outside = middle,
            Some(value) if (value > 0.0) == (sign > 0.0) => last = middle,
            Some(_) => return Some((last, middle, sign)),
        }
    }
    None
}
