//! Approximate LLL chooses integer row operations; it proves nothing. The
//! caller bounds pairings exactly and reverses those operations exactly.

use verin_execution::Run;

use crate::PolynomialError;

pub(super) struct Basis {
    pub rows: Vec<Vec<i128>>,
    // Only the original factor pairings are needed, not the appended trace
    // coordinates. The inverse row operations change columns, so store them
    // contiguously.
    pub inverse_columns: Vec<Vec<i128>>,
}

impl Basis {
    pub(super) fn new(rows: Vec<Vec<i128>>, factors: usize) -> Self {
        let mut inverse_columns = vec![vec![0; factors]; rows.len()];
        for (i, col) in inverse_columns[..factors].iter_mut().enumerate() {
            col[i] = 1;
        }
        Self {
            rows,
            inverse_columns,
        }
    }

    fn add_multiple(&mut self, dst: usize, src: usize, q: i64) -> Option<()> {
        let (lo, hi) = self.rows.split_at_mut(dst);
        for (a, b) in hi[0].iter_mut().zip(&lo[src]) {
            *a = a.checked_sub(scaled(*b, q)?)?;
        }
        // B' = (I − q E_dst,src) B, so U'⁻¹ = U⁻¹ (I + q E_dst,src).
        let (lo, hi) = self.inverse_columns.split_at_mut(dst);
        for (a, b) in lo[src].iter_mut().zip(&hi[0]) {
            *a = a.checked_add(scaled(*b, q)?)?;
        }
        Some(())
    }

    pub(super) fn reduce(&mut self, run: &Run) -> Result<bool, PolynomialError> {
        let n = self.rows.len();
        let mut mu = vec![vec![0.0; n]; n];
        let mut length = vec![0.0; n];
        let mut ortho: Vec<Vec<f64>> = Vec::with_capacity(n);
        for (i, row) in self.rows.iter().enumerate() {
            run.check()?;
            let mut v: Vec<_> = row.iter().map(|&x| x as f64).collect();
            for (j, u) in ortho.iter().enumerate() {
                let proj = dot(&v, u) / length[j];
                mu[i][j] = proj;
                for (x, &y) in v.iter_mut().zip(u) {
                    *x -= proj * y;
                }
            }
            length[i] = dot(&v, &v);
            if !length[i].is_finite() || length[i] < 0.000_001 {
                return Ok(false);
            }
            ortho.push(v);
        }
        let mut k = 1;
        let mut remaining = 120 * n * n;
        while k < n && remaining != 0 {
            run.check()?;
            remaining -= 1;
            for j in (0..k).rev() {
                let size = mu[k][j];
                if !size.is_finite() || size.abs() >= (1u64 << 52) as f64 {
                    return Ok(false);
                }
                if size.abs() > 0.501 {
                    let q = size.round();
                    if self.add_multiple(k, j, q as i64).is_none() {
                        return Ok(false);
                    }
                    let (earlier, current) = mu.split_at_mut(k);
                    for (x, &y) in current[0][..j].iter_mut().zip(&earlier[j]) {
                        *x -= q * y;
                    }
                    current[0][j] -= q;
                }
            }
            let m = mu[k][k - 1];
            let d = length[k] + m * m * length[k - 1];
            if !d.is_finite() || d < 0.000_001 {
                return Ok(false);
            }
            if d >= 0.78 * length[k - 1] {
                k += 1;
                continue;
            }
            self.rows.swap(k, k - 1);
            self.inverse_columns.swap(k, k - 1);
            let next_m = m * length[k - 1] / d;
            length[k] *= length[k - 1] / d;
            length[k - 1] = d;
            let (left, right) = mu.split_at_mut(k);
            left[k - 1][..k - 1].swap_with_slice(&mut right[0][..k - 1]);
            right[0][k - 1] = next_m;
            for row in &mut mu[k + 1..] {
                let z = row[k];
                row[k] = row[k - 1] - m * z;
                row[k - 1] = z + next_m * row[k];
            }
            k = (k - 1).max(1);
        }
        Ok(true)
    }
}

// The chosen multiplier fits an i64. A product of two i64s fits an
// i128; only wider entries need the full checked multiplication.
fn scaled(value: i128, q: i64) -> Option<i128> {
    if let Ok(value) = i64::try_from(value) {
        Some(i128::from(value) * i128::from(q))
    } else {
        value.checked_mul(i128::from(q))
    }
}

fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b).map(|(x, y)| x * y).sum()
}
