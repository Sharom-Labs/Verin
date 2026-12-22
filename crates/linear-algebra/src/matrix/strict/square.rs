//! Division-free characteristic coefficients and operations on square matrices.
use super::{Dense, Ring, invalid};
use verin_algebra::CoefficientDomain;
use verin_kernel::{BuiltinFunction as F, Error, Expr, Integer, NodeView, StandardDomain, Truth};

impl Ring<'_, '_> {
    /// Berkowitz, in the declared ring (including small characteristic).
    pub(super) fn characteristic(&self, a: &Dense) -> Result<Vec<Expr>, Error> {
        let mut coefficients = vec![self.one];
        for start in (0..a.rows).rev() {
            self.ctx.check()?;
            let inner = a.rows - start - 1;
            let mut column = vec![self.one, self.neg(a.entry(start, start))?];
            let mut v: Vec<_> = (start + 1..a.rows).map(|i| a.entry(i, start)).collect();
            for power in 0..inner {
                let dot = |row| {
                    v.iter().enumerate().try_fold(self.zero, |total, (j, &x)| {
                        self.add(total, self.mul(a.entry(row, start + 1 + j), x)?)
                    })
                };
                column.push(self.neg(dot(start)?)?);
                if power + 1 < inner {
                    v = (start + 1..a.rows).map(dot).collect::<Result<_, _>>()?;
                }
            }
            let mut next = Vec::new();
            for row in 0..column.len() {
                self.ctx.check()?;
                next.push(
                    coefficients
                        .iter()
                        .take(row + 1)
                        .enumerate()
                        .try_fold(self.zero, |total, (i, &c)| {
                            self.add(total, self.mul(c, column[row - i])?)
                        })?,
                );
            }
            coefficients = next;
        }
        Ok(coefficients)
    }
    pub(super) fn det(&self, a: &Dense) -> Result<Expr, Error> {
        let c = self.characteristic(a)?[a.rows];
        if a.rows.is_multiple_of(2) {
            Ok(c)
        } else {
            self.neg(c)
        }
    }
    pub(super) fn invertibility(&self, a: &Dense, guards: &[Expr]) -> Result<Truth, Error> {
        if !a.is_square() {
            return Ok(Truth::False);
        }
        let determinant = self.det(a)?;
        if self.is_zero(determinant)? {
            return Ok(Truth::False);
        }
        let status =
            crate::operations::inverse::determinant_nonzero(self.ctx, determinant, guards)?;
        if status == Truth::False {
            return Ok(status);
        }
        match self.coeff {
            Some(CoefficientDomain::Standard(StandardDomain::INTEGERS)) => {
                // Over Integers, a nonzero determinant is not enough.
                Ok(match self.ctx.view(determinant)? {
                    NodeView::Integer(n) if n.abs() == Integer::ONE => Truth::True,
                    NodeView::Integer(_) => Truth::False,
                    _ => Truth::Unknown,
                })
            }
            Some(_) => Ok(status), // the other supported coefficient domains are fields
            None if determinant == self.one || determinant == self.neg(self.one)? => {
                Ok(Truth::True)
            }
            None => Ok(Truth::Unknown),
        }
    }
    pub(super) fn cofactor(&self, a: &Dense, i: usize, j: usize) -> Result<Expr, Error> {
        let entries = (0..a.rows)
            .filter(|&r| r != i)
            .flat_map(|r| {
                (0..a.columns)
                    .filter(move |&k| k != j)
                    .map(move |k| a.entry(r, k))
            })
            .collect();
        let d = self.det(&Dense {
            rows: a.rows - 1,
            columns: a.columns - 1,
            entries,
        })?;
        if (i + j).is_multiple_of(2) {
            Ok(d)
        } else {
            self.neg(d)
        }
    }
    pub(super) fn adjugate(&self, a: &Dense) -> Result<Dense, Error> {
        let cs = self.characteristic(a)?;
        self.adjugate_from(a, &cs)
    }
    fn adjugate_from(&self, a: &Dense, cs: &[Expr]) -> Result<Dense, Error> {
        let n = a.rows;
        let mut b = self.identity(n);
        for &c in cs.iter().take(n).skip(1) {
            b = self.product(a, &b)?;
            for i in 0..n {
                b.entries[i * (n + 1)] = self.add(b.entry(i, i), c)?;
            }
        }
        if n.is_multiple_of(2) {
            for e in &mut b.entries {
                *e = self.neg(*e)?;
            }
        }
        Ok(b)
    }
    pub(super) fn inverse(&self, a: &Dense) -> Result<Dense, Error> {
        let cs = self.characteristic(a)?;
        let det = if a.rows.is_multiple_of(2) {
            cs[a.rows]
        } else {
            self.neg(cs[a.rows])?
        };
        let reciprocal = self.divide(self.one, det)?;
        self.scale(self.adjugate_from(a, &cs)?, reciprocal)
    }
    pub(super) fn exp(&self, a: &Dense) -> Result<Dense, Error> {
        let mut result = self.identity(a.rows);
        let mut power = self.identity(a.rows);
        if matches!(self.coeff,Some(verin_algebra::CoefficientDomain::Standard(flag)) if flag==verin_kernel::StandardDomain::REALS||flag==verin_kernel::StandardDomain::COMPLEXES)
            && (0..a.rows)
                .all(|i| (0..a.columns).all(|j| i == j || self.is_zero(a.entry(i, j)) == Ok(true)))
        {
            for i in 0..a.rows {
                result.entries[i * (a.rows + 1)] =
                    self.coefficient(self.ctx.construct_builtin(F::Exp, &[a.entry(i, i)])?)?;
            }
            return Ok(result);
        }
        // A terminating series is defined only if the needed factorials
        // are invertible in the ring. Never return a truncated series.
        let mut factorial = self.one;
        for k in 1..=a.rows {
            power = self.product(&power, a)?;
            if power.entries.iter().all(|&e| self.is_zero(e) == Ok(true)) {
                return Ok(result);
            }
            factorial = self.mul(factorial, self.integer(k)?)?;
            let term = self.scale(
                power.clone(),
                self.divide(self.one, factorial).map_err(|_| {
                    invalid(
                        "entry_domain",
                        "the matrix exponential needs factorials invertible in its entry ring",
                    )
                })?,
            )?;
            result = self.sum(&result, &term)?;
        }
        if a.rows == 0 {
            return Ok(result);
        }
        Err(invalid(
            "entry_domain",
            "cannot represent this matrix exponential in its entry ring",
        ))
    }
}
