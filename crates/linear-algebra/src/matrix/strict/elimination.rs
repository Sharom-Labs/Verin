//! Gaussian elimination with pivots invertible in the chosen entry ring.
use super::{Dense, Ring, integer_value, invalid, shapes};
use verin_kernel::{BuiltinFunction as F, Ctx, Error, ErrorKind, Expr, Value};

impl Ring<'_, '_> {
    fn reduce(&self, mut a: Dense, limit: usize) -> Result<(Dense, Vec<usize>), Error> {
        let mut pivots = Vec::new();
        for j in 0..limit {
            self.ctx.check()?;
            let row = pivots.len();
            if row == a.rows {
                break;
            }
            let mut pivot = None;
            let mut uncertain = false;
            for i in row..a.rows {
                let v = a.entry(i, j);
                if self.known_nonzero(v)? {
                    match self.divide(self.one, v) {
                        Ok(inverse) => {
                            pivot = Some((i, inverse));
                            break;
                        }
                        Err(e) if matches!(e.kind, ErrorKind::InvalidArgument { .. }) => {
                            uncertain = true
                        }
                        Err(e) => return Err(e),
                    }
                } else if !self.is_zero(v)? {
                    uncertain = true;
                }
            }
            let Some((i, inverse)) = pivot else {
                if uncertain {
                    return Err(invalid(
                        "entry_domain",
                        "elimination needs a provably invertible pivot in this entry ring",
                    ));
                }
                continue;
            };
            for k in j..a.columns {
                a.entries.swap(i * a.columns + k, row * a.columns + k);
                a.entries[row * a.columns + k] = self.mul(a.entry(row, k), inverse)?;
            }
            for l in 0..a.rows {
                if l == row {
                    continue;
                }
                let c = a.entry(l, j);
                if self.is_zero(c)? {
                    continue;
                }
                for k in j..a.columns {
                    self.ctx.check()?;
                    a.entries[l * a.columns + k] =
                        self.sub(a.entry(l, k), self.mul(c, a.entry(row, k))?)?;
                }
            }
            pivots.push(j);
        }
        Ok((a, pivots))
    }
    pub(super) fn reduction(
        &self,
        op: &str,
        a: &Dense,
        guards: &[verin_kernel::Expr],
    ) -> Result<Value, Error> {
        // The rank of an integer matrix is its rank over the fraction field.
        if matches!(op, "rank" | "pivot_columns")
            && matches!(
                self.coeff,
                Some(verin_algebra::CoefficientDomain::Standard(
                    verin_kernel::StandardDomain::INTEGERS
                ))
            )
        {
            let reduced = crate::operations::reduction::reduce(self.ctx, a, false)?;
            if !reduced.guards().is_empty() {
                return Err(invalid(
                    "entry_domain",
                    "rank depends on unresolved entry values",
                ));
            }
            return Ok(if op == "rank" {
                integer_value(reduced.pivots().len())
            } else {
                Value::List(
                    reduced
                        .pivots()
                        .iter()
                        .copied()
                        .map(integer_value)
                        .collect(),
                )
            });
        }
        let (reduced, pivots) = self.reduce(a.clone(), a.columns)?;
        match op {
            "row_reduce" => crate::operations::parameter_cases::row_reduction(
                self.ctx,
                self.build(&reduced)?,
                &pivots,
                guards,
            )
            .map(Value::Expr),
            "echelon_form" => self.result(&reduced, guards),
            "rank" => Ok(integer_value(pivots.len())),
            "pivot_columns" => Ok(Value::List(pivots.into_iter().map(integer_value).collect())),
            _ => {
                let basis = match op {
                    "row_space" => (0..pivots.len())
                        .map(|i| Dense {
                            rows: 1,
                            columns: a.columns,
                            entries: reduced.entries[i * a.columns..(i + 1) * a.columns].to_vec(),
                        })
                        .collect::<Vec<_>>(),
                    "column_space" => pivots
                        .iter()
                        .map(|&j| Dense {
                            rows: a.rows,
                            columns: 1,
                            entries: (0..a.rows).map(|i| a.entry(i, j)).collect(),
                        })
                        .collect(),
                    _ => {
                        let mut basis = Vec::new();
                        for j in (0..a.columns).filter(|j| !pivots.contains(j)) {
                            let mut entries = vec![self.zero; a.columns];
                            entries[j] = self.one;
                            for (i, &pivot) in pivots.iter().enumerate() {
                                entries[pivot] = self.neg(reduced.entry(i, j))?;
                            }
                            basis.push(Dense {
                                rows: a.columns,
                                columns: 1,
                                entries,
                            });
                        }
                        basis
                    }
                };
                Ok(Value::List(
                    basis
                        .iter()
                        .map(|d| self.result(d, guards))
                        .collect::<Result<_, _>>()?,
                ))
            }
        }
    }
    pub(super) fn solve(&self, a: &Dense, b: &Dense) -> Result<Dense, Error> {
        if a.rows != b.rows {
            return Err(shapes());
        }
        if a.is_square() {
            let det = self.det(a)?;
            if self.known_nonzero(det)? {
                let mut result = self.product(&self.adjugate(a)?, b)?;
                for value in &mut result.entries {
                    *value = self.divide(*value, det)?;
                }
                return Ok(result);
            }
        }
        let mut entries = Vec::new();
        for i in 0..a.rows {
            entries.extend_from_slice(&a.entries[i * a.columns..(i + 1) * a.columns]);
            entries.extend_from_slice(&b.entries[i * b.columns..(i + 1) * b.columns]);
        }
        let (d, pivots) = self.reduce(
            Dense {
                rows: a.rows,
                columns: a.columns + b.columns,
                entries,
            },
            a.columns,
        )?;
        for i in pivots.len()..a.rows {
            for j in a.columns..d.columns {
                if self.known_nonzero(d.entry(i, j))? {
                    return Err(Error::new(
                        ErrorKind::Undefined { condition: None },
                        "the system has no solution in the entry ring",
                    ));
                }
                if !self.is_zero(d.entry(i, j))? {
                    return Err(invalid(
                        "entry_domain",
                        "consistency depends on unresolved entry values",
                    ));
                }
            }
        }
        if pivots.len() != a.columns {
            return Err(invalid(
                "entry_domain",
                "this system has free variables; a parameterized solution in the entry ring is not yet representable",
            ));
        }
        let entries = (0..a.columns)
            .flat_map(|i| {
                (a.columns..d.columns).map({
                    let d = &d;
                    move |j| d.entry(i, j)
                })
            })
            .collect();
        Ok(Dense {
            rows: a.columns,
            columns: b.columns,
            entries,
        })
    }
}

/// Decide membership in a previously computed unit-pivot span. Eliminate
/// only the basis columns so a nonunit residue in the candidate does not
/// require division (for example, an integer 2 outside the span).
pub(crate) fn span_condition(
    ctx: &Ctx<'_>,
    domain: Expr,
    mut augmented: Dense,
) -> Result<Expr, Error> {
    let ring = Ring::new(ctx, domain)?;
    for entry in &mut augmented.entries {
        *entry = ring.coefficient(*entry)?;
    }
    let candidate = augmented.columns - 1;
    let (reduced, pivots) = ring.reduce(augmented, candidate)?;
    let conditions = (pivots.len()..reduced.rows)
        .map(|row| ctx.construct_builtin(F::Equal, &[reduced.entry(row, candidate), ring.zero]))
        .collect::<Result<Vec<_>, _>>()?;
    ctx.construct_builtin(F::And, &conditions)
}
