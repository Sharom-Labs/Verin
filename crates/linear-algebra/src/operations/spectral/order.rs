//! Selection and ordering of exact eigenvalues. Keep the underlying factor
//! catalog independent from all presentation and filtering choices.

use std::cmp::Ordering;

use verin_algebraic_numbers::{compare_real, real_embedding_count};
use verin_kernel::{
    BuiltinFunction, Ctx, Error, ErrorKind, Expr, Integer, StandardDomain, Truth, Value,
};

use super::core::{Factor, Spectrum};
use crate::operations::invalid;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Key {
    Value,
    Magnitude,
    Real,
    Imaginary,
    Distance(Expr),
}

#[derive(Clone, Copy)]
pub(super) struct Order {
    pub(super) key: Key,
    pub(super) descending: bool,
    pub(super) real_only: bool,
    pub(super) within: Option<Expr>,
}

impl Order {
    pub(super) fn parse(ctx: &Ctx<'_>, options: &[Value]) -> Result<Self, Error> {
        let [over, by, ordered, nearest, within] = options else {
            return Err(Error::new(
                ErrorKind::Internal,
                "malformed spectral options",
            ));
        };
        let optional_expr = |arg: &Value, name| match arg {
            Value::Nothing => Ok(None),
            Value::Expr(e) => Ok(Some(*e)),
            _ => Err(invalid(name, "expected an expression")),
        };
        let real_only = if let Some(set) = optional_expr(over, "over")? {
            let is = |name| -> Result<bool, Error> {
                let Some(function) = ctx.registry().function(name) else {
                    return Ok(false);
                };
                Ok(ctx.construct(function, &[])? == set)
            };
            if is("Reals")? {
                true
            } else if is("Complexes")? {
                false
            } else {
                return Err(invalid("over", "use Reals or Complexes"));
            }
        } else {
            false
        };
        let nearest = optional_expr(nearest, "nearest")?;
        if nearest.is_some()
            && (!matches!(by, Value::Nothing) || !matches!(ordered, Value::Nothing))
        {
            return Err(invalid(
                "nearest",
                "nearest cannot be combined with by or ordered",
            ));
        }
        let key = if let Some(center) = nearest {
            Key::Distance(center)
        } else {
            match by {
                Value::Nothing => Key::Value,
                Value::Text(s) if s == "value" => Key::Value,
                Value::Text(s) if s == "magnitude" => Key::Magnitude,
                Value::Text(s) if s == "real_part" => Key::Real,
                Value::Text(s) if s == "imaginary_part" => Key::Imaginary,
                _ => {
                    return Err(invalid(
                        "by",
                        "use value, magnitude, real_part, or imaginary_part",
                    ));
                }
            }
        };
        let descending = match ordered {
            Value::Nothing => false,
            Value::Text(s) if s == "ascending" => false,
            Value::Text(s) if s == "descending" => true,
            _ => return Err(invalid("ordered", "use ascending or descending")),
        };
        Ok(Self {
            key,
            descending,
            real_only,
            within: optional_expr(within, "within")?,
        })
    }

    pub(super) fn prefix(
        self,
        ctx: &Ctx<'_>,
        spectrum: &Spectrum,
        take: usize,
    ) -> Result<Vec<Expr>, Error> {
        if take == 0 {
            return Ok(Vec::new());
        }
        let real_counts = self.real_counts(ctx, spectrum)?;
        if self.key == Key::Value {
            return self.merge_real_prefix(ctx, &spectrum.factors, &real_counts, take);
        }
        let mut entries = Vec::new();
        for (factor, real) in spectrum.factors.iter().zip(real_counts) {
            let count = if self.real_only {
                real
            } else {
                factor.degree()
            };
            for index in 0..count {
                ctx.run().check()?;
                let root = factor.eigenvalue(ctx, index)?;
                if let Some(set) = self.within
                    && !contains(ctx, set, root)?
                {
                    continue;
                }
                let key = self.score(ctx, factor, real, index, root)?;
                entries.push((key, root, factor.multiplicity));
            }
        }
        // A fallible stable merge sort. Structural order is not a numeric
        // tie-breaker; equal scores preserve the stable factor/index order.
        stable_sort(&mut entries, &|a, b| self.compare(ctx, a.0, b.0))?;
        let mut out = Vec::new();
        for (_, root, m) in entries {
            let append = m.min(take - out.len());
            out.extend(std::iter::repeat_n(root, append));
            if out.len() == take {
                break;
            }
        }
        Ok(out)
    }

    fn real_counts(self, ctx: &Ctx<'_>, spectrum: &Spectrum) -> Result<Vec<usize>, Error> {
        let mut real_counts = Vec::with_capacity(spectrum.factors.len());
        for factor in &spectrum.factors {
            ctx.run().check()?;
            let real = real_embedding_count(ctx, &factor.polynomial)?;
            if self.key == Key::Value && !self.real_only && real != factor.degree() {
                return Err(invalid(
                    "by",
                    "this spectrum is not real; use magnitude, real_part, or imaginary_part",
                ));
            }
            real_counts.push(real);
        }
        Ok(real_counts)
    }

    pub(super) fn length(self, ctx: &Ctx<'_>, spectrum: &Spectrum) -> Result<usize, Error> {
        if !self.real_only && self.key != Key::Value && self.within.is_none() {
            return Ok(spectrum.matrix.rows);
        }
        let counts = self.real_counts(ctx, spectrum)?;
        let mut length = 0;
        for (factor, real_count) in spectrum.factors.iter().zip(counts) {
            let count = if self.real_only {
                real_count
            } else {
                factor.degree()
            };
            if let Some(set) = self.within {
                for index in 0..count {
                    ctx.run().check()?;
                    if contains(ctx, set, factor.eigenvalue(ctx, index)?)? {
                        length += factor.multiplicity;
                    }
                }
            } else {
                length += count * factor.multiplicity;
            }
        }
        Ok(length)
    }

    /// For ordinary real order each factor is already sorted in root index
    /// order. Visit only one active candidate per factor and advance only
    /// the factor whose root was requested.
    fn merge_real_prefix(
        self,
        ctx: &Ctx<'_>,
        factors: &[Factor],
        counts: &[usize],
        take: usize,
    ) -> Result<Vec<Expr>, Error> {
        let mut active = Vec::with_capacity(factors.len());
        for (factor, &count) in factors.iter().zip(counts) {
            active.push(if count == 0 {
                None
            } else {
                let start = if self.descending { count - 1 } else { 0 };
                Some((start, factor.eigenvalue(ctx, start)?))
            });
        }
        let mut out = Vec::new();
        while out.len() < take {
            let mut winner: Option<(usize, usize, Expr)> = None;
            for (factor, candidate) in active.iter().enumerate() {
                if let Some((index, root)) = *candidate
                    && match winner {
                        Some((_, _, best)) => self.compare(ctx, root, best)?.is_lt(),
                        None => true,
                    }
                {
                    winner = Some((factor, index, root));
                }
            }
            let Some((factor, index, root)) = winner else {
                break;
            };
            if match self.within {
                Some(set) => contains(ctx, set, root)?,
                None => true,
            } {
                let append = factors[factor].multiplicity.min(take - out.len());
                out.extend(std::iter::repeat_n(root, append));
                if out.len() == take {
                    break;
                }
            }
            let next = if self.descending {
                index.checked_sub(1)
            } else {
                (index + 1 < counts[factor]).then_some(index + 1)
            };
            active[factor] = next
                .map(|i| factors[factor].eigenvalue(ctx, i).map(|e| (i, e)))
                .transpose()?;
        }
        Ok(out)
    }

    pub(super) fn compare(self, ctx: &Ctx<'_>, a: Expr, b: Expr) -> Result<Ordering, Error> {
        ctx.run().check()?;
        let order = compare_real(ctx, a, b)?;
        Ok(if self.descending {
            order.reverse()
        } else {
            order
        })
    }

    fn score(
        self,
        ctx: &Ctx<'_>,
        factor: &Factor,
        real: usize,
        index: usize,
        root: Expr,
    ) -> Result<Expr, Error> {
        if self.key == Key::Value {
            return Ok(root);
        }
        let conjugate = if index < real {
            root
        } else {
            // The non-real roots are in consecutive conjugate pairs.
            factor.eigenvalue(ctx, real + ((index - real) ^ 1))?
        };
        self.score_with_conjugate(ctx, root, conjugate)
    }

    pub(super) fn score_value(self, ctx: &Ctx<'_>, value: Expr) -> Result<Expr, Error> {
        let facts = ctx.facts(value)?;
        if !facts.is_finite_scalar() {
            return Err(invalid(
                "sequence",
                "sequence extrema need finite scalar values",
            ));
        }
        let real = facts.domain.standard.contains(StandardDomain::REALS);
        if self.key == Key::Value {
            return if real {
                Ok(value)
            } else {
                Err(invalid(
                    "by",
                    "the sequence needs an order for non-real values",
                ))
            };
        }
        let conjugate = if real {
            value
        } else {
            expression_operation(ctx, "conjugate", &[Value::Expr(value)])?
        };
        self.score_with_conjugate(ctx, value, conjugate)
    }

    fn score_with_conjugate(
        self,
        ctx: &Ctx<'_>,
        root: Expr,
        conjugate: Expr,
    ) -> Result<Expr, Error> {
        let half = ctx.rational(verin_kernel::Rational::new(
            Integer::ONE,
            Integer::from_i64(2),
            ctx.run(),
        )?)?;
        match self.key {
            Key::Value => Ok(root),
            Key::Magnitude => ctx.multiply(root, conjugate),
            Key::Real => ctx.multiply(half, ctx.add(root, conjugate)?),
            Key::Imaginary => {
                let delta = subtract(ctx, root, conjugate)?;
                let i = ctx.power(ctx.integer(Integer::from_i64(-1))?, half)?;
                ctx.multiply(
                    half,
                    subtract(ctx, ctx.integer(Integer::ZERO)?, ctx.multiply(i, delta)?)?,
                )
            }
            Key::Distance(center) => {
                let center_conjugate =
                    expression_operation(ctx, "conjugate", &[Value::Expr(center)])?;
                ctx.multiply(
                    subtract(ctx, root, center)?,
                    subtract(ctx, conjugate, center_conjugate)?,
                )
            }
        }
    }
}

fn stable_sort<T: Copy>(
    values: &mut [T],
    compare: &impl Fn(T, T) -> Result<Ordering, Error>,
) -> Result<(), Error> {
    if values.len() < 2 {
        return Ok(());
    }
    let mid = values.len() / 2;
    let (left, right) = values.split_at_mut(mid);
    stable_sort(left, compare)?;
    stable_sort(right, compare)?;
    let mut combined = Vec::with_capacity(left.len() + right.len());
    let (mut i, mut j) = (0, 0);
    while i < left.len() && j < right.len() {
        if compare(left[i], right[j])?.is_gt() {
            combined.push(right[j]);
            j += 1;
        } else {
            combined.push(left[i]);
            i += 1;
        }
    }
    combined.extend_from_slice(&left[i..]);
    combined.extend_from_slice(&right[j..]);
    values.copy_from_slice(&combined);
    Ok(())
}

fn subtract(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Result<Expr, Error> {
    ctx.add(a, ctx.multiply(ctx.integer(Integer::from_i64(-1))?, b)?)
}

fn contains(ctx: &Ctx<'_>, set: Expr, root: Expr) -> Result<bool, Error> {
    let condition = ctx.construct_builtin(BuiltinFunction::Element, &[root, set])?;
    let proved = |e| -> Result<bool, Error> {
        Ok(matches!(
            call(ctx, "always", &[Value::Expr(e)])?,
            Value::Truth(Truth::True)
        ))
    };
    if proved(condition)? {
        return Ok(true);
    }
    if proved(ctx.construct_builtin(BuiltinFunction::Not, &[condition])?)? {
        return Ok(false);
    }
    Err(Error::new(
        ErrorKind::PrecisionNotReached,
        "could not decide whether an eigenvalue belongs to within",
    ))
}

fn expression_operation(ctx: &Ctx<'_>, name: &str, arguments: &[Value]) -> Result<Expr, Error> {
    if let Value::Expr(e) = call(ctx, name, arguments)? {
        return Ok(e);
    }
    Err(Error::new(
        ErrorKind::Internal,
        format!("{name} did not return an expression"),
    ))
}

fn call(ctx: &Ctx<'_>, name: &str, arguments: &[Value]) -> Result<Value, Error> {
    ctx.call(
        ctx.operation(name)
            .ok_or_else(|| Error::new(ErrorKind::Internal, format!("missing operation {name}")))?,
        arguments,
    )
}
