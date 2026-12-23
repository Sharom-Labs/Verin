//! A rational residual can be identically zero even when a denominator or
//! numerator contains a square root of another rational function. Prove this
//! by clearing denominators and reducing the numerator by the roots' squares.
//! No sign, root selection, or algebraic independence is needed for this test.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, ErrorKind, Expr, IdSet, Integer, NodeView};

use super::{arithmetic::Polynomial, reading::Atoms};

mod content;

#[derive(Default)]
pub(super) struct Scan {
    pub(super) roots: Vec<(Expr, Expr)>,
    pub(super) poles: Vec<Expr>,
    seen: IdSet<Expr>,
}

impl Scan {
    pub(super) fn read(&mut self, ctx: &Ctx<'_>, e: Expr, depth: usize) -> Result<bool, Error> {
        if !self.seen.insert(e) {
            return Ok(true);
        }
        if self.seen.len() > 192 || depth == 0 {
            return Ok(false);
        }
        ctx.check()?;
        match ctx.view(e)? {
            NodeView::Integer(_) | NodeView::Rational(_) => Ok(true),
            NodeView::Symbol(_) => Ok(ctx.facts(e)?.is_finite_scalar()),
            NodeView::Call {
                function,
                arguments: [],
            } if ["pi", "E"]
                .into_iter()
                .any(|name| ctx.registry().function(name) == Some(function)) =>
            {
                Ok(ctx.facts(e)?.is_finite_scalar())
            }
            NodeView::Call {
                function,
                arguments,
            } if function == B::Add.id() || function == B::Multiply.id() => {
                for &a in arguments {
                    if !self.read(ctx, a, depth - 1)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            NodeView::Call {
                function,
                arguments: [base, power],
            } if function == B::Power.id() => {
                match ctx.view(*power)? {
                    NodeView::Integer(n)
                        if n.to_i64().is_some_and(|n| n != 0 && n.unsigned_abs() <= 32) =>
                    {
                        if n.signum() < 0 && !self.poles.contains(base) {
                            if self.poles.len() == 16 {
                                return Ok(false);
                            }
                            self.poles.push(*base);
                        }
                        self.read(ctx, *base, depth - 1)
                    }
                    NodeView::Rational(q)
                        if q.numerator().to_i64() == Some(1)
                            && q.denominator().to_i64() == Some(2) =>
                    {
                        if !self.read(ctx, *base, depth - 1)? {
                            return Ok(false);
                        }
                        // The ordinary rational reader represents the literal i
                        // directly as a Gaussian coefficient, not as an atom.
                        if !matches!(ctx.view(*base)?, NodeView::Integer(n) if n.to_i64() == Some(-1))
                        {
                            if self.roots.len() == 6 {
                                return Ok(false);
                            }
                            self.roots.push((e, *base));
                        }
                        Ok(true)
                    }
                    _ => Ok(false),
                }
            }
            _ => Ok(false),
        }
    }

    pub(super) fn guard(&self, ctx: &Ctx<'_>, value: Expr) -> Result<Option<Expr>, Error> {
        let zero = ctx.integer(Integer::ZERO)?;
        let conditions = self
            .poles
            .iter()
            .map(|&base| ctx.construct_builtin(B::NotEqual, &[base, zero]))
            .collect::<Result<Vec<_>, _>>()?;
        match ctx.guarded(value, &conditions) {
            Ok(result) => Ok(Some(result)),
            Err(error) if matches!(error.kind, ErrorKind::Undefined { .. }) => Ok(None),
            Err(error) => Err(error),
        }
    }
}

/// Remove powers of r above one using D*r²=N. Each elimination multiplies
/// the residual by D (nonzero wherever the source is defined). Reducing a
/// nonzero polynomial to zero certifies a value identity on that domain;
/// no converse test is used to refute a candidate.
pub(super) fn reduce(
    ctx: &Ctx<'_>,
    index: usize,
    polynomial: Polynomial,
    n: &Polynomial,
    d: &Polynomial,
) -> Result<Option<Polynomial>, Error> {
    let Some(degree) = polynomial.degree_in(index) else {
        return Ok(Some(polynomial));
    };
    if degree < 2 {
        return Ok(Some(polynomial));
    }
    if degree > 16 {
        return Ok(None);
    }
    let mut coefficients = polynomial.coefficients_in(index);
    for k in (2..=degree).rev() {
        if coefficients[k].is_zero() {
            continue;
        }
        let Some(replacement) = coefficients[k].multiply(n, ctx)? else {
            return Ok(None);
        };
        if !d.is_one() {
            for coefficient in &mut coefficients[..k] {
                let Some(scaled) = coefficient.multiply(d, ctx)? else {
                    return Ok(None);
                };
                *coefficient = scaled;
            }
        }
        coefficients[k - 2] = coefficients[k - 2].add(&replacement, ctx)?;
    }
    Ok(Some(
        coefficients[0].add(&coefficients[1].shift(index, 1), ctx)?,
    ))
}

pub(in crate::checkers) fn identity(
    ctx: &Ctx<'_>,
    input: Expr,
    result: Expr,
) -> Result<bool, Error> {
    let value = match ctx.view(result)? {
        NodeView::Guarded { value, .. } => value,
        _ => result,
    };
    Ok(
        matches!(ctx.view(value)?, NodeView::Integer(n) if n.is_zero())
            && prove(ctx, input)? == Some(result),
    )
}

fn prove(ctx: &Ctx<'_>, input: Expr) -> Result<Option<Expr>, Error> {
    if !matches!(ctx.view(input)?, NodeView::Call { function, .. } if function == B::Add.id()) {
        return Ok(None);
    }
    let mut scan = Scan::default();
    if !scan.read(ctx, input, 32)? || scan.roots.is_empty() || scan.poles.is_empty() {
        return Ok(None);
    }
    let normalized = match content::normalize(ctx, input, &scan) {
        Err(e) if matches!(e.kind, ErrorKind::Undefined { .. }) => None,
        other => other?,
    };
    let zero = ctx.integer(Integer::ZERO)?;
    if let Some(value) = normalized
        && let Some(guarded_zero) = scan.guard(ctx, zero)?
    {
        // Rebuilding can already expose zero (with the original
        // guard). Otherwise eliminate the remaining root relations.
        let mut coordinates = Scan::default();
        if value == guarded_zero
            || (coordinates.read(ctx, value, 32)? && vanishes(ctx, value, &coordinates)?)
        {
            return Ok(Some(guarded_zero));
        }
    }
    if vanishes(ctx, input, &scan)? {
        return scan.guard(ctx, zero);
    }
    Ok(None)
}

fn vanishes(ctx: &Ctx<'_>, input: Expr, scan: &Scan) -> Result<bool, Error> {
    let mut values = vec![input];
    values.extend(scan.roots.iter().map(|&(_, base)| base));
    let atoms = Atoms::of(ctx, &values)?;
    if atoms.list.len() > 16 {
        return Ok(false);
    }
    let Some(reading) = atoms.read(ctx, input)? else {
        return Ok(false);
    };
    let mut numerator = reading.numerator;
    // Outer radicals have to be eliminated first. Their radicands can
    // contain inner radicals; the reverse of the scan's postorder has that
    // property even if some roots occur in more than one subexpression.
    for &(root, base) in scan.roots.iter().rev() {
        let Some(index) = atoms.index_of(root) else {
            return Ok(false);
        };
        if numerator.degree_in(index).unwrap_or(0) < 2 {
            continue;
        }
        let Some(base) = atoms.read(ctx, base)? else {
            return Ok(false);
        };
        let Some(reduced) = reduce(ctx, index, numerator, &base.numerator, &base.denominator)?
        else {
            return Ok(false);
        };
        numerator = reduced;
    }
    Ok(numerator.is_zero())
}
