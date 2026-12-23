//! Rational functions in a single principal square root. Multiplying by
//! the conjugate proposes a fraction but does not justify its domain.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, ErrorKind, Expr, Integer, NodeView};

use super::super::{gaussian::Gaussian, sampling};
use super::{
    arithmetic::Polynomial,
    radical_zero::{Scan, reduce},
    reading::Atoms,
};

const MAX_TERMS: usize = 128;

struct Root {
    index: usize,
    width: usize,
    numerator: Polynomial,
    denominator: Polynomial,
}

impl Root {
    // Horner in r² with a common scale D^steps for both parities and for
    // both sides of the fraction. No division or conjugate assumption.
    fn project(
        &self,
        ctx: &Ctx<'_>,
        polynomial: &Polynomial,
        steps: usize,
    ) -> Result<Option<Polynomial>, Error> {
        if steps > 8 || polynomial.terms().count() > MAX_TERMS {
            return Ok(None);
        }
        let coefficients = polynomial.coefficients_in(self.index);
        if steps == 0 {
            return Ok(Some(polynomial.clone()));
        }
        let zero = Polynomial::constant(self.width, Gaussian::ZERO);
        let mut combined = zero.clone();
        let mut scale = Polynomial::constant(self.width, Gaussian::ONE);
        for k in (0..=steps).rev() {
            let mut pair = coefficients.get(2 * k).unwrap_or(&zero).clone();
            if let Some(odd) = coefficients.get(2 * k + 1) {
                pair = pair.add(&odd.shift(self.index, 1), ctx)?;
            }
            let Some(pair) = pair.multiply(&scale, ctx)? else {
                return Ok(None);
            };
            let Some(high) = combined.multiply(&self.numerator, ctx)? else {
                return Ok(None);
            };
            combined = high.add(&pair, ctx)?;
            if combined.terms().count() > MAX_TERMS {
                return Ok(None);
            }
            if k > 0 {
                let Some(next) = scale.multiply(&self.denominator, ctx)? else {
                    return Ok(None);
                };
                if next.terms().count() > MAX_TERMS {
                    return Ok(None);
                }
                scale = next;
            }
        }
        Ok(Some(combined))
    }

    fn remainder(&self, ctx: &Ctx<'_>, p: Polynomial) -> Result<Option<Polynomial>, Error> {
        if p.terms().count() > MAX_TERMS {
            return Ok(None);
        }
        // The checker uses elimination, independent of the common scaling
        // of the proposal's two Horner evaluations.
        reduce(ctx, self.index, p, &self.numerator, &self.denominator)
    }
}

fn scan(ctx: &Ctx<'_>, input: Expr) -> Result<Option<Scan>, Error> {
    let mut source = Scan::default();
    Ok(
        (source.read(ctx, input, 32)? && source.roots.len() == 1 && !source.poles.is_empty())
            .then_some(source),
    )
}

fn root(
    ctx: &Ctx<'_>,
    atoms: &Atoms,
    radical: Expr,
    radicand: Expr,
) -> Result<Option<Root>, Error> {
    if atoms.list.len() > 12 {
        return Ok(None);
    }
    let Some(index) = atoms.index_of(radical) else {
        return Ok(None);
    };
    let Some(fraction) = atoms.read(ctx, radicand)? else {
        return Ok(None);
    };
    if fraction.denominator.is_zero()
        || fraction.numerator.terms().count() + fraction.denominator.terms().count() > MAX_TERMS
    {
        return Ok(None);
    }
    Ok(Some(Root {
        index,
        width: atoms.list.len(),
        numerator: fraction.numerator,
        denominator: fraction.denominator,
    }))
}

/// Propose the conjugate-based quotient; the caller must certify the final
/// candidate after ordinary rational cancellation.
pub(in crate::checkers) fn propose(
    ctx: &Ctx<'_>,
    input: Expr,
    conjugate_denominator: bool,
) -> Result<Option<Expr>, Error> {
    let Some(source) = scan(ctx, input)? else {
        return Ok(None);
    };
    let (radical, radicand) = source.roots[0];
    let atoms = Atoms::of(ctx, &[input, radicand])?;
    let Some(root) = root(ctx, &atoms, radical, radicand)? else {
        return Ok(None);
    };
    let Some(fraction) = atoms.read(ctx, input)? else {
        return Ok(None);
    };
    let (mut p, mut q) = (fraction.numerator, fraction.denominator);
    let q_degree = q.degree_in(root.index).unwrap_or(0);
    if q.is_zero()
        || p.is_zero()
        || q_degree > 8
        || p.terms().count() + q.terms().count() > MAX_TERMS
    {
        return Ok(None);
    }
    if conjugate_denominator {
        if q_degree == 0 {
            return Ok(None);
        }
        let mut conjugate = None::<Polynomial>;
        for (i, mut coefficient) in q.coefficients_in(root.index).into_iter().enumerate() {
            if i % 2 != 0 {
                coefficient = coefficient.negate();
            }
            let part = coefficient.shift(root.index, i as u32);
            conjugate = Some(match conjugate {
                Some(sum) => sum.add(&part, ctx)?,
                None => part,
            });
        }
        if let Some(conjugate) = conjugate {
            let Some(num) = p.multiply(&conjugate, ctx)? else {
                return Ok(None);
            };
            let Some(den) = q.multiply(&conjugate, ctx)? else {
                return Ok(None);
            };
            (p, q) = (num, den);
        }
    } else if p
        .degree_in(root.index)
        .unwrap_or(0)
        .max(q.degree_in(root.index).unwrap_or(0))
        < 2
    {
        return Ok(None);
    }
    let steps = p
        .degree_in(root.index)
        .unwrap_or(0)
        .max(q.degree_in(root.index).unwrap_or(0))
        / 2;
    let Some(p) = root.project(ctx, &p, steps)? else {
        return Ok(None);
    };
    let Some(q) = root.project(ctx, &q, steps)? else {
        return Ok(None);
    };
    if p.is_zero() || q.is_zero() || p.terms().count() + q.terms().count() > 64 {
        return Ok(None);
    }
    let denominator = expr(ctx, &atoms, &q)?;
    // Construction can notice a formally nonzero polynomial is identically
    // zero after evaluating dependent atoms. Decline in that case.
    match ctx
        .power(denominator, ctx.integer(Integer::from_i64(-1))?)
        .and_then(|reciprocal| ctx.multiply(expr(ctx, &atoms, &p)?, reciprocal))
    {
        Ok(value) => Ok(Some(value)),
        Err(e) if matches!(e.kind, ErrorKind::Undefined { .. }) => Ok(None),
        Err(e) => Err(e),
    }
}

/// Accept a new divisor only when its vanishing would make a source divisor
/// vanish. A squared witness detects a root forced to zero at a new divisor.
fn implies_pole(
    ctx: &Ctx<'_>,
    atoms: &Atoms,
    root: &Root,
    source: &Scan,
    pole: Expr,
) -> Result<bool, Error> {
    if source.poles.contains(&pole) {
        return Ok(true);
    }
    let Some(candidate) = atoms.read(ctx, pole)? else {
        return Ok(false);
    };
    let divisor = candidate.numerator;
    if divisor.is_zero() {
        return Ok(false);
    }
    for &old in &source.poles {
        let Some(reading) = atoms.read(ctx, old)? else {
            continue;
        };
        let n = reading.numerator;
        if n.terms().count() > MAX_TERMS {
            continue;
        }
        if divides_reduced(ctx, root, &divisor, &n)? {
            return Ok(true);
        }
        if n.degree_in(root.index).unwrap_or(0) > 0
            && let Some(square) = n.multiply(&n, ctx)?
            && divides_reduced(ctx, root, &divisor, &square)?
        {
            return Ok(true);
        }
    }
    Ok(false)
}

fn divides_reduced(
    ctx: &Ctx<'_>,
    root: &Root,
    divisor: &Polynomial,
    witness: &Polynomial,
) -> Result<bool, Error> {
    let Some(remainder) = root.remainder(ctx, witness.clone())? else {
        return Ok(false);
    };
    Ok(!remainder.is_zero()
        && divisor
            .divide(&remainder, ctx)?
            .is_some_and(|(_, r)| r.is_zero()))
}

/// Separate check: verify the cross product and the prospective divisors,
/// rather than regenerating or trusting the proposed quotient.
pub(in crate::checkers) fn identity(
    ctx: &Ctx<'_>,
    input: Expr,
    output: Expr,
) -> Result<bool, Error> {
    let NodeView::Guarded { value, .. } = ctx.view(output)? else {
        return Ok(false);
    };
    let Some(source) = scan(ctx, input)? else {
        return Ok(false);
    };
    if source.guard(ctx, value)? != Some(output) {
        return Ok(false);
    }
    let mut target = Scan::default();
    if !target.read(ctx, value, 32)? || !target.roots.iter().all(|r| source.roots.contains(r)) {
        return Ok(false);
    }
    let (radical, radicand) = source.roots[0];
    let mut expressions = vec![input, radicand, value];
    expressions.extend(source.poles.iter().chain(&target.poles).copied());
    let atoms = Atoms::of(ctx, &expressions)?;
    let Some(root) = root(ctx, &atoms, radical, radicand)? else {
        return Ok(false);
    };
    let (Some(a), Some(b)) = (atoms.read(ctx, input)?, atoms.read(ctx, value)?) else {
        return Ok(false);
    };
    let (Some(left), Some(right)) = (
        a.numerator.multiply(&b.denominator, ctx)?,
        b.numerator.multiply(&a.denominator, ctx)?,
    ) else {
        return Ok(false);
    };
    if !root
        .remainder(ctx, left.add(&right.negate(), ctx)?)?
        .is_some_and(|p| p.is_zero())
    {
        return Ok(false);
    }
    for pole in target.poles {
        if !implies_pole(ctx, &atoms, &root, &source, pole)? {
            return Ok(false);
        }
    }
    Ok(true)
}

pub(in crate::checkers) fn guard(
    ctx: &Ctx<'_>,
    input: Expr,
    value: Expr,
) -> Result<Option<Expr>, Error> {
    match scan(ctx, input)? {
        Some(source) => source.guard(ctx, value),
        None => Ok(None),
    }
}

fn expr(ctx: &Ctx<'_>, atoms: &Atoms, p: &Polynomial) -> Result<Expr, Error> {
    let mut terms = Vec::new();
    for (powers, c) in p.terms() {
        let mut factors = vec![sampling::expression(ctx, c)?];
        for (&atom, &n) in atoms.list.iter().zip(powers) {
            if n > 0 {
                factors.push(ctx.power(atom, ctx.integer(Integer::from_i64(i64::from(n)))?)?);
            }
        }
        terms.push(ctx.construct_builtin(B::Multiply, &factors)?);
    }
    ctx.construct_builtin(B::Add, &terms)
}
