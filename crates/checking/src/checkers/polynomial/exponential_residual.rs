//! Factor exponentials relative to a phase already present in the sum.
//! Integral logarithmic phase differences become rational multipliers.
//! The residual is checked over independent atoms on the source domain.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, ErrorKind, Expr, IdSet, Integer, NodeView};

use super::reading::{Atoms, integer_exponent};

const MAX_SUM_TERMS: usize = 8;

#[derive(Default)]
struct Domain {
    seen: IdSet<Expr>,
    poles: Vec<Expr>,
    logs: Vec<(Expr, Expr)>,
}

impl Domain {
    fn require_nonzero(&mut self, base: Expr) -> bool {
        if !self.poles.contains(&base) {
            if self.poles.len() == 16 {
                return false;
            }
            self.poles.push(base);
        }
        true
    }

    fn read(&mut self, ctx: &Ctx<'_>, e: Expr, depth: u8) -> Result<bool, Error> {
        if !self.seen.insert(e) {
            return Ok(true);
        }
        if self.seen.len() > 120 || depth == 0 {
            return Ok(false);
        }
        ctx.check()?;
        Ok(match ctx.view(e)? {
            NodeView::Integer(n) => n.bit_length() <= 64,
            NodeView::Rational(q) => {
                q.numerator().bit_length().max(q.denominator().bit_length()) <= 64
            }
            NodeView::Symbol(_) => ctx.facts(e)?.is_finite_scalar(),
            NodeView::Call {
                function,
                arguments: [],
            } => ctx.registry().function("pi") == Some(function),
            NodeView::Call {
                function,
                arguments: [x],
            } if function == B::Log.id() => {
                if self.logs.len() == 4 || !self.require_nonzero(*x) {
                    return Ok(false);
                }
                self.logs.push((e, *x));
                self.read(ctx, *x, depth - 1)?
            }
            NodeView::Call {
                function,
                arguments: [x],
            } if function == B::Exp.id() => self.read(ctx, *x, depth - 1)?,
            NodeView::Call {
                function,
                arguments: [base, exp],
            } if function == B::Power.id() => {
                let sign = match ctx.view(*exp)? {
                    NodeView::Integer(n) if n.to_i64().is_some_and(|n| n.unsigned_abs() <= 8) => {
                        n.signum()
                    }
                    NodeView::Rational(q)
                        if q.denominator().bit_length() <= 4 && q.numerator().bit_length() <= 4 =>
                    {
                        q.signum()
                    }
                    _ => return Ok(false),
                };
                sign != 0
                    && (sign > 0 || self.require_nonzero(*base))
                    && self.read(ctx, *base, depth - 1)?
            }
            NodeView::Call {
                function,
                arguments,
            } if function == B::Add.id() || function == B::Multiply.id() => {
                for &arg in arguments {
                    if !self.read(ctx, arg, depth - 1)? {
                        return Ok(false);
                    }
                }
                true
            }
            _ => false,
        })
    }
}

fn integer(ctx: &Ctx<'_>, n: i64) -> Result<Expr, Error> {
    ctx.integer(Integer::from_i64(n))
}

fn parts<'w>(ctx: &Ctx<'w>, expr: Expr, op: B) -> Result<&'w [Expr], Error> {
    match ctx.view(expr)? {
        NodeView::Call {
            function,
            arguments,
        } if function == op.id() => Ok(arguments),
        _ => Ok(&[]),
    }
}

/// Split a product into a scalar and an exponential phase; exp is never
/// zero, so integer powers of its factors contribute only a phase shift.
fn phase(ctx: &Ctx<'_>, expr: Expr) -> Result<(Expr, Expr, bool), Error> {
    let factors = parts(ctx, expr, B::Multiply)?;
    let mut scalar = Vec::new();
    let mut phases = Vec::new();
    for &factor in if factors.is_empty() {
        std::slice::from_ref(&expr)
    } else {
        factors
    } {
        let (base, n) = match ctx.view(factor)? {
            NodeView::Call {
                function,
                arguments: [base, _],
            } if function == B::Power.id() => {
                (*base, integer_exponent(ctx, parts(ctx, factor, B::Power)?)?)
            }
            _ => (factor, Some(1)),
        };
        match (parts(ctx, base, B::Exp)?, n) {
            ([u], Some(n)) => phases.push(ctx.multiply(integer(ctx, n)?, *u)?),
            _ => scalar.push(factor),
        }
    }
    let found = !phases.is_empty();
    let scalar = match scalar.as_slice() {
        [] => integer(ctx, 1)?,
        [only] => *only,
        _ => ctx.construct_builtin(B::Multiply, &scalar)?,
    };
    let phase = match phases.as_slice() {
        [] => integer(ctx, 0)?,
        [only] => *only,
        _ => ctx.construct_builtin(B::Add, &phases)?,
    };
    Ok((scalar, phase, found))
}

/// This is a value proof only. The caller has already checked the grammar
/// and will preserve the source restrictions even for cancelled atoms.
fn reads_zero(ctx: &Ctx<'_>, expr: Expr) -> Result<bool, Error> {
    // These new expressions only use operations already defined under
    // the scanned source conditions. In particular shift multipliers
    // invert a factor of a nonzero logarithm argument, not a new value.
    let (expr, _) = super::split(ctx, expr)?;
    if let NodeView::Integer(n) = ctx.view(expr)? {
        return Ok(n.is_zero());
    }
    let atoms = Atoms::with_reciprocal_powers(ctx, &[expr])?;
    Ok(atoms.list.len() <= 12
        && atoms
            .read(ctx, expr)?
            .is_some_and(|r| r.numerator.is_zero()))
}

struct Shift {
    phase: Expr,
    argument: Expr,
}

/// Compare two phase fractions after clearing their existing denominators.
/// Infer the only possible integer shift from a nonzero coefficient, then
/// verify every coefficient rather than trying a range of powers.
fn shift_order(ctx: &Ctx<'_>, delta: Expr, phase: Expr) -> Result<Option<i64>, Error> {
    let (delta, _) = super::split(ctx, delta)?;
    let (phase, _) = super::split(ctx, phase)?;
    let atoms = Atoms::with_reciprocal_powers(ctx, &[delta, phase])?;
    if atoms.list.len() > 12 {
        return Ok(None);
    }
    let (Some(delta), Some(phase)) = (atoms.read(ctx, delta)?, atoms.read(ctx, phase)?) else {
        return Ok(None);
    };
    if delta.denominator.is_zero() || phase.denominator.is_zero() {
        return Ok(None);
    }
    let (Some(lhs), Some(rhs)) = (
        delta.numerator.multiply(&phase.denominator, ctx)?,
        phase.numerator.multiply(&delta.denominator, ctx)?,
    ) else {
        return Ok(None);
    };
    let (Some((l, a)), Some((r, b))) = (lhs.terms().next(), rhs.terms().next()) else {
        return Ok(None);
    };
    if l != r {
        return Ok(None);
    }
    let ratio = a.divide(b, ctx.run())?;
    if !ratio.is_real() || !ratio.real.is_integer() {
        return Ok(None);
    }
    let Some(n) = ratio
        .real
        .numerator()
        .to_i64()
        .filter(|n| (1..=8).contains(&n.unsigned_abs()))
    else {
        return Ok(None);
    };
    Ok((lhs == rhs.scale(&ratio, ctx)?).then_some(n))
}

fn shifts(ctx: &Ctx<'_>, domain: &Domain) -> Result<Vec<Shift>, Error> {
    let mut shifts = Vec::new();
    for &(log, arg) in &domain.logs {
        let (scalar, exp_phase, found) = phase(ctx, arg)?;
        // exp(log(arg) - exp_phase) = scalar, without distributing log.
        let adjusted = if found {
            ctx.add(log, ctx.multiply(integer(ctx, -1)?, exp_phase)?)?
        } else {
            log
        };
        shifts.push(Shift {
            phase: adjusted,
            argument: scalar,
        });
    }
    Ok(shifts)
}

fn zero_sum(ctx: &Ctx<'_>, terms: &[Expr], shifts: &[Shift]) -> Result<bool, Error> {
    if !(2..=MAX_SUM_TERMS).contains(&terms.len()) {
        return Ok(false);
    }
    let terms = terms
        .iter()
        .map(|&e| phase(ctx, e))
        .collect::<Result<Vec<_>, _>>()?;
    if terms
        .iter()
        .filter(|(_, _, exponential)| *exponential)
        .count()
        < 2
    {
        return Ok(false);
    }
    let minus = integer(ctx, -1)?;
    let mut consumed = [false; MAX_SUM_TERMS];
    for (i, &(a, pivot, _)) in terms.iter().enumerate() {
        if consumed[i] {
            continue;
        }
        let minus_pivot = ctx.multiply(minus, pivot)?;
        let mut group = vec![a];
        for (j, &(b, other, _)) in terms.iter().enumerate().skip(i + 1) {
            if consumed[j] {
                continue;
            }
            let delta = ctx.add(other, minus_pivot)?;
            if reads_zero(ctx, delta)? {
                group.push(b);
                consumed[j] = true;
                continue;
            }
            for shift in shifts {
                if let Some(n) = shift_order(ctx, delta, shift.phase)? {
                    group.push(ctx.multiply(b, ctx.power(shift.argument, integer(ctx, n)?)?)?);
                    consumed[j] = true;
                    break;
                }
            }
        }
        if group.len() == 1 || !reads_zero(ctx, ctx.construct_builtin(B::Add, &group)?)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn has_two_phases(ctx: &Ctx<'_>, terms: &[Expr]) -> Result<bool, Error> {
    let mut found = false;
    for term in terms {
        let factors = parts(ctx, *term, B::Multiply)?;
        for &factor in if factors.is_empty() {
            std::slice::from_ref(term)
        } else {
            factors
        } {
            let base = match parts(ctx, factor, B::Power)? {
                [base, _] => *base,
                _ => factor,
            };
            if !parts(ctx, base, B::Exp)?.is_empty() {
                if found {
                    return Ok(true);
                }
                found = true;
                break;
            }
        }
    }
    Ok(false)
}

fn prove(ctx: &Ctx<'_>, input: Expr) -> Result<Option<Expr>, Error> {
    let factors = parts(ctx, input, B::Multiply)?;
    let factors = if factors.is_empty() {
        std::slice::from_ref(&input)
    } else {
        factors
    };
    let mut sums = Vec::new();
    for &factor in factors {
        let sum = parts(ctx, factor, B::Add)?;
        if (2..=MAX_SUM_TERMS).contains(&sum.len()) && has_two_phases(ctx, sum)? {
            sums.push(sum);
        }
    }
    if sums.is_empty() || sums.len() > 4 {
        return Ok(None);
    }
    let mut domain = Domain::default();
    if !domain.read(ctx, input, 22)? || domain.logs.is_empty() {
        return Ok(None);
    }
    let shifts = shifts(ctx, &domain)?;
    for sum in sums {
        if zero_sum(ctx, sum, &shifts)? {
            let zero = integer(ctx, 0)?;
            let guards = domain
                .poles
                .iter()
                .map(|&base| ctx.construct_builtin(B::NotEqual, &[base, zero]))
                .collect::<Result<Vec<_>, _>>()?;
            return ctx.guarded(zero, &guards).map(Some);
        }
    }
    Ok(None)
}

pub(in crate::checkers) fn candidate(ctx: &Ctx<'_>, input: Expr) -> Result<Option<Expr>, Error> {
    match prove(ctx, input) {
        Err(e) if matches!(e.kind, ErrorKind::Undefined { .. }) => Ok(None),
        result => result,
    }
}

pub(in crate::checkers) fn identity(
    ctx: &Ctx<'_>,
    input: Expr,
    result: Expr,
) -> Result<bool, Error> {
    let (value, _) = super::split(ctx, result)?;
    Ok(
        matches!(ctx.view(value)?, NodeView::Integer(n) if n.is_zero())
            && candidate(ctx, input)? == Some(result),
    )
}
