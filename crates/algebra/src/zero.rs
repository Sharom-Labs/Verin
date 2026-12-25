//! Zero tests used to select pivots and polynomial coefficients. An
//! undecided closed value is not a parameter and cannot justify a guard.

use verin_kernel::{
    BuiltinFunction as B, Ctx, Error, ErrorKind, Expr, FactBits, IdMap, IdSet, Integer, NodeView,
    PropertyValue, Truth, Value,
};

/// The checking crate supplies the proof procedure without a dependency cycle.
#[doc(hidden)]
pub const CLOSED_ZERO: &str = "algebra.closed_zero";

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Zero {
    Yes,
    No,
    Symbolic,
}

fn undecided() -> Error {
    Error::new(
        ErrorKind::PrecisionNotReached,
        "could not decide whether a closed constant is zero",
    )
}

fn known(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Zero>, Error> {
    let bits = ctx.facts(e)?.bits;
    Ok(if bits.contains(FactBits::ZERO) {
        Some(Zero::Yes)
    } else if bits.contains(FactBits::NONZERO) {
        Some(Zero::No)
    } else {
        None
    })
}

fn closed(ctx: &Ctx<'_>, e: Expr) -> Result<Zero, Error> {
    let Some(key) = ctx.registry().property_key(CLOSED_ZERO) else {
        return Err(undecided());
    };
    let Some(PropertyValue::Native(check)) = ctx.registry().property(B::Add.id(), key) else {
        return Err(undecided());
    };
    match check(ctx, &[Value::Expr(e)])? {
        Value::Truth(Truth::True) => Ok(Zero::Yes),
        Value::Truth(Truth::False) => Ok(Zero::No),
        _ => Err(undecided()),
    }
}

/// Decide a constant, or report that any undecided zero test is symbolic.
pub fn classify(ctx: &Ctx<'_>, e: Expr) -> Result<Zero, Error> {
    if let Some(result) = known(ctx, e)? {
        return Ok(result);
    }
    if matches!(ctx.view(e)?, NodeView::Symbol(_) | NodeView::Slot(_)) {
        return Ok(Zero::Symbolic);
    }
    let mut free = IdSet::default();
    ctx.collect_free_symbols(e, &mut free)?;
    if free.is_empty() {
        closed(ctx, e)
    } else {
        Ok(Zero::Symbolic)
    }
}

/// Replace proved zeros in an arithmetic expression, including coefficients
/// of symbolic entries. Only arithmetic is rebuilt; opaque heads are tested
/// as a whole and guarded nodes are never stripped.
pub fn normalize(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    if elementary_polynomial(ctx, e, &mut 32)? {
        return Ok(e);
    }
    Reducer {
        ctx,
        memo: IdMap::default(),
    }
    .walk(e)
    .map(|(e, _)| e)
}

// Common small polynomial inputs do not need a memo or coefficient
// regrouping. Bound work even when a shared DAG appears in several factors.
fn elementary_polynomial(ctx: &Ctx<'_>, e: Expr, left: &mut u8) -> Result<bool, Error> {
    if *left == 0 {
        return Ok(false);
    }
    *left -= 1;
    Ok(match ctx.view(e)? {
        NodeView::Integer(_) | NodeView::Rational(_) | NodeView::Symbol(_) | NodeView::Slot(_) => {
            true
        }
        NodeView::Call {
            function,
            arguments,
        } if function == B::Add.id() || function == B::Multiply.id() => {
            for &arg in arguments {
                if !elementary_polynomial(ctx, arg, left)? {
                    return Ok(false);
                }
            }
            true
        }
        NodeView::Call {
            function,
            arguments: [base, power],
        } if function == B::Power.id() && matches!(ctx.view(*power)?, NodeView::Integer(_)) => {
            elementary_polynomial(ctx, *base, left)?
        }
        _ => false,
    })
}

struct Reducer<'c, 'w> {
    ctx: &'c Ctx<'w>,
    memo: IdMap<Expr, (Expr, bool)>,
}

impl Reducer<'_, '_> {
    fn walk(&mut self, e: Expr) -> Result<(Expr, bool), Error> {
        let ctx = self.ctx;
        let view = ctx.view(e)?;
        match view {
            NodeView::Integer(_) | NodeView::Rational(_) => return Ok((e, false)),
            NodeView::Symbol(_) | NodeView::Slot(_) => return Ok((e, true)),
            _ => {}
        }
        if let Some(&result) = self.memo.get(&e) {
            return Ok(result);
        }
        ctx.check()?;
        let result = match view {
            NodeView::Call {
                function,
                arguments,
            } if [B::Add, B::Multiply, B::Power]
                .iter()
                .any(|head| head.id() == function) =>
            {
                let mut symbolic = false;
                let mut change = false;
                let args = arguments
                    .iter()
                    .map(|&arg| {
                        let (value, has_symbol) = self.walk(arg)?;
                        symbolic |= has_symbol;
                        change |= value != arg;
                        Ok(value)
                    })
                    .collect::<Result<Vec<_>, Error>>()?;
                let value = if symbolic
                    && function == B::Add.id()
                    && let Some(reduced) = self.remove_zero_coefficients(&args)?
                {
                    reduced
                } else if change {
                    ctx.construct(function, &args)?
                } else {
                    e
                };
                if matches!(ctx.view(value)?, NodeView::Guarded { .. }) {
                    (value, symbolic)
                } else {
                    (self.zero(value, symbolic)?, symbolic)
                }
            }
            NodeView::Guarded { .. } => (e, true),
            _ => {
                let mut free = IdSet::default();
                ctx.collect_free_symbols(e, &mut free)?;
                let symbolic = !free.is_empty();
                (self.zero(e, symbolic)?, symbolic)
            }
        };
        self.memo.insert(e, result);
        Ok(result)
    }

    /// Canonical addition combines rational multiples, but powers and sums
    /// of closed constants can act as coefficients too. Group existing
    /// symbolic monomials without distributing or rewriting surviving terms.
    fn remove_zero_coefficients(&self, terms: &[Expr]) -> Result<Option<Expr>, Error> {
        let ctx = self.ctx;
        let factors = |term| -> Result<&[Expr], Error> {
            Ok(match ctx.view(term)? {
                NodeView::Call {
                    function,
                    arguments,
                } if function == B::Multiply.id() => arguments,
                _ => &[][..],
            })
        };
        let opaque = |e| matches!(self.memo.get(&e), Some((_, false)));
        let closed = |e| -> Result<bool, Error> {
            Ok(opaque(e) || matches!(ctx.view(e)?, NodeView::Integer(_) | NodeView::Rational(_)))
        };
        let mut has_opaque_coefficient = false;
        let mut closed_terms = Vec::new();
        for (i, &term) in terms.iter().enumerate() {
            if closed(term)? {
                closed_terms.push((i, term));
            } else if factors(term)?.iter().copied().any(opaque) {
                has_opaque_coefficient = true;
            }
        }
        if !has_opaque_coefficient && closed_terms.len() < 2 {
            return Ok(None);
        }
        let one = ctx.integer(Integer::ONE)?;
        let mut groups = IdMap::<Expr, Vec<(usize, Expr)>>::default();
        for (i, &term) in terms.iter().enumerate() {
            let mut constants = Vec::new();
            let mut variables = Vec::new();
            let factors = factors(term)?;
            for &factor in if factors.is_empty() {
                std::slice::from_ref(&term)
            } else {
                factors
            } {
                if opaque(factor)
                    || matches!(
                        ctx.view(factor)?,
                        NodeView::Integer(_) | NodeView::Rational(_)
                    )
                {
                    constants.push(factor);
                } else {
                    variables.push(factor);
                }
            }
            if variables.is_empty() {
                continue;
            }
            let product = |factors: &[Expr]| match factors {
                [] => Ok(one),
                [only] => Ok(*only),
                _ => ctx.construct_builtin(B::Multiply, factors),
            };
            groups
                .entry(product(&variables)?)
                .or_default()
                .push((i, product(&constants)?));
        }
        let mut removed = Vec::new();
        for group in groups
            .values()
            .chain([&closed_terms])
            .filter(|g| g.len() > 1)
        {
            let coefficient =
                ctx.construct_builtin(B::Add, &group.iter().map(|&(_, c)| c).collect::<Vec<_>>())?;
            if classify(ctx, coefficient)? == Zero::Yes {
                removed.extend(group.iter().map(|&(i, _)| i));
            }
        }
        if removed.is_empty() {
            return Ok(None);
        }
        removed.sort_unstable();
        let mut removed = removed.into_iter().peekable();
        let terms = terms
            .iter()
            .copied()
            .enumerate()
            .filter_map(|(i, term)| {
                if removed.peek() == Some(&i) {
                    removed.next();
                    None
                } else {
                    Some(term)
                }
            })
            .collect::<Vec<_>>();
        ctx.construct_builtin(B::Add, &terms).map(Some)
    }

    fn zero(&self, value: Expr, symbolic: bool) -> Result<Expr, Error> {
        if symbolic {
            return Ok(value);
        }
        let result = match known(self.ctx, value)? {
            Some(result) => result,
            None => closed(self.ctx, value)?,
        };
        if result == Zero::Yes {
            self.ctx.integer(Integer::ZERO)
        } else {
            Ok(value)
        }
    }
}
