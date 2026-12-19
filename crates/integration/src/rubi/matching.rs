//! Matching a compiled OSR pattern against a Verin expression, modulo
//! associativity and commutativity of sums and products, with numeric
//! constants and coefficients split off (`-3x` matches `-b·x` with
//! `b = 3`). The search is complete for the shapes it knows and bounded;
//! each candidate is passed to a continuation, which confirms it (the
//! instance must rebuild to the integrand) or asks for the next one.

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, FunctionId, Integer, NodeView, Rational};

use super::pattern::{Number, Pattern};

/// The search state: bindings by rule variable, and a budget of tries.
pub(crate) struct State<'c, 'w> {
    pub(crate) ctx: &'c Ctx<'w>,
    pub(crate) variable: Expr,
    pub(crate) bindings: Vec<Option<Expr>>,
    pub(crate) budget: u32,
    pub(crate) allow_neutral: bool,
    pub(crate) used_neutral: bool,
}

const INLINE_ARITY: usize = 8;

type Continuation<'k, 'c, 'w> = dyn FnMut(&mut State<'c, 'w>) -> Result<bool, Error> + 'k;

impl State<'_, '_> {
    fn function(&self, name: &str) -> Option<FunctionId> {
        self.ctx.registry().function(name)
    }

    pub(crate) fn number(&self, n: Number) -> Result<Expr, Error> {
        if n.denominator == 1 {
            return self.ctx.integer(Integer::from_i64(n.numerator));
        }
        let value = Rational::new(
            Integer::from_i64(n.numerator),
            Integer::from_i64(n.denominator),
            self.ctx.run(),
        )?;
        self.ctx.rational(value)
    }
}

/// Whether `e` is a number node.
fn is_number(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(matches!(
        ctx.view(e)?,
        NodeView::Integer(_) | NodeView::Rational(_)
    ))
}

/// Matches `pattern` against `e`, calling `next` for each match until it
/// returns `true` (accepted) or the candidates run out.
pub(crate) fn match_pattern<'c, 'w>(
    s: &mut State<'c, 'w>,
    pattern: &Pattern,
    e: Expr,
    next: &mut Continuation<'_, 'c, 'w>,
) -> Result<bool, Error> {
    if s.budget == 0 {
        return Ok(false);
    }
    s.budget -= 1;
    let ctx = s.ctx;
    if s.budget.is_multiple_of(1024) {
        ctx.check()?;
    }
    match pattern {
        Pattern::Variable(i) => match s.bindings[*i] {
            Some(bound) => {
                if bound == e {
                    next(s)
                } else {
                    Ok(false)
                }
            }
            None => {
                s.bindings[*i] = Some(e);
                let accepted = next(s)?;
                if !accepted {
                    s.bindings[*i] = None;
                }
                Ok(accepted)
            }
        },
        Pattern::Bound => {
            if e == s.variable {
                next(s)
            } else {
                Ok(false)
            }
        }
        Pattern::Number(n) => {
            if s.number(*n)? == e {
                next(s)
            } else {
                Ok(false)
            }
        }
        Pattern::Constant(name) => match s.function(name) {
            Some(f) if ctx.construct(f, &[])? == e => next(s),
            _ => Ok(false),
        },
        Pattern::Call(name, parts) => match (s.function(name), ctx.view(e)?) {
            (
                Some(f),
                NodeView::Call {
                    function,
                    arguments,
                },
            ) if f == function && arguments.len() == parts.len() => {
                match_list(s, parts, arguments, next)
            }
            _ => Ok(false),
        },
        Pattern::Power(base, exponent) => {
            if let NodeView::Call {
                function,
                arguments: &[b, x],
            } = ctx.view(e)?
                && function == BuiltinFunction::Power.id()
                && match_pattern(s, base, b, &mut |s| match_pattern(s, exponent, x, next))?
            {
                return Ok(true);
            }
            // Rubi's default: `u^m` with `m = 1` is `u`.
            if matches!(exponent.as_ref(), Pattern::Variable(_)) {
                let one = s.number(Number::ONE)?;
                return match_pattern(s, exponent, one, &mut |s| match_pattern(s, base, e, next));
            }
            Ok(false)
        }
        Pattern::Sum(constant, parts) => {
            match_commutative(s, BuiltinFunction::Add, *constant, parts, e, next)
        }
        Pattern::Product(coefficient, parts) => {
            match_commutative(s, BuiltinFunction::Multiply, *coefficient, parts, e, next)
        }
    }
}

fn match_list<'c, 'w>(
    s: &mut State<'c, 'w>,
    parts: &[Pattern],
    items: &[Expr],
    next: &mut Continuation<'_, 'c, 'w>,
) -> Result<bool, Error> {
    match (parts.split_first(), items.split_first()) {
        (None, None) => next(s),
        (Some((part, rest)), Some((&item, items))) => {
            match_pattern(s, part, item, &mut |s| match_list(s, rest, items, next))
        }
        _ => Ok(false),
    }
}

/// A sum (or product) pattern `constant + parts` against `e`: the items of
/// `e` (or `e` alone) without their numeric part `d`; the difference
/// `d − constant` (or quotient `d / constant`) is one more item for the
/// rule variables to take.
fn match_commutative<'c, 'w>(
    s: &mut State<'c, 'w>,
    operation: BuiltinFunction,
    constant: Number,
    parts: &[Pattern],
    e: Expr,
    next: &mut Continuation<'_, 'c, 'w>,
) -> Result<bool, Error> {
    let ctx = s.ctx;
    let arguments = match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if function == operation.id() => arguments,
        _ => std::slice::from_ref(&e),
    };
    let identity = if operation == BuiltinFunction::Add {
        Number::ZERO
    } else {
        Number::ONE
    };
    let identity_expr = s.number(identity)?;
    let number_position = arguments
        .iter()
        .position(|&i| is_number(ctx, i).unwrap_or(false));
    let numeric = number_position.map_or(identity_expr, |position| arguments[position]);
    // The common unit-coefficient product and zero-constant sum already
    // have the right numeric part. Do not reconstruct it on every match.
    let residual = if constant == identity {
        numeric
    } else {
        let pattern_constant = s.number(constant)?;
        let minus_one = s.number(Number::integer(-1))?;
        let adjustment = if operation == BuiltinFunction::Add {
            ctx.multiply(minus_one, pattern_constant)?
        } else {
            if constant == Number::ZERO {
                return Ok(false);
            }
            ctx.power(pattern_constant, minus_one)?
        };
        if numeric == identity_expr {
            adjustment
        } else if operation == BuiltinFunction::Add {
            ctx.add(numeric, adjustment)?
        } else {
            ctx.multiply(numeric, adjustment)?
        }
    };
    let residual = (residual != identity_expr).then_some(residual);
    let len =
        arguments.len() - usize::from(number_position.is_some()) + usize::from(residual.is_some());
    let items = arguments
        .iter()
        .copied()
        .enumerate()
        .filter_map(|(i, value)| (Some(i) != number_position).then_some(value))
        .chain(residual);
    // Most commutative nodes are short. Keep both lists on the stack in
    // that case; a long sum or product follows the same search on slices.
    if len <= INLINE_ARITY {
        let mut inline = [e; INLINE_ARITY];
        for (slot, item) in inline.iter_mut().zip(items) {
            *slot = item;
        }
        match_parts(
            s,
            operation,
            parts,
            &inline[..len],
            &mut [false; INLINE_ARITY][..len],
            next,
        )
    } else {
        let mut owned = Vec::with_capacity(len);
        owned.extend(items);
        match_parts(s, operation, parts, &owned, &mut vec![false; len], next)
    }
}

fn match_parts<'c, 'w>(
    s: &mut State<'c, 'w>,
    operation: BuiltinFunction,
    parts: &[Pattern],
    items: &[Expr],
    used: &mut [bool],
    next: &mut Continuation<'_, 'c, 'w>,
) -> Result<bool, Error> {
    let Some((part, rest)) = parts.split_first() else {
        return if used.iter().all(|&u| u) {
            next(s)
        } else {
            Ok(false)
        };
    };
    if rest.is_empty() && matches!(part, Pattern::Variable(_)) {
        // The last variable takes every remaining item.
        let mut remaining = items
            .iter()
            .zip(used.iter())
            .filter_map(|(&item, &taken)| (!taken).then_some(item));
        let value = match (remaining.next(), remaining.next()) {
            // Rubi's default: an absent term is 0, an absent factor 1.
            (None, _) => s.number(if operation == BuiltinFunction::Add {
                Number::ZERO
            } else {
                Number::ONE
            })?,
            (Some(one), None) => one,
            (Some(first), Some(second)) => {
                if items.len() <= INLINE_ARITY {
                    let mut inline = [first; INLINE_ARITY];
                    inline[1] = second;
                    let mut len = 2;
                    for item in remaining {
                        inline[len] = item;
                        len += 1;
                    }
                    s.ctx.construct_builtin(operation, &inline[..len])?
                } else {
                    let mut many = Vec::with_capacity(items.len());
                    many.extend([first, second]);
                    many.extend(remaining);
                    s.ctx.construct_builtin(operation, &many)?
                }
            }
        };
        return match_pattern(s, part, value, next);
    }
    for i in 0..items.len() {
        if s.budget == 0 {
            return Ok(false);
        }
        if used[i] {
            continue;
        }
        used[i] = true;
        let accepted = match_pattern(s, part, items[i], &mut |s| {
            match_parts(s, operation, rest, items, used, next)
        });
        used[i] = false;
        if accepted? {
            return Ok(true);
        }
    }
    if matches!(part, Pattern::Variable(_)) {
        // Rubi's default for a variable with no item of its own.
        let identity = s.number(if operation == BuiltinFunction::Add {
            Number::ZERO
        } else {
            Number::ONE
        })?;
        return match_pattern(s, part, identity, &mut |s| {
            match_parts(s, operation, rest, items, used, next)
        });
    }
    // A missing product factor can be an integer power with exponent zero,
    // or a power of 1. A missing affine summand can be 0 times its variable.
    // Try these only after using actual items. The completed instance must
    // still reconstruct and every original predicate must still pass.
    if used.iter().filter(|&&u| !u).count() >= parts.len() {
        return Ok(false);
    }
    // Mark only branches that take an extra default, and restore the
    // marker on backtracking so plain matches can be skipped on a retry.
    if !s.allow_neutral {
        return Ok(false);
    }
    let prior = std::mem::replace(&mut s.used_neutral, true);
    let result = match (operation, part) {
        (BuiltinFunction::Multiply, Pattern::Power(base, exponent))
            if matches!(exponent.as_ref(), Pattern::Variable(_))
                || matches!(exponent.as_ref(), Pattern::Number(n) if n.denominator == 1) =>
        {
            let mut remaining =
                |s: &mut State<'c, 'w>| match_parts(s, operation, rest, items, used, next);
            match_power_identity(s, base, exponent, &mut remaining)
        }
        (BuiltinFunction::Add, Pattern::Product(c, factors))
            if *c == Number::ONE
                && matches!(
                    factors.as_slice(),
                    [Pattern::Variable(_), Pattern::Bound] | [Pattern::Bound, Pattern::Variable(_)]
                ) =>
        {
            let coefficient = factors
                .iter()
                .find(|p| matches!(p, Pattern::Variable(_)))
                .unwrap();
            let zero = s.number(Number::ZERO)?;
            match_pattern(s, coefficient, zero, &mut |s| {
                match_parts(s, operation, rest, items, used, next)
            })
        }
        _ => Ok(false),
    };
    s.used_neutral = prior;
    result
}

fn match_power_identity<'c, 'w>(
    s: &mut State<'c, 'w>,
    base: &Pattern,
    exponent: &Pattern,
    next: &mut Continuation<'_, 'c, 'w>,
) -> Result<bool, Error> {
    if matches!(exponent, Pattern::Variable(_)) {
        let zero = s.number(Number::ZERO)?;
        if match_pattern(s, exponent, zero, &mut |s| {
            if bound(base, &s.bindings) {
                next(s)
            } else {
                // Choose the simplest monomial/affine base with concrete
                // bindings. Any such instance must pass the rule's guards.
                if match_pattern(s, base, s.variable, next)? {
                    return Ok(true);
                }
                let one = s.number(Number::ONE)?;
                match_pattern(s, base, one, next)
            }
        })? {
            return Ok(true);
        }
    }
    if !matches!(exponent, Pattern::Number(n) if n.denominator == 1) {
        return Ok(false);
    }
    let one = s.number(Number::ONE)?;
    match_pattern(s, base, one, next)
}

fn bound(pattern: &Pattern, bindings: &[Option<Expr>]) -> bool {
    match pattern {
        Pattern::Variable(i) => bindings[*i].is_some(),
        Pattern::Power(base, exp) => bound(base, bindings) && bound(exp, bindings),
        Pattern::Call(_, args) | Pattern::Sum(_, args) | Pattern::Product(_, args) => {
            args.iter().all(|p| bound(p, bindings))
        }
        _ => true,
    }
}
