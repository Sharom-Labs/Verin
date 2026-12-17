//! Matching a compiled OSR pattern against a Cedar expression, modulo
//! associativity and commutativity of sums and products, with numeric
//! constants and coefficients split off (`-3x` matches `-b·x` with
//! `b = 3`). The search is complete for the shapes it knows and bounded;
//! each candidate is passed to a continuation, which confirms it (the
//! instance must rebuild to the integrand) or asks for the next one.

use cedar_kernel::{BuiltinFunction, Ctx, Error, Expr, FunctionId, Integer, NodeView, Rational};

use super::pattern::{Number, Pattern};

/// The search state: bindings by rule variable, and a budget of tries.
pub(crate) struct State<'c, 'w> {
    pub(crate) ctx: &'c Ctx<'w>,
    pub(crate) variable: Expr,
    pub(crate) bindings: Vec<Option<Expr>>,
    pub(crate) budget: u32,
}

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
                let arguments = arguments.to_vec();
                match_list(s, parts, &arguments, next)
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
    let mut items: Vec<Expr> = match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if function == operation.id() => arguments.to_vec(),
        _ => vec![e],
    };
    let identity = if operation == BuiltinFunction::Add {
        Number::ZERO
    } else {
        Number::ONE
    };
    let mut numeric = s.number(identity)?;
    if let Some(position) = items
        .iter()
        .position(|&i| is_number(ctx, i).unwrap_or(false))
    {
        numeric = items.remove(position);
    }
    let pattern_constant = s.number(constant)?;
    let residual = if operation == BuiltinFunction::Add {
        let negated = ctx.multiply(ctx.integer(Integer::from_i64(-1))?, pattern_constant)?;
        ctx.add(numeric, negated)?
    } else {
        if constant == Number::ZERO {
            return Ok(false);
        }
        let inverse = ctx.power(pattern_constant, ctx.integer(Integer::from_i64(-1))?)?;
        ctx.multiply(numeric, inverse)?
    };
    let identity = s.number(identity)?;
    let residual = (residual != identity).then_some(residual);
    if let Some(r) = residual {
        items.push(r);
    }
    // Patterns other than bare variables first: they constrain the most.
    let mut ordered: Vec<&Pattern> = parts
        .iter()
        .filter(|p| !matches!(p, Pattern::Variable(_)))
        .collect();
    ordered.extend(parts.iter().filter(|p| matches!(p, Pattern::Variable(_))));
    let mut used = vec![false; items.len()];
    match_parts(s, operation, &ordered, &items, &mut used, next)
}

fn match_parts<'c, 'w>(
    s: &mut State<'c, 'w>,
    operation: BuiltinFunction,
    parts: &[&Pattern],
    items: &[Expr],
    used: &mut Vec<bool>,
    next: &mut Continuation<'_, 'c, 'w>,
) -> Result<bool, Error> {
    let Some((&part, rest)) = parts.split_first() else {
        return if used.iter().all(|&u| u) {
            next(s)
        } else {
            Ok(false)
        };
    };
    if rest.is_empty() && matches!(part, Pattern::Variable(_)) {
        // The last variable takes every remaining item.
        let remaining: Vec<Expr> = items
            .iter()
            .zip(used.iter())
            .filter(|&(_, &u)| !u)
            .map(|(&i, _)| i)
            .collect();
        let value = match remaining.as_slice() {
            // Rubi's default: an absent term is 0, an absent factor 1.
            [] => s.number(if operation == BuiltinFunction::Add {
                Number::ZERO
            } else {
                Number::ONE
            })?,
            [one] => *one,
            many => s.ctx.construct_builtin(operation, many)?,
        };
        return match_pattern(s, part, value, next);
    }
    for i in 0..items.len() {
        if used[i] {
            continue;
        }
        used[i] = true;
        let mut inner = std::mem::take(used);
        let accepted = match_pattern(s, part, items[i], &mut |s| {
            match_parts(s, operation, rest, items, &mut inner, next)
        })?;
        *used = inner;
        used[i] = false;
        if accepted {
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
    Ok(false)
}
