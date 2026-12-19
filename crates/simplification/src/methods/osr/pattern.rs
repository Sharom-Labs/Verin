//! Match the compiled first-order OSR fragment on canonical expressions.
//! The two orders of a binary sum/product are tried without allocating or
//! making up terms for missing operands.

use verin_kernel::{
    BuiltinFunction as B, Ctx, Error, Expr, FunctionId, Integer, NodeView, Rational,
};

use crate::rewrite::{integer, small_integer};

pub(super) enum Pattern {
    Slot(usize),
    Integer(i64),
    Half,
    Call(B, &'static [Pattern]),
    Arctan(&'static Pattern),
}

/// A cheap upper bound on which compiled patterns can start at a node.
/// `Other` includes registered functions such as arctan; precise matching
/// still distinguishes them, without a name look-up during graph insertion.
#[derive(Clone, Copy, PartialEq)]
pub(crate) enum Shape {
    Other,
    Add,
    Multiply,
    Power,
    Sin,
    Cos,
    Tan,
    Log,
    Exp,
    Magnitude,
    MinusOne,
    Zero,
    One,
    Two,
    Half,
}

impl Shape {
    pub(super) const COUNT: usize = Self::Half as usize + 1;
    pub(super) fn index(self) -> usize {
        self as usize
    }
    fn integer(n: i64) -> Self {
        match n {
            -1 => Self::MinusOne,
            0 => Self::Zero,
            1 => Self::One,
            2 => Self::Two,
            _ => Self::Other,
        }
    }
    pub(super) fn call(head: FunctionId) -> Self {
        match head {
            h if h == B::Add.id() => Self::Add,
            h if h == B::Multiply.id() => Self::Multiply,
            h if h == B::Power.id() => Self::Power,
            h if h == B::Sin.id() => Self::Sin,
            h if h == B::Cos.id() => Self::Cos,
            h if h == B::Tan.id() => Self::Tan,
            h if h == B::Log.id() => Self::Log,
            h if h == B::Exp.id() => Self::Exp,
            h if h == B::Magnitude.id() => Self::Magnitude,
            _ => Self::Other,
        }
    }
    pub(crate) fn of(node: NodeView<'_>) -> Self {
        match node {
            NodeView::Call { function, .. } => Self::call(function),
            NodeView::Integer(n) => n.to_i64().map_or(Self::Other, Self::integer),
            NodeView::Rational(q)
                if q.numerator().to_i64() == Some(1) && q.denominator().to_i64() == Some(2) =>
            {
                Self::Half
            }
            _ => Self::Other,
        }
    }
}

#[derive(Clone, Copy, Default)]
pub(crate) struct Bindings([Option<Expr>; 3]);

impl Bindings {
    pub(super) fn get(&self, i: usize) -> Option<Expr> {
        self.0[i]
    }

    pub(super) fn iter(&self) -> impl Iterator<Item = Expr> + '_ {
        self.0.iter().flatten().copied()
    }
}

pub(super) fn matches(
    ctx: &Ctx<'_>,
    pattern: &Pattern,
    arguments: &[Expr],
) -> Result<Option<Bindings>, Error> {
    let Pattern::Call(head, patterns) = pattern else {
        return Ok(None);
    };
    let mut bindings = None;
    trial_arguments(
        ctx,
        *head,
        patterns,
        arguments,
        Bindings::default(),
        &mut |found| {
            bindings = Some(found);
            Ok(true)
        },
    )?;
    Ok(bindings)
}

// A successful inner ordering may fail a shared-variable constraint in
// the next operand. Try its sibling ordering before dropping the rule.
fn trial(
    ctx: &Ctx<'_>,
    pattern: &Pattern,
    input: Expr,
    mut env: Bindings,
    found: &mut dyn FnMut(Bindings) -> Result<bool, Error>,
) -> Result<bool, Error> {
    match pattern {
        Pattern::Slot(i) => {
            if let Some(old) = env.0[*i]
                && input != old
            {
                return Ok(false);
            }
            env.0[*i] = Some(input);
            found(env)
        }
        Pattern::Integer(n) => Ok(small_integer(ctx, input)? == Some(*n) && found(env)?),
        Pattern::Half => Ok(matches!(ctx.view(input)?, NodeView::Rational(q)
            if q.numerator().to_i64() == Some(1) && q.denominator().to_i64() == Some(2))
            && found(env)?),
        Pattern::Arctan(arg) => {
            let NodeView::Call {
                function,
                arguments: [x],
            } = ctx.view(input)?
            else {
                return Ok(false);
            };
            Ok(ctx.registry().function("arctan") == Some(function)
                && trial(ctx, arg, *x, env, found)?)
        }
        Pattern::Call(head, patterns) => {
            let NodeView::Call {
                function,
                arguments,
            } = ctx.view(input)?
            else {
                return Ok(false);
            };
            if function != head.id() {
                return Ok(false);
            }
            trial_arguments(ctx, *head, patterns, arguments, env, found)
        }
    }
}

fn trial_arguments(
    ctx: &Ctx<'_>,
    head: B,
    patterns: &[Pattern],
    arguments: &[Expr],
    env: Bindings,
    found: &mut dyn FnMut(Bindings) -> Result<bool, Error>,
) -> Result<bool, Error> {
    match (patterns, arguments) {
        ([p], [x]) => trial(ctx, p, *x, env, found),
        ([p, q], [x, y]) => {
            let mut ordered =
                |x, y| trial(ctx, p, x, env, &mut |part| trial(ctx, q, y, part, found));
            Ok(ordered(*x, *y)?
                || ((head == B::Add || head == B::Multiply) && x != y && ordered(*y, *x)?))
        }
        _ => Ok(false),
    }
}

pub(super) fn instantiate(
    ctx: &Ctx<'_>,
    pattern: &Pattern,
    env: &Bindings,
) -> Result<Option<Expr>, Error> {
    Ok(match pattern {
        Pattern::Slot(i) => env.0[*i],
        Pattern::Integer(n) => Some(integer(ctx, *n)?),
        Pattern::Half => Some(ctx.rational(Rational::new(
            Integer::ONE,
            Integer::from_i64(2),
            ctx.run(),
        )?)?),
        Pattern::Call(head, patterns) => {
            let mut args = Vec::with_capacity(patterns.len());
            for p in *patterns {
                let Some(arg) = instantiate(ctx, p, env)? else {
                    return Ok(None);
                };
                args.push(arg);
            }
            Some(ctx.construct_builtin(*head, &args)?)
        }
        Pattern::Arctan(p) => {
            match (ctx.registry().function("arctan"), instantiate(ctx, p, env)?) {
                (Some(id), Some(arg)) => Some(ctx.construct(id, &[arg])?),
                _ => None,
            }
        }
    })
}
