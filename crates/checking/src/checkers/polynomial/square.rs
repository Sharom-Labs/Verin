//! Independent instantiation of a shared exact ring proof. Only the proof
//! of the universally quantified schema is cached, never a caller's claim.

use std::{
    convert::Infallible,
    sync::atomic::{AtomicBool, Ordering::Relaxed},
};

use verin_arithmetic::{ArithmeticError, Integer, Rational};
use verin_kernel::{BuiltinFunction as B, Ctx, Error, ErrorKind, Expr, NodeView};

use crate::core::{
    claim::{Subject, proves},
    closed::{Kind, Op},
};

// Share the schema between the proof and its instantiation, not with
// the generator. A change to any term here changes what the core proves.
fn terms<T, E>(
    a: impl Fn() -> T,
    b: impl Fn() -> T,
    two: impl Fn() -> T,
    power: impl Fn(T, T) -> Result<T, E>,
    product: impl Fn(T, T, T) -> Result<T, E>,
) -> Result<[T; 3], E> {
    Ok([
        power(a(), two())?,
        power(b(), two())?,
        product(two(), a(), b())?,
    ])
}

fn schema(ctx: &Ctx<'_>) -> Result<bool, Error> {
    static PROVED: AtomicBool = AtomicBool::new(false);
    if PROVED.load(Relaxed) {
        return Ok(true);
    }
    let bin = |op, a, b| Kind::Binary(op, Box::new(a), Box::new(b));
    let two = || Kind::Literal(0);
    let lhs = bin(
        Op::Power(None),
        bin(Op::Add, Kind::Atom(0), Kind::Atom(1)),
        two(),
    );
    let Ok::<_, Infallible>([a, b, cross]) = terms(
        || Kind::Atom(0),
        || Kind::Atom(1),
        two,
        |x, y| Ok(bin(Op::Power(None), x, y)),
        |x, y, z| Ok(bin(Op::Multiply, x, bin(Op::Multiply, y, z))),
    );
    let rhs = bin(Op::Add, a, bin(Op::Add, b, cross));
    match proves(
        2,
        &Subject::Value(lhs),
        &Subject::Value(rhs),
        &[Rational::from_integer(Integer::from_i64(2))],
        ctx.run(),
    ) {
        Ok(true) => {
            PROVED.store(true, Relaxed);
            Ok(true)
        }
        Ok(false) => Ok(false),
        Err(ArithmeticError::Interrupted(interrupt)) => Err(interrupt.into()),
        Err(_) => Ok(false),
    }
}

/// The input determines the two substitutions. Match every term of the
/// output, allowing only permutation, against the instantiated schema.
/// Ring operations are strict on partial scalar operands on both sides.
pub(in crate::checkers) fn square_instance(
    ctx: &Ctx<'_>,
    input: Expr,
    output: Expr,
) -> Result<bool, Error> {
    let NodeView::Call {
        function,
        arguments: [sum, two],
    } = ctx.view(input)?
    else {
        return Ok(false);
    };
    if function != B::Power.id()
        || !matches!(ctx.view(*two)?, NodeView::Integer(n) if n.to_i64() == Some(2))
    {
        return Ok(false);
    }
    let NodeView::Call {
        function,
        arguments: [a, b],
    } = ctx.view(*sum)?
    else {
        return Ok(false);
    };
    if function != B::Add.id() {
        return Ok(false);
    }
    let NodeView::Call {
        function,
        arguments: [x, y, z],
    } = ctx.view(output)?
    else {
        return Ok(false);
    };
    if function != B::Add.id()
        || !ctx.facts(*a)?.is_finite_scalar()
        || !ctx.facts(*b)?.is_finite_scalar()
    {
        return Ok(false);
    }
    let instantiate = || -> Result<bool, Error> {
        let mut actual = [*x, *y, *z];
        let expected = terms(
            || *a,
            || *b,
            || *two,
            |x, y| ctx.power(x, y),
            |x, y, z| ctx.construct_builtin(B::Multiply, &[x, y, z]),
        )?;
        for (i, term) in expected.into_iter().enumerate() {
            let Some(found) = actual[i..].iter().position(|&part| part == term) else {
                return Ok(false);
            };
            actual.swap(i, i + found);
        }
        Ok(true)
    };
    match instantiate() {
        // The matched terms contain only arithmetic, 2, and the two
        // substitutions. Still check the symbols inside either operand.
        Ok(true) => Ok(crate::scalars::finite_symbols(ctx, &[*a, *b])? && schema(ctx)?),
        Ok(false) => Ok(false),
        Err(err) if matches!(err.kind, ErrorKind::Interrupted { .. }) => Err(err),
        Err(_) => Ok(false),
    }
}
