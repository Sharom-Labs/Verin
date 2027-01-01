//! The functions that a tower reads, and each as a rational function of its
//! generator.
use super::*;
use verin_kernel::FunctionId;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Shape {
    Exp,
    Sinh,
    Cosh,
    Tanh,
    Coth,
    Sech,
    Csch,
    Sin,
    Cos,
    Sec,
    Csc,
    Tan,
    Cot,
    Log,
    Arctan,
    Artanh,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Family {
    Exponential,
    Circular,
    Primitive,
}

impl Shape {
    pub(super) fn of(ctx: &Ctx<'_>, function: FunctionId) -> Option<Shape> {
        for (builtin, shape) in [
            (B::Exp, Shape::Exp),
            (B::Log, Shape::Log),
            (B::Sin, Shape::Sin),
            (B::Cos, Shape::Cos),
            (B::Tan, Shape::Tan),
        ] {
            if function == builtin.id() {
                return Some(shape);
            }
        }
        for (name, shape) in [
            ("sinh", Shape::Sinh),
            ("cosh", Shape::Cosh),
            ("tanh", Shape::Tanh),
            ("coth", Shape::Coth),
            ("sech", Shape::Sech),
            ("csch", Shape::Csch),
            ("sec", Shape::Sec),
            ("csc", Shape::Csc),
            ("cot", Shape::Cot),
            ("arctan", Shape::Arctan),
            ("artanh", Shape::Artanh),
        ] {
            if Some(function) == ctx.registry().function(name) {
                return Some(shape);
            }
        }
        None
    }

    pub(super) fn family(self) -> Family {
        match self {
            Shape::Exp
            | Shape::Sinh
            | Shape::Cosh
            | Shape::Tanh
            | Shape::Coth
            | Shape::Sech
            | Shape::Csch => Family::Exponential,
            Shape::Sin | Shape::Cos | Shape::Sec | Shape::Csc | Shape::Tan | Shape::Cot => {
                Family::Circular
            }
            Shape::Log | Shape::Arctan | Shape::Artanh => Family::Primitive,
        }
    }

    /// Rational in the tangent of half the argument only.
    pub(super) fn needs_half(self) -> bool {
        matches!(self, Shape::Sin | Shape::Cos | Shape::Sec | Shape::Csc)
    }
}

/// An integer power; a negative one of zero is not a field element.
pub(super) fn power(k: &K<'_, '_>, base: &F, n: i64) -> Outcome<F> {
    if n < 0 && k.is_zero(base) {
        return Err(Stop::Unsupported);
    }
    let base = if n < 0 {
        k.inverse(base)?
    } else {
        base.clone()
    };
    let mut value = k.one();
    for _ in 0..n.unsigned_abs() {
        value = k.multiply(&value, &base)?;
    }
    Ok(value)
}

/// The derivative of a logarithm or an inverse function of `u`, given `Du`.
pub(super) fn primitive_rate(k: &K<'_, '_>, shape: Shape, u: &F, derivative: &F) -> Outcome<F> {
    let square = k.multiply(u, u)?;
    let denominator = match shape {
        Shape::Log => u.clone(),
        Shape::Arctan => k.add(&k.one(), &square)?,
        Shape::Artanh => k.subtract(&k.one(), &square)?,
        _ => return Err(crate::internal("not a primitive generator").into()),
    };
    if k.is_zero(&denominator) {
        return Err(Stop::Unsupported);
    }
    Ok(k.divide(derivative, &denominator)?)
}

/// A call in terms of its generator `t`.
pub(super) fn head_value(k: &K<'_, '_>, shape: Shape, multiple: i64, t: &F) -> Outcome<F> {
    let (numerator, denominator) = match shape.family() {
        Family::Primitive => return Ok(t.clone()),
        Family::Exponential => {
            // z = exp(u): sinh u = (z² − 1)/(2z), cosh u = (z² + 1)/(2z).
            let z = power(k, t, multiple)?;
            if shape == Shape::Exp {
                return Ok(z);
            }
            let square = k.multiply(&z, &z)?;
            let sinh = k.subtract(&square, &k.one())?;
            let cosh = k.add(&square, &k.one())?;
            let double = k.multiply(&z, &k.integer(2)?)?;
            match shape {
                Shape::Sinh => (sinh, double),
                Shape::Csch => (double, sinh),
                Shape::Cosh => (cosh, double),
                Shape::Sech => (double, cosh),
                Shape::Tanh => (sinh, cosh),
                _ => (cosh, sinh),
            }
        }
        Family::Circular => {
            // (1 + ⅈt)ᵐ = r + ⅈs has the angle of tan(m v), t = tan(v).
            let (mut r, mut s) = (k.one(), k.zero());
            for _ in 0..multiple.unsigned_abs() {
                (r, s) = (
                    k.subtract(&r, &k.multiply(&s, t)?)?,
                    k.add(&s, &k.multiply(&r, t)?)?,
                );
            }
            if multiple < 0 {
                s = k.negate(&s)?;
            }
            let (rr, ss) = (k.multiply(&r, &r)?, k.multiply(&s, &s)?);
            let norm = k.add(&rr, &ss)?;
            let cosine = k.subtract(&rr, &ss)?;
            let sine = k.multiply(&k.multiply(&r, &s)?, &k.integer(2)?)?;
            match shape {
                Shape::Tan => (s, r),
                Shape::Cot => (r, s),
                Shape::Sin => (sine, norm),
                Shape::Csc => (norm, sine),
                Shape::Cos => (cosine, norm),
                _ => (norm, cosine),
            }
        }
    };
    if k.is_zero(&denominator) {
        return Err(Stop::Unsupported);
    }
    Ok(k.divide(&numerator, &denominator)?)
}
