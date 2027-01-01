//! Polynomial integration by parts at one affine exponential or wave
//! with parameters. Work over the rational parameter field so every
//! degree-lowering step and the zero-slope specialization are exact.

use verin_kernel::{BuiltinFunction as B, Error, Expr, NodeView, Truth};
use verin_rewriting::decide_condition;

use crate::{
    build::{Builder, Expressible, polynomial},
    dependence::Dependence,
    field::{Field, ParameterField, ParameterFraction},
    operation::Integrator,
    polynomial::{self as poly, Polynomial},
    reading,
};

enum Mode {
    Exp,
    Sin,
    Cos,
    Sinh,
    Cosh,
}

impl Mode {
    fn read(b: &Builder<'_, '_>, function: verin_kernel::FunctionId) -> Option<Self> {
        let ctx = b.ctx;
        if function == B::Exp.id() {
            Some(Self::Exp)
        } else if function == B::Sin.id() {
            Some(Self::Sin)
        } else if function == B::Cos.id() {
            Some(Self::Cos)
        } else if Some(function) == ctx.registry().function("sinh") {
            Some(Self::Sinh)
        } else if Some(function) == ctx.registry().function("cosh") {
            Some(Self::Cosh)
        } else {
            None
        }
    }

    fn expression(&self, b: &Builder<'_, '_>, argument: Expr) -> Result<Expr, Error> {
        b.function(
            match self {
                Self::Exp => "exp",
                Self::Sin => "sin",
                Self::Cos => "cos",
                Self::Sinh => "sinh",
                Self::Cosh => "cosh",
            },
            argument,
        )
    }

    /// An antiderivative in the phase coordinate and its sign. The
    /// next coefficient in integration by parts is minus P'/slope.
    fn primitive(self) -> (Self, bool) {
        match self {
            Self::Exp => (Self::Exp, false),
            Self::Sin => (Self::Cos, true),
            Self::Cos => (Self::Sin, false),
            Self::Sinh => (Self::Cosh, false),
            Self::Cosh => (Self::Sinh, false),
        }
    }
}

pub(crate) fn integrate(i: &Integrator<'_, '_>, input: Expr) -> Result<Option<Expr>, Error> {
    let ctx = i.ctx;
    let NodeView::Call {
        function,
        arguments: factors,
    } = ctx.view(input)?
    else {
        return Ok(None);
    };
    if function != B::Multiply.id() {
        return Ok(None);
    }
    let b = i.builder(vec![])?;
    let mut dep = Dependence::new(i.variable);
    let mut found = None;
    let mut rest = Vec::new();
    for &factor in factors {
        if let NodeView::Call {
            function,
            arguments: &[phase],
        } = ctx.view(factor)?
            && let Some(mode) = Mode::read(&b, function)
            && dep.mentions(ctx, phase)?
        {
            if found.replace((mode, phase)).is_some() {
                return Ok(None);
            }
        } else {
            rest.push(factor);
        }
    }
    let Some((mut mode, phase)) = found else {
        return Ok(None);
    };
    let multiplier = b.multiply(&rest)?;
    let (Some(mut parameters), Some(other)) = (
        reading::parameters(ctx, &mut dep, phase)?,
        reading::parameters(ctx, &mut dep, multiplier)?,
    ) else {
        return Ok(None);
    };
    parameters.extend(other);
    parameters.sort_by(|a, b| ctx.compare(*a, *b));
    parameters.dedup();
    // Parameter-free instances already go through the differential algorithms.
    if parameters.is_empty() || parameters.len() > 6 {
        return Ok(None);
    }
    let b = i.builder(parameters)?;
    let k = ParameterField::new(ctx, b.parameters.len());
    let read = |e| -> Result<Option<Polynomial<ParameterFraction>>, Error> {
        let f = reading::read(&k, &dep, &b.parameters, e)?;
        if f.denominator.degree() != Some(0) || f.numerator.degree_or_zero() > 10 {
            return Ok(None);
        }
        Ok(Some(poly::scale(
            &k,
            &f.numerator,
            &k.inverse(&f.denominator.coefficient(&k, 0))?,
        )?))
    };
    let (Some(affine), Some(p)) = (read(phase)?, read(multiplier)?) else {
        return Ok(None);
    };
    if affine.degree() != Some(1) {
        return Ok(None);
    }
    let slope = affine.coefficient(&k, 1);
    let condition =
        ctx.construct_builtin(B::NotEqual, &[k.expression(&b, &slope)?, b.integer(0)?])?;
    let decision = decide_condition(ctx, condition)?.where_defined(crate::DOMAIN_IS_ATTACHED);
    if decision == Truth::False {
        return Ok(None);
    }
    let constant = if decision == Truth::True {
        None
    } else {
        let mut coefficients = vec![k.zero()];
        for (j, c) in p.coefficients().iter().enumerate() {
            coefficients.push(k.divide(c, &k.integer(j as i64 + 1)?)?);
        }
        let primitive = polynomial(&k, &b, &Polynomial::new(&k, coefficients), i.variable)?;
        Some(b.multiply(&[
            primitive,
            mode.expression(&b, k.expression(&b, &affine.coefficient(&k, 0))?)?,
        ])?)
    };
    let inverse = k.inverse(&slope)?;
    let mut p = p;
    let mut sum = Vec::new();
    while !p.is_zero() {
        let (next, negative) = mode.primitive();
        let scaled = poly::scale(&k, &p, &inverse)?;
        let value = polynomial(&k, &b, &scaled, i.variable)?;
        let wave = next.expression(&b, phase)?;
        sum.push(b.multiply(&[b.integer(if negative { -1 } else { 1 })?, value, wave])?);
        let sign = k.integer(if negative { 1 } else { -1 })?;
        p = poly::scale(&k, &poly::derivative(&k, &scaled)?, &sign)?;
        mode = next;
    }
    let generic = b.add(&sum)?;
    let answer = match constant {
        None => generic,
        Some(constant) => ctx.construct_builtin(
            B::Piecewise,
            &[
                generic,
                condition,
                constant,
                ctx.construct_builtin(B::True, &[])?,
            ],
        )?,
    };
    let answer = i.with_derivative_guards(answer)?;
    if i.checked_candidate(input, answer)? {
        Ok(Some(answer))
    } else {
        Ok(None)
    }
}
