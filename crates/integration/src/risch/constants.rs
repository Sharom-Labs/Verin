//! Exact-rate exponential RDEs over exactly presented constant extensions.
use super::*;
use crate::{
    build::Expressible,
    field::{ExtensionField, RationalField},
    polynomial::Pair,
};
use tower::{Decision, Obstruction};
use verin_kernel::{Rational, SymbolOptions};
use verin_polynomials::RationalPolynomial;

enum Constant {
    Transcendental,
    Algebraic(Polynomial<Rational>),
}

fn rational_value(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Rational>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Integer(n) => Some(Rational::from_integer(n.clone())),
        NodeView::Rational(q) => Some(q.clone()),
        _ => None,
    })
}

/// Classify a single generator; do not assume algebraic independence of
/// several constants. Hermite–Lindemann covers exp(q) for nonzero rational
/// q and log(q) for positive rational q != 1.
fn constant(k: &RationalField<'_, '_>, e: Expr) -> Result<Option<Constant>, Error> {
    let ctx = k.ctx;
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(e)?
    else {
        return Ok(None);
    };
    let registry = ctx.registry();
    Ok(match arguments {
        [] if ["pi", "E"]
            .iter()
            .any(|name| registry.function(name) == Some(function)) =>
        {
            Some(Constant::Transcendental)
        }
        [a] if function == B::Log.id() || function == B::Exp.id() => {
            let Some(a) = rational_value(ctx, *a)? else {
                return Ok(None);
            };
            let transcendental = if function == B::Log.id() {
                a.signum() > 0 && a != Rational::ONE
            } else {
                !a.is_zero()
            };
            transcendental.then_some(Constant::Transcendental)
        }
        [a, n] if function == B::Power.id() => {
            let (Some(a), Some(n)) = (rational_value(ctx, *a)?, rational_value(ctx, *n)?) else {
                return Ok(None);
            };
            let (Some(numerator @ -16..=16), Some(degree @ 2..=16)) =
                (n.numerator().to_i64(), n.denominator().to_i64())
            else {
                return Ok(None);
            };
            if a.is_zero() {
                return Ok(None);
            }
            let mut coefficients = vec![Rational::ZERO; degree as usize + 1];
            coefficients[0] = a.power(numerator, ctx.run())?.negate();
            coefficients[degree as usize] = Rational::ONE;
            minimal(k, coefficients, a.signum() > 0)?.map(Constant::Algebraic)
        }
        [lambda, _] if registry.function("root") == Some(function) => {
            // `root` gives an exact selected root of its defining
            // rational polynomial. Accept it here only with an
            // irreducible modulus, not merely a vanishing polynomial.
            let t = ctx.fresh_symbol(u32::MAX - 201, SymbolOptions::default())?;
            let polynomial = verin_rewriting::binder::instantiate(ctx, *lambda, &[t])?;
            let dep = &mut Dependence::new(t);
            if !reading::parameters(ctx, dep, polynomial)?.is_some_and(|p| p.is_empty()) {
                return Ok(None);
            }
            let field = &K::new(ctx, 0);
            let f = reading::read(field, dep, &[], polynomial)?;
            if f.denominator.degree() != Some(0) || !matches!(f.numerator.degree(), Some(1..=16)) {
                return Ok(None);
            }
            // The nonzero constant denominator cannot change the roots.
            let Some(coefficients) = field.rational_coefficients(&f.numerator) else {
                return Ok(None);
            };
            minimal(k, coefficients, false)?.map(Constant::Algebraic)
        }
        _ => None,
    })
}

fn minimal(
    k: &RationalField<'_, '_>,
    coefficients: Vec<Rational>,
    unique_positive_root: bool,
) -> Result<Option<Polynomial<Rational>>, Error> {
    let run = k.ctx.run();
    let polynomial = RationalPolynomial::new(coefficients);
    let factorization = polynomial.factor(run).map_err(crate::polynomial_error)?;
    if let [(factor, 1)] = factorization.factors.as_slice() {
        return Ok(Some(Polynomial::new(k, factor.coefficients().to_vec())));
    }
    if unique_positive_root {
        // A positive rational base to a rational power is the unique
        // positive real zero of t^n - a^m. Sturm selects its factor
        // exactly, even if this polynomial has smaller rational factors.
        for (factor, _) in &factorization.factors {
            let (_, integer) = factor
                .content_and_primitive_part(run)
                .map_err(crate::polynomial_error)?;
            if integer
                .real_root_count(Some(&Rational::ZERO), None, run)
                .map_err(crate::polynomial_error)?
                == Some(1)
            {
                return Ok(Some(Polynomial::new(k, factor.coefficients().to_vec())));
            }
        }
    }
    Ok(None)
}

pub(super) fn exponential(b: &Builder<'_, '_>, e: Expr) -> Result<Decision<Expr>, Error> {
    let ctx = b.ctx;
    let x = b.variable;
    let mut dep = Dependence::new(x);
    let mut factors = args(ctx, e, B::Multiply)?;
    let mut selected = None;
    for (i, &t) in factors.iter().enumerate() {
        if let NodeView::Call {
            function,
            arguments: &[u],
        } = ctx.view(t)?
            && function == B::Exp.id()
            && dep.mentions(ctx, u)?
        {
            if selected.is_some() {
                return Ok(Decision::Unsupported);
            }
            selected = Some((i, t, u));
        }
    }
    let Some((i, t, u)) = selected else {
        return Ok(Decision::Unsupported);
    };
    let Some(parameters) = reading::parameters(ctx, &mut dep, u)? else {
        return Ok(Decision::Unsupported);
    };
    let &[c] = parameters.as_slice() else {
        return Ok(Decision::Unsupported);
    };
    let q = &RationalField { ctx };
    let Some(kind) = constant(q, c)? else {
        return Ok(Decision::Unsupported);
    };
    factors.remove(i);
    let a = b.multiply(&factors)?;
    if !reading::parameters(ctx, &mut dep, a)?.is_some_and(|ps| ps.iter().all(|v| *v == c)) {
        return Ok(Decision::Unsupported);
    }
    let k = &K::new(ctx, 1);
    let read = |e| reading::read(k, &dep, &parameters, e);
    let argument = read(u)?;
    let input = read(a)?;
    match kind {
        Constant::Transcendental => {
            let coefficient_builder = Builder { parameters, ..*b };
            solve(
                k,
                b,
                t,
                (argument.numerator, argument.denominator),
                (input.numerator, input.denominator),
                |v| k.expression(&coefficient_builder, v),
            )
        }
        Constant::Algebraic(modulus) => {
            let k = &ExtensionField::new(q, &modulus)?;
            let Some(argument) = specialize(k, argument)? else {
                return Ok(Decision::Unsupported);
            };
            let Some(input) = specialize(k, input)? else {
                return Ok(Decision::Unsupported);
            };
            solve(k, b, t, argument, input, |v| build::polynomial(q, b, v, c))
        }
    }
}

/// Specialize the unsimplified rational functions before dividing by
/// any x-leading coefficients or making a degree/nonzero deduction.
fn specialize(
    k: &ExtensionField<'_, RationalField<'_, '_>>,
    value: reading::Fraction,
) -> Result<Option<Pair<Polynomial<Rational>>>, Error> {
    let reduce = |p: &verin_polynomials::MultivariateIntegerPolynomial| {
        Ok::<_, Error>(p::divide_with_remainder(k.base, &base::dense(k.base, p)?, &k.modulus)?.1)
    };
    let convert = |v: &P| -> Result<Option<_>, Error> {
        let mut coefficients = Vec::with_capacity(v.coefficients().len());
        for c in v.coefficients() {
            let d = reduce(&c.denominator)?;
            if d.is_zero() {
                return Ok(None);
            }
            coefficients.push(k.divide(&reduce(&c.numerator)?, &d)?);
        }
        Ok(Some(Polynomial::new(k, coefficients)))
    };
    let (Some(n), Some(d)) = (convert(&value.numerator)?, convert(&value.denominator)?) else {
        return Ok(None);
    };
    Ok((!d.is_zero()).then_some((n, d)))
}

fn solve<C: Field>(
    k: &C,
    b: &Builder<'_, '_>,
    t: Expr,
    (un, ud): Pair<C::Element>,
    (a, d): Pair<C::Element>,
    write: impl Fn(&C::Element) -> Result<Expr, Error>,
) -> Result<Decision<Expr>, Error> {
    let (u, v) = rational::lowest_terms(k, &un, &ud)?;
    let du = p::derivative(k, &u)?;
    let (h, den) = if v.degree() == Some(0) {
        (du, v)
    } else {
        let n = p::subtract(
            k,
            &p::multiply(k, &du, &v)?,
            &p::multiply(k, &u, &p::derivative(k, &v)?)?,
        )?;
        rational::lowest_terms(k, &n, &p::multiply(k, &v, &v)?)?
    };
    // A nonzero rational derivative cannot be a rational logarithmic
    // derivative: it has a multiple pole or a nonzero polynomial part.
    if h.is_zero() {
        return Ok(Decision::Unsupported);
    }
    let (a, d) = rational::lowest_terms(k, &a, &d)?;
    let (y, remainder) = base::exact_exponential(k, [&h, &den], [&a, &d])?;
    if let Some(degree) = remainder.degree() {
        return Ok(Decision::NonElementary(Obstruction::ExponentialRde {
            power: 1,
            degree,
        }));
    }
    let at = |poly: &Polynomial<C::Element>| {
        let coefficients = poly
            .coefficients()
            .iter()
            .map(&write)
            .collect::<Result<Vec<_>, _>>()?;
        b.polynomial_at(&coefficients, b.variable)
    };
    // The general rational-rate image uses the full denominator of
    // the right side. Reduce that answer before returning it; keep the
    // polynomial-rate path free of the extra gcd.
    let (y, d) = if den.degree() == Some(0) {
        (y, d)
    } else {
        rational::lowest_terms(k, &y, &d)?
    };
    b.divide(b.multiply(&[t, at(&y)?])?, at(&d)?)
        .map(Decision::Elementary)
}
