//! Rationalize bounded real radical extensions before giving up. For a
//! fractional power of a linear fractional function, use its positive
//! root as coordinate. A quadratic square root can instead use an Euler
//! coordinate through a rational point of its conic.
//!
//! A linear fractional radicand `(a x + c)/(h x + j)` with parameters is
//! charted even when `a j − c h` may vanish: the chart's answer holds where
//! it does not, and the points where it does are integrated again with a
//! parameter solved for ([`crate::cases::split`]); there the radicand is
//! constant. Two radicals of linear functions become one radical of their
//! ratio first ([`merge`]).

mod binomial;
mod euler;
mod merge;
mod quadratic;

use verin_kernel::{
    BuiltinFunction as B, Ctx, Error, ErrorKind, Expr, IdSet, NodeView, SymbolOptions, Truth,
};
use verin_polynomials::MultivariateIntegerPolynomial;
use verin_rewriting::{decide_condition, is_complete, substitute_exact};

use crate::{
    build::Expressible,
    dependence::Dependence,
    field::{Field, ParameterField},
    operation::{Integrator, Method},
    reading, risch,
};

const MAX_NODES: usize = 96;

/// Which changes of coordinate to try. `auto` tries the charts that need
/// no case split before Rubi's rules (which read many such integrands
/// directly and more cheaply), and the rest only after them.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Charts {
    /// Charts whose determinant is decided nonzero, and the recurrences.
    Settled,
    /// Only what `Settled` leaves out: charts split on a determinant that
    /// may vanish, and two linear radicals merged into one.
    Split,
    /// Both.
    Every,
}
const MAX_CHARTS: u32 = 3;

struct Power {
    expression: Expr,
    base: Expr,
    numerator: i64,
    denominator: i64,
}

fn powers(ctx: &Ctx<'_>, x: Expr, e: Expr) -> Result<Vec<Power>, Error> {
    let mut stack = vec![e];
    let mut seen = IdSet::default();
    let mut result = Vec::new();
    let mut dependence = Dependence::new(x);
    while let Some(expression) = stack.pop() {
        if !seen.insert(expression) {
            continue;
        }
        if seen.len() > MAX_NODES {
            return Ok(vec![]);
        }
        if let NodeView::Call {
            function,
            arguments,
        } = ctx.view(expression)?
            && [B::Add.id(), B::Multiply.id(), B::Power.id()].contains(&function)
        {
            if function == B::Power.id()
                && let NodeView::Rational(p) = ctx.view(arguments[1])?
                && let (Some(numerator @ -32..=32), Some(denominator @ 2..=8)) =
                    (p.numerator().to_i64(), p.denominator().to_i64())
                && dependence.mentions(ctx, arguments[0])?
            {
                result.push(Power {
                    expression,
                    base: arguments[0],
                    numerator,
                    denominator,
                });
            }
            stack.extend_from_slice(arguments);
        }
    }
    // Descendants precede their parents: an inner chart may turn a
    // previously nonrational outer radicand into a polynomial.
    result.reverse();
    Ok(result)
}

struct Chart {
    /// Where to evaluate the primitive, the inverse x(t), and the
    /// positive root of the chosen degree expressed in t.
    variable: Expr,
    at: Expr,
    inverse: Expr,
    root: Expr,
    /// When `a j − c h` may vanish: its numerator over the radicand's
    /// parameters, which the answer is split on.
    degenerate: Option<(MultivariateIntegerPolynomial, Vec<Expr>)>,
}

fn chart(
    i: &Integrator<'_, '_>,
    base: Expr,
    degree: i64,
    depth: u32,
    extended: bool,
    charts: Charts,
) -> Result<Option<Chart>, Error> {
    let ctx = i.ctx;
    let mut dep = Dependence::new(i.variable);
    let Some(parameters) = reading::parameters(ctx, &mut dep, base)? else {
        return Ok(None);
    };
    let b = i.builder(parameters)?;
    if !b.real {
        return Ok(None);
    }
    let k = ParameterField::new(ctx, b.parameters.len());
    let f = reading::read(&k, &dep, &b.parameters, base)?;
    let d = f.denominator.degree_or_zero();
    let n = f.numerator.degree_or_zero();
    let zero = b.integer(0)?;
    if f.denominator.is_zero() {
        return Ok(None);
    }
    let neg = |expr| b.multiply(&[b.integer(-1)?, expr]);
    let sub = |a, c| b.add(&[a, neg(c)?]);
    let pow = |e, n| ctx.power(e, b.integer(n)?);
    let nonzero = |u| {
        let neq = ctx.construct_builtin(B::NotEqual, &[u, zero])?;
        Ok::<_, Error>(
            decide_condition(ctx, neq)?.where_defined(crate::DOMAIN_IS_ATTACHED) == Truth::True,
        )
    };
    if n <= 1 && d <= 1 && (!extended || depth != 0) {
        let a = k.expression(&b, &f.numerator.coefficient(&k, 1))?;
        let c = k.expression(&b, &f.numerator.coefficient(&k, 0))?;
        let h = k.expression(&b, &f.denominator.coefficient(&k, 1))?;
        let j = k.expression(&b, &f.denominator.coefficient(&k, 0))?;
        let mut degenerate = None;
        let determinant = sub(ctx.multiply(a, j)?, ctx.multiply(c, h)?)?;
        if !nonzero(determinant)? {
            // A zero determinant would make N/D the constant a/h when
            // h is nonzero. If that constant is nonpositive, this chart's
            // positive-base guard already excludes the degeneration.
            let excluded = nonzero(h)? && {
                let nonpositive =
                    ctx.construct_builtin(B::LessOrEqual, &[b.divide(a, h)?, zero])?;
                decide_condition(ctx, nonpositive)?.where_defined(crate::DOMAIN_IS_ATTACHED)
                    == Truth::True
            };
            if !excluded {
                if charts == Charts::Settled {
                    return Ok(None);
                }
                // Otherwise chart where the determinant is nonzero, and
                // split on its numerator (a parameter polynomial).
                let vanishes = ctx.construct_builtin(B::Equal, &[determinant, zero])?;
                let determinant = k.subtract(
                    &k.multiply(
                        &f.numerator.coefficient(&k, 1),
                        &f.denominator.coefficient(&k, 0),
                    )?,
                    &k.multiply(
                        &f.numerator.coefficient(&k, 0),
                        &f.denominator.coefficient(&k, 1),
                    )?,
                )?;
                if k.is_zero(&determinant)
                    || decide_condition(ctx, vanishes)?.where_defined(crate::DOMAIN_IS_ATTACHED)
                        == Truth::True
                {
                    return Ok(None);
                }
                degenerate = Some((determinant.numerator, b.parameters.clone()));
            }
        }
        let t = coordinate(ctx, depth, true)?;
        let u = pow(t, degree)?;
        let inverse = b.divide(sub(ctx.multiply(j, u)?, c)?, sub(a, ctx.multiply(h, u)?)?)?;
        let at = ctx.power(
            base,
            ctx.rational(verin_kernel::Rational::new(
                verin_kernel::Integer::ONE,
                verin_kernel::Integer::from_i64(degree),
                ctx.run(),
            )?)?,
        )?;
        return Ok(Some(Chart {
            variable: t,
            at,
            inverse,
            root: t,
            degenerate,
        }));
    }
    let parameter_limit = if extended { 3 } else { 0 };
    if n != 2 || d != 0 || degree != 2 || b.parameters.len() > parameter_limit {
        return Ok(None);
    }
    let coeff = |j| {
        k.expression(
            &b,
            &k.divide(
                &f.numerator.coefficient(&k, j),
                &f.denominator.coefficient(&k, 0),
            )?,
        )
    };
    let [a, h, c] = [coeff(2)?, coeff(1)?, coeff(0)?];
    let two = b.integer(2)?;
    let discriminant = sub(pow(h, 2)?, b.multiply(&[b.integer(4)?, a, c])?)?;
    let t = coordinate(ctx, depth, false)?;
    if discriminant == zero && !extended {
        let shift = b.divide(h, ctx.multiply(two, a)?)?;
        let line = b.add(&[i.variable, shift])?;
        let positive = |e| {
            let condition = ctx.construct_builtin(B::Greater, &[e, zero])?;
            Ok::<_, Error>(
                decide_condition(ctx, condition)?.where_defined(crate::DOMAIN_IS_ATTACHED)
                    == Truth::True,
            )
        };
        if !positive(a)? {
            return Ok(None);
        }
        let sign = if positive(line)? {
            1
        } else if positive(neg(line)?)? {
            -1
        } else {
            return Ok(None);
        };
        let root = b.multiply(&[b.integer(sign)?, b.square_root(a)?, b.add(&[t, shift])?])?;
        return Ok(Some(Chart {
            variable: t,
            at: i.variable,
            inverse: t,
            root,
            degenerate: None,
        }));
    }
    euler::chart(&b, base, t, [a, h, c], discriminant, extended)
}

fn coordinate(ctx: &Ctx<'_>, depth: u32, positive: bool) -> Result<Expr, Error> {
    let name = if positive { "PositiveReals" } else { "Reals" };
    let domain = ctx.construct(
        ctx.registry()
            .function(name)
            .ok_or_else(|| crate::internal("an integration coordinate domain is not registered"))?,
        &[],
    )?;
    ctx.fresh_symbol(
        u32::MAX - 2 * depth - u32::from(positive),
        SymbolOptions {
            domain: Some(domain),
            ..Default::default()
        },
    )
}

/// An affine radicand needs no change beyond the power rule and
/// polynomial multiplication; leave Rubi its direct rules for it.
fn affine(ctx: &Ctx<'_>, x: Expr, e: Expr) -> Result<bool, Error> {
    let mut dep = Dependence::new(x);
    let terms = match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if function == B::Add.id() => arguments,
        _ => std::slice::from_ref(&e),
    };
    for &term in terms {
        if term == x || !dep.mentions(ctx, term)? {
            continue;
        }
        let NodeView::Call {
            function,
            arguments,
        } = ctx.view(term)?
        else {
            return Ok(false);
        };
        if function != B::Multiply.id() || !arguments.contains(&x) {
            return Ok(false);
        }
        let mut seen = false;
        for &factor in arguments {
            if factor == x && !seen {
                seen = true;
            } else if dep.mentions(ctx, factor)? {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// Whether to leave a lone radical to Rubi before trying charts. Rubi
/// can read an affine power directly, and a bare reciprocal square root
/// is a base case of the quadratic recurrence, not a reduction step.
fn prefer_rubi(i: &Integrator<'_, '_>, e: Expr, radicals: &[Power]) -> Result<bool, Error> {
    let [p] = radicals else { return Ok(false) };
    if p.numerator == -1 && p.denominator == 2 {
        if e == p.expression {
            return Ok(true);
        }
        if let NodeView::Call {
            function,
            arguments,
        } = i.ctx.view(e)?
            && function == B::Multiply.id()
            && arguments.contains(&p.expression)
        {
            let mut dep = Dependence::new(i.variable);
            let mut bare = true;
            for &factor in arguments {
                if factor != p.expression && dep.mentions(i.ctx, factor)? {
                    bare = false;
                    break;
                }
            }
            if bare {
                return Ok(true);
            }
        }
    }
    affine(i.ctx, i.variable, p.base)
}

pub(crate) enum Early {
    Defer,
    NoAnswer,
    Found(Expr),
}

#[cold]
#[inline(never)]
pub(crate) fn integrate_early(i: &Integrator<'_, '_>, e: Expr, cases: u32) -> Result<Early, Error> {
    if !i.is_real(i.variable)? {
        return Ok(Early::NoAnswer);
    }
    let attempt = (|| {
        let radicals = powers(i.ctx, i.variable, e)?;
        if prefer_rubi(i, e, &radicals)? {
            return Ok(Early::Defer);
        }
        Ok(
            match with_radicals(i, e, &radicals, cases, Charts::Settled)? {
                Some(answer) => Early::Found(answer),
                None => Early::NoAnswer,
            },
        )
    })();
    match attempt {
        Err(Error {
            kind: ErrorKind::Undefined { .. },
            ..
        }) => Ok(Early::NoAnswer),
        other => other,
    }
}

/// `∫ e` through a change of coordinates that rationalizes its radicals;
/// `cases` is the depth of parameter case splits already around `e`.
pub(crate) fn integrate(
    i: &Integrator<'_, '_>,
    e: Expr,
    cases: u32,
    charts: Charts,
) -> Result<Option<Expr>, Error> {
    if !i.is_real(i.variable)? {
        return Ok(None);
    }
    match powers(i.ctx, i.variable, e)
        .and_then(|radicals| with_radicals(i, e, &radicals, cases, charts))
    {
        Err(error) if matches!(error.kind, ErrorKind::Undefined { .. }) => Ok(None),
        other => other,
    }
}

fn with_radicals(
    i: &Integrator<'_, '_>,
    e: Expr,
    radicals: &[Power],
    cases: u32,
    charts: Charts,
) -> Result<Option<Expr>, Error> {
    if radicals.is_empty() {
        return Ok(None);
    }
    if let Some(v) = solve(i, e, 0, radicals, false, cases, charts)? {
        return Ok(Some(v));
    }
    if charts != Charts::Settled
        && let Some(v) = merge::integrate(i, e, radicals, cases)?
    {
        return Ok(Some(v));
    }
    if charts == Charts::Split {
        return Ok(None);
    }
    if let Some(v) = quadratic::integrate(i, e, radicals)? {
        return Ok(Some(v));
    }
    if let Some(v) = binomial::try_integrate(i, e)? {
        return Ok(Some(v));
    }
    // Late chart: its algebraic coefficients can be much costlier
    // than the dedicated quadratic recurrence or rational charts.
    solve(i, e, 0, radicals, true, cases, charts)
}

fn solve(
    i: &Integrator<'_, '_>,
    e: Expr,
    depth: u32,
    radicals: &[Power],
    extended: bool,
    cases: u32,
    charts: Charts,
) -> Result<Option<Expr>, Error> {
    if depth == MAX_CHARTS || radicals.is_empty() {
        return Ok(None);
    }
    let ctx = i.ctx;
    let b = i.builder(vec![])?;
    let mut tried = Vec::new();
    for p in radicals {
        if tried.contains(&(p.base, p.denominator)) {
            continue;
        }
        tried.push((p.base, p.denominator));
        if tried.len() > MAX_CHARTS as usize {
            break;
        }
        let Some(c) = chart(i, p.base, p.denominator, depth, extended, charts)? else {
            continue;
        };
        if charts == Charts::Split && c.degenerate.is_none() {
            continue;
        }
        let t = c.variable;
        let lower = Integrator {
            ctx,
            variable: t,
            method: Method::Algorithms,
            rubi_depth: None,
            citations: Default::default(),
            partial_guards: None,
        };
        let mut replacements = vec![(i.variable, c.inverse)];
        for r in radicals
            .iter()
            .filter(|r| r.base == p.base && p.denominator % r.denominator == 0)
        {
            replacements.push((
                r.expression,
                ctx.power(
                    c.root,
                    b.integer(r.numerator * (p.denominator / r.denominator))?,
                )?,
            ));
        }
        let transformed = substitute_exact(ctx, e, &replacements)?;
        let Some(jacobian) = risch::derivative(&lower.builder(vec![])?, c.inverse)? else {
            continue;
        };
        let differential = ctx.multiply(transformed, jacobian)?;
        // Intermediate construction guards describe this chart in its own
        // coordinate. Pull them back alongside the result, not into the
        // differential field as extra indeterminates.
        let (body, guards) = match ctx.view(differential)? {
            NodeView::Guarded { value, conditions } => (value, conditions.to_vec()),
            _ => (differential, vec![]),
        };
        let primitive = lower.solve(body, 0)?;
        let primitive = if let Some(v) = primitive
            && is_complete(ctx, v)?
        {
            v
        } else if let Some(v) = solve(
            &lower,
            body,
            depth + 1,
            &powers(ctx, t, body)?,
            extended,
            0,
            // A new coordinate: nothing in it was tried before.
            if charts == Charts::Split {
                Charts::Every
            } else {
                charts
            },
        )? {
            v
        } else {
            continue;
        };
        let primitive = ctx.guarded(primitive, &guards)?;
        let result = substitute_exact(ctx, primitive, &[(t, c.at)])?;
        let positive = ctx.construct_builtin(B::Greater, &[p.base, b.integer(0)?])?;
        let mut result = i.with_derivative_guards(ctx.guarded(result, &[positive])?)?;
        if let Some((determinant, parameters)) = c.degenerate {
            // The points where the radicand is constant, integrated again.
            let builder = i.builder(parameters)?;
            result = crate::cases::split_with(
                i,
                &builder,
                e,
                result,
                &[determinant],
                cases,
                &|special, cases| again(i, special, cases),
            )?;
        }
        // A degenerate branch left unevaluated must not preempt the
        // other methods.
        if !is_complete(ctx, result)? {
            continue;
        }
        if depth != 0 || i.checked_candidate(e, result)? {
            return Ok(Some(result));
        }
    }
    Ok(None)
}

/// `∫ e` where a chart's radicand is constant. Its other radicals still
/// need changes of coordinates, which the algorithms behind Rubi's
/// residuals do not otherwise try.
fn again(i: &Integrator<'_, '_>, e: Expr, cases: u32) -> Result<Expr, Error> {
    let ctx = i.ctx;
    let e = constant_radicands(i, e)?;
    let (body, guards) = match ctx.view(e)? {
        NodeView::Guarded { value, conditions } => (value, conditions),
        _ => (e, &[][..]),
    };
    // A specialized radicand may give a constant radical as a factor.
    // Keep it outside the search: treating it as a field generator can
    // introduce a spurious case on that generator being zero.
    let mut scale = Vec::new();
    let mut integrand = body;
    if let NodeView::Call {
        function,
        arguments,
    } = ctx.view(body)?
        && function == B::Multiply.id()
    {
        let mut dep = Dependence::new(i.variable);
        let mut factors = Vec::new();
        for &factor in arguments {
            if dep.mentions(ctx, factor)? {
                factors.push(factor);
            } else {
                scale.push(factor);
            }
        }
        integrand = ctx.construct_builtin(B::Multiply, &factors)?;
    }
    let mut value = i.integrate(integrand, cases)?;
    if i.method == Method::Algorithms
        && !is_complete(ctx, value)?
        && let Some(answer) = i.change_coordinates(integrand, cases)?
        && is_complete(ctx, answer)?
    {
        value = answer;
    }
    scale.push(value);
    ctx.guarded(ctx.construct_builtin(B::Multiply, &scale)?, guards)
}

/// `e` with each fractional power of a radicand that reads as a constant
/// (`(3 x + 3 b/2)/(2 x + b)` is `3/2` wherever it is defined) taken of that
/// constant: equal wherever `e` is defined.
fn constant_radicands(i: &Integrator<'_, '_>, e: Expr) -> Result<Expr, Error> {
    let ctx = i.ctx;
    let mut replacements = Vec::new();
    for r in powers(ctx, i.variable, e)? {
        let mut dependence = Dependence::new(i.variable);
        let Some(parameters) = reading::parameters(ctx, &mut dependence, r.base)? else {
            continue;
        };
        let b = i.builder(parameters)?;
        let k = ParameterField::new(ctx, b.parameters.len());
        let f = match reading::read(&k, &dependence, &b.parameters, r.base) {
            Ok(f) => f,
            Err(error) if matches!(error.kind, ErrorKind::Undefined { .. }) => continue,
            Err(error) => return Err(error),
        };
        // N/D is the constant lc(N)/lc(D) when N lc(D) = D lc(N).
        if f.denominator.is_zero()
            || f.numerator.is_zero()
            || f.numerator.degree_or_zero() != f.denominator.degree_or_zero()
        {
            continue;
        }
        let (n, d) = (
            f.numerator.leading_coefficient(&k),
            f.denominator.leading_coefficient(&k),
        );
        let cross = crate::polynomial::subtract(
            &k,
            &crate::polynomial::scale(&k, &f.numerator, &d)?,
            &crate::polynomial::scale(&k, &f.denominator, &n)?,
        )?;
        if !cross.is_zero() {
            continue;
        }
        let constant = k.expression(&b, &k.divide(&n, &d)?)?;
        let exponent = ctx.rational(verin_kernel::Rational::new(
            verin_kernel::Integer::from_i64(r.numerator),
            verin_kernel::Integer::from_i64(r.denominator),
            ctx.run(),
        )?)?;
        replacements.push((r.expression, ctx.power(constant, exponent)?));
    }
    if replacements.is_empty() {
        return Ok(e);
    }
    substitute_exact(ctx, e, &replacements)
}
