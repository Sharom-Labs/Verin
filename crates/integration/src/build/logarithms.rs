//! One logarithm term `Σ (α | q(α) = 0) α log(s(α, x))` as an expression.

use verin_kernel::{BuiltinFunction, Error, ErrorKind, Expr, Integer, NodeView, Rational};

use super::arctangent;
use super::{Builder, Expressible, polynomial};
use crate::field::{ExtensionField, Field, RationalField, is_not_a_field};
use crate::polynomial::{self as polynomials, Polynomial};
use crate::rational::LogarithmTerm;

/// Recover the argument of a magnitude even when construction has
/// distributed it over products or integer powers. An even power is
/// also nonnegative on the real chart if the final rational read succeeds.
pub(crate) fn absolute_argument(b: &Builder<'_, '_>, value: Expr) -> Result<Option<Expr>, Error> {
    let ctx = b.ctx;
    ctx.check()?;
    if match ctx.view(value)? {
        NodeView::Integer(n) => n.signum() >= 0,
        NodeView::Rational(q) => q.signum() >= 0,
        _ => false,
    } {
        return Ok(Some(value));
    }
    Ok(match ctx.view(value)? {
        NodeView::Call {
            function,
            arguments: [inner],
        } if function == BuiltinFunction::Magnitude.id() => Some(*inner),
        NodeView::Call {
            function,
            arguments,
        } if function == BuiltinFunction::Multiply.id() => {
            let mut factors = Vec::new();
            for &factor in arguments {
                let Some(inner) = absolute_argument(b, factor)? else {
                    return Ok(None);
                };
                factors.push(inner);
            }
            Some(b.multiply(&factors)?)
        }
        NodeView::Call {
            function,
            arguments: [base, exponent],
        } if function == BuiltinFunction::Power.id() => {
            let Some(n) = crate::reading::integer_exponent(ctx, *exponent)? else {
                return Ok(None);
            };
            if n % 2 == 0 {
                Some(value)
            } else if let Some(inner) = absolute_argument(b, *base)? {
                Some(ctx.power(inner, *exponent)?)
            } else {
                None
            }
        }
        _ => None,
    })
}

/// The term, or `None` when this field has no form for it (a residue
/// polynomial of degree 3 or more over the parameters).
pub(crate) fn term<K: Expressible>(
    k: &K,
    builder: &Builder<'_, '_>,
    term: &LogarithmTerm<K::Element>,
) -> Result<Option<Expr>, Error> {
    term_impl(k, builder, term, false)
}

pub(crate) fn term_in_tower<K: Expressible>(
    k: &K,
    builder: &Builder<'_, '_>,
    term: &LogarithmTerm<K::Element>,
) -> Result<Option<Expr>, Error> {
    term_impl(k, builder, term, true)
}

fn term_impl<K: Expressible>(
    k: &K,
    builder: &Builder<'_, '_>,
    term: &LogarithmTerm<K::Element>,
    allow_local_pair: bool,
) -> Result<Option<Expr>, Error> {
    match term.q.degree_or_zero() {
        1 => linear(k, builder, term).map(Some),
        2 => quadratic(k, builder, term).map(Some),
        _ => higher(k, builder, term, allow_local_pair),
    }
}

/// The coefficients of `s` in `x`, each a polynomial in `t`.
fn coefficient<K: Field>(
    k: &K,
    s: &Polynomial<Polynomial<K::Element>>,
    j: usize,
    power: usize,
) -> K::Element {
    s.coefficients()
        .get(j)
        .map(|c| c.coefficient(k, power))
        .unwrap_or_else(|| k.zero())
}

fn linear<K: Expressible>(
    k: &K,
    builder: &Builder<'_, '_>,
    term: &LogarithmTerm<K::Element>,
) -> Result<Expr, Error> {
    let alpha = k.negate(&term.q.coefficient(k, 0))?;
    let mut coefficients = Vec::with_capacity(term.s.coefficients().len());
    for j in 0..term.s.coefficients().len() {
        coefficients.push(coefficient(k, &term.s, j, 0));
    }
    let s = Polynomial::new(k, coefficients);
    let argument = polynomial(k, builder, &s, builder.variable)?;
    let logarithm = builder.logarithm(argument, builder.real)?;
    builder.multiply(&[k.expression(builder, &alpha)?, logarithm])
}

/// `q = t² + p t + r`: roots `u ± w` with `u = −p/2`, `w² = u² − r`,
/// and `s(u ± w, x) = P ± w B`.
struct Quadratic<E> {
    u: E,
    /// `u² − r`, the square of `w`.
    w_squared: E,
    p: Polynomial<E>,
    b: Polynomial<E>,
}

fn split<K: Field>(
    k: &K,
    term: &LogarithmTerm<K::Element>,
) -> Result<Quadratic<K::Element>, Error> {
    let half = k.inverse(&k.integer(2)?)?;
    let u = k.negate(&k.multiply(&term.q.coefficient(k, 1), &half)?)?;
    let w_squared = k.subtract(&k.multiply(&u, &u)?, &term.q.coefficient(k, 0))?;
    let length = term.s.coefficients().len();
    let mut p = Vec::with_capacity(length);
    let mut b = Vec::with_capacity(length);
    for j in 0..length {
        let c0 = coefficient(k, &term.s, j, 0);
        let c1 = coefficient(k, &term.s, j, 1);
        p.push(k.add(&c0, &k.multiply(&c1, &u)?)?);
        b.push(c1);
    }
    Ok(Quadratic {
        u,
        w_squared,
        p: Polynomial::new(k, p),
        b: Polynomial::new(k, b),
    })
}

fn quadratic<K: Expressible>(
    k: &K,
    builder: &Builder<'_, '_>,
    term: &LogarithmTerm<K::Element>,
) -> Result<Expr, Error> {
    let parts = split(k, term)?;
    if !builder.real {
        return pair_of_logarithms(k, builder, &parts, false);
    }
    match k.rational_value(&parts.w_squared) {
        Some(value) if value.signum() > 0 => pair_of_logarithms(k, builder, &parts, true),
        Some(_) => arctangents(k, builder, &parts),
        None => {
            // Real parameters: the residues are real where `w² > 0` and a
            // conjugate pair where `w² < 0`; `w² = 0` is a special case
            // (recorded as a condition by inverting it).
            k.inverse(&parts.w_squared)?;
            let real_roots = pair_of_logarithms(k, builder, &parts, true)?;
            let pair = arctangents(k, builder, &parts)?;
            let zero = builder.integer(0)?;
            let w_squared = k.expression(builder, &parts.w_squared)?;
            let positive = builder
                .ctx
                .construct_builtin(BuiltinFunction::Greater, &[w_squared, zero])?;
            let otherwise = builder.ctx.construct_builtin(BuiltinFunction::True, &[])?;
            builder.ctx.construct_builtin(
                BuiltinFunction::Piecewise,
                &[real_roots, positive, pair, otherwise],
            )
        }
    }
}

/// `Σ± (u ± w) log(P ± w B)`, with `|·|` when `absolute`.
fn pair_of_logarithms<K: Expressible>(
    k: &K,
    builder: &Builder<'_, '_>,
    parts: &Quadratic<K::Element>,
    absolute: bool,
) -> Result<Expr, Error> {
    let x = builder.variable;
    let u = k.expression(builder, &parts.u)?;
    let w = builder.square_root(k.expression(builder, &parts.w_squared)?)?;
    let p = polynomial(k, builder, &parts.p, x)?;
    let b = polynomial(k, builder, &parts.b, x)?;
    let wb = builder.multiply(&[w, b])?;
    let mut terms = Vec::with_capacity(2);
    for sign in [1, -1] {
        let signed_w = builder.multiply(&[builder.integer(sign)?, w])?;
        let signed_wb = builder.multiply(&[builder.integer(sign)?, wb])?;
        let alpha = builder.add(&[u, signed_w])?;
        let argument = builder.add(&[p, signed_wb])?;
        let logarithm = builder.logarithm(argument, absolute)?;
        terms.push(builder.multiply(&[alpha, logarithm])?);
    }
    builder.add(&terms)
}

/// A conjugate pair `u ± i v` (`v² = −w²`) along the reals:
/// `u log(P² + v² B²) + v · LogToAtan(P, v B)` (Rioboo).
fn arctangents<K: Expressible>(
    k: &K,
    builder: &Builder<'_, '_>,
    parts: &Quadratic<K::Element>,
) -> Result<Expr, Error> {
    let x = builder.variable;
    let v_squared = k.negate(&parts.w_squared)?;
    let norm = polynomials::add(
        k,
        &polynomials::multiply(k, &parts.p, &parts.p)?,
        &polynomials::scale(
            k,
            &polynomials::multiply(k, &parts.b, &parts.b)?,
            &v_squared,
        )?,
    )?;
    let logarithm = if k.is_zero(&parts.u) {
        builder.integer(0)?
    } else {
        let norm = polynomial(k, builder, &norm, x)?;
        let u = k.expression(builder, &parts.u)?;
        builder.multiply(&[u, builder.logarithm(norm, false)?])?
    };
    let v = builder.square_root(k.expression(builder, &v_squared)?)?;
    let arctangent_sum = match arctangents_in_extension(k, builder, parts, &v_squared, v) {
        Ok(sum) => sum,
        Err(error) if is_not_a_field(&error) => {
            // `v` is in `K`: only over the rationals is it read back.
            let Some(value) = rational_of(builder, v)? else {
                return Err(error);
            };
            let rationals = RationalField { ctx: builder.ctx };
            let p = rational_polynomial(k, &parts.p)?;
            let b = rational_polynomial(k, &parts.b)?;
            let vb = polynomials::scale(&rationals, &b, &value)?;
            let pairs = arctangent::log_to_arctangent(&rationals, &p, &vb)?;
            arctangent::sum(builder, &pairs, |c| builder.rational(c))?
        }
        Err(error) => return Err(error),
    };
    let scaled = builder.multiply(&[v, arctangent_sum])?;
    builder.add(&[logarithm, scaled])
}

fn arctangents_in_extension<K: Expressible>(
    k: &K,
    builder: &Builder<'_, '_>,
    parts: &Quadratic<K::Element>,
    v_squared: &K::Element,
    v: Expr,
) -> Result<Expr, Error> {
    let modulus = Polynomial::new(k, vec![k.negate(v_squared)?, k.zero(), k.one()]);
    let extension = ExtensionField::new(k, &modulus)?;
    let e = &extension;
    let s = e.generator()?;
    let p = polynomials::map(k, e, &parts.p, |c| Ok(e.embed(c)))?;
    let b = polynomials::map(k, e, &parts.b, |c| Ok(e.embed(c)))?;
    let vb = polynomials::scale(e, &b, &s)?;
    let pairs = arctangent::log_to_arctangent(e, &p, &vb)?;
    arctangent::sum(builder, &pairs, |c| {
        let c0 = k.expression(builder, &c.coefficient(k, 0))?;
        let c1 = k.expression(builder, &c.coefficient(k, 1))?;
        let scaled = builder.multiply(&[c1, v])?;
        builder.add(&[c0, scaled])
    })
}

fn rational_of(builder: &Builder<'_, '_>, e: Expr) -> Result<Option<Rational>, Error> {
    Ok(match builder.ctx.view(e)? {
        verin_kernel::NodeView::Integer(value) => Some(Rational::from_integer(value.clone())),
        verin_kernel::NodeView::Rational(value) => Some(value.clone()),
        _ => None,
    })
}

fn rational_polynomial<K: Expressible>(
    k: &K,
    p: &Polynomial<K::Element>,
) -> Result<Polynomial<Rational>, Error> {
    let coefficients = k
        .rational_coefficients(p)
        .ok_or_else(|| crate::internal("a rational polynomial was expected"))?;
    Ok(Polynomial::new(
        &RationalField { ctx: k.ctx() },
        coefficients,
    ))
}

/// Degree 3 or more: one term per root value `root(#1 ↦ q(#1), k)`, over
/// the rationals only.
fn higher<K: Expressible>(
    k: &K,
    builder: &Builder<'_, '_>,
    term: &LogarithmTerm<K::Element>,
    allow_local_pair: bool,
) -> Result<Option<Expr>, Error> {
    let Some(q) = k.rational_coefficients(&term.q) else {
        return Ok(None);
    };
    let ctx = builder.ctx;
    let root = ctx
        .registry()
        .function("root")
        .ok_or_else(|| crate::internal("the root function is not registered"))?;
    let slot = ctx.slot(0)?;
    let mut body = Vec::with_capacity(q.len());
    for c in &q {
        body.push(builder.rational(c)?);
    }
    let lambda = ctx.lambda(1, builder.polynomial_at(&body, slot)?)?;
    let degree = q.len() - 1;
    let real_count = if builder.real {
        let (_, p) = verin_polynomials::RationalPolynomial::new(q)
            .content_and_primitive_part(ctx.run())
            .map_err(crate::polynomial_error)?;
        p.real_root_count(None, None, ctx.run())
            .map_err(crate::polynomial_error)?
            .ok_or_else(|| crate::internal("unbounded Sturm count has no endpoints"))?
    } else {
        degree
    };
    let at = |index: usize| {
        ctx.construct(
            root,
            &[lambda, ctx.integer(Integer::from_i64(index as i64))?],
        )
    };
    let s = term
        .s
        .coefficients()
        .iter()
        .map(|c| {
            c.coefficients()
                .iter()
                .map(|v| k.expression(builder, v))
                .collect::<Result<Vec<_>, Error>>()
        })
        .collect::<Result<Vec<_>, Error>>()?;
    let mut terms = Vec::with_capacity(degree);
    for index in 0..real_count {
        let alpha = at(index)?;
        let coefficients = s
            .iter()
            .map(|c| builder.polynomial_at(c, alpha))
            .collect::<Result<Vec<_>, _>>()?;
        let argument = builder.polynomial_at(&coefficients, builder.variable)?;
        terms.push(builder.multiply(&[alpha, builder.logarithm(argument, builder.real)?])?);
    }
    // A rational residue polynomial can still have a parametric gcd.
    // Its coefficients are real on the admitted real tower, but they
    // need not be algebraic constants for a global LogToAtan conversion.
    let local = real_count < degree
        && !builder.parameters.is_empty()
        && term
            .s
            .coefficients()
            .iter()
            .any(|c| k.rational_coefficients(c).is_none());
    if local && !allow_local_pair {
        return Ok(None);
    }
    for index in (real_count..degree).step_by(2) {
        if local {
            terms.push(local_pair(builder, at(index + 1)?, &s)?);
            continue;
        }
        match super::real::pair(builder, at(index + 1)?, at(index)?, &s) {
            Ok(pair) => terms.push(pair),
            Err(e)
                if matches!(
                    e.kind,
                    ErrorKind::SolutionNotFound | ErrorKind::PrecisionNotReached
                ) =>
            {
                return Ok(None);
            }
            Err(e) => return Err(e),
        }
    }
    builder.add(&terms).map(Some)
}

/// On the domain off the principal cut, the two conjugate terms are
/// 2 Re(α Log(s(α,t))). Guard the cut explicitly: the real expression
/// need not be continuous through a crossing, even if the integrand is.
fn local_pair(b: &Builder<'_, '_>, alpha: Expr, s: &[Vec<Expr>]) -> Result<Expr, Error> {
    let coefficients = s
        .iter()
        .map(|cs| b.polynomial_at(cs, alpha))
        .collect::<Result<Vec<_>, _>>()?;
    let arg = b.polynomial_at(&coefficients, b.variable)?;
    let ctx = b.ctx;
    let cut = ctx
        .registry()
        .function("NonpositiveReals")
        .ok_or_else(|| crate::internal("the principal logarithm cut is not registered"))?;
    let cut = ctx.construct(cut, &[])?;
    let on_cut = ctx.construct_builtin(BuiltinFunction::Element, &[arg, cut])?;
    let off_cut = ctx.construct_builtin(BuiltinFunction::Not, &[on_cut])?;
    let projection = b.function("real_part", b.multiply(&[alpha, b.logarithm(arg, false)?])?)?;
    ctx.guarded(b.multiply(&[b.integer(2)?, projection])?, &[off_cut])
}
