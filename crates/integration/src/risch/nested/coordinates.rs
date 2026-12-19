//! Rational dependencies between transcendental generators. Exponential
//! coordinates need only integer powers; principal logarithms require
//! an exact multiplicative relation and a proved real positive branch.
use super::*;
use crate::field::RationalField;
use verin_kernel::Rational;

type Q = Polynomial<Rational>;
type Generators = Vec<(Expr, Expr, bool)>;

pub(super) fn normalize(
    b: &Builder<'_, '_>,
    e: Expr,
    heads: &[(Expr, Expr, bool)],
) -> Result<Option<(Expr, Generators)>, Error> {
    if !(2..=16).contains(&heads.len()) || heads.iter().any(|h| !h.2) {
        return Ok(None);
    }
    let ctx = b.ctx;
    let k = &K::new(ctx, 1);
    let q = &RationalField { ctx };
    let mut arguments = Vec::with_capacity(heads.len());
    for &(t, u, _) in heads {
        let Some(f) = tower::read(k, b.variable, t, t, u)? else {
            return Ok(None);
        };
        arguments.push(base::parts(q, &f.u)?);
    }
    let (indices, coordinates) = linear_coordinates(q, arguments)?;
    rewrite_exponentials(b, e, heads, indices, coordinates)
}

fn rewrite_exponentials(
    b: &Builder<'_, '_>,
    e: Expr,
    heads: &[(Expr, Expr, bool)],
    indices: Vec<usize>,
    coordinates: Vec<Q>,
) -> Result<Option<(Expr, Generators)>, Error> {
    let ctx = b.ctx;
    let q = &RationalField { ctx };
    let basis: Vec<_> = indices.into_iter().map(|i| heads[i]).collect();
    if basis.len() == heads.len() {
        return Ok(None);
    }
    let mut scales = vec![1i64; basis.len()];
    for coordinate in &coordinates {
        for (i, c) in coordinate.coefficients().iter().enumerate() {
            let Some(d) = c.denominator().to_i64().filter(|d| *d <= 64) else {
                return Ok(None);
            };
            scales[i] = d * (scales[i] / gcd(d, scales[i]));
            if scales[i] > 64 {
                return Ok(None);
            }
        }
    }
    let mut generators = Vec::with_capacity(basis.len());
    for ((t, u, exp), scale) in basis.into_iter().zip(&scales) {
        if *scale == 1 {
            generators.push((t, u, exp));
        } else {
            let u = b.divide(u, b.integer(*scale)?)?;
            generators.push((b.function("exp", u)?, u, true));
        }
    }
    let mut replacements = Vec::with_capacity(heads.len());
    for (coordinate, &(t, _, _)) in coordinates.into_iter().zip(heads) {
        let mut factors = Vec::new();
        for (i, c) in coordinate.coefficients().iter().enumerate() {
            if c.is_zero() {
                continue;
            }
            let n = q.multiply(c, &q.integer(scales[i])?)?;
            let Some(n) = n.numerator().to_i64().filter(|n| n.unsigned_abs() <= 64) else {
                return Ok(None);
            };

            factors.push(ctx.power(generators[i].0, b.integer(n)?)?);
        }
        let replacement = b.multiply(&factors)?;
        if replacement != t {
            replacements.push((t, replacement));
        }
    }
    let reduced = verin_rewriting::substitute_exact(ctx, e, &replacements)?;
    Ok(Some((reduced, generators)))
}

/// Extract the rational factors of an exponential with integer linear
/// logarithms in its exponent. This can identify two exponential heads
/// that differ by a factor in the lower rational-function field.
pub(super) fn normalize_positive_log_factors(
    b: &Builder<'_, '_>,
    e: Expr,
    heads: &[(Expr, Expr, bool)],
) -> Result<Option<Expr>, Error> {
    let ctx = b.ctx;
    let Some(always) = ctx.operation("always") else {
        return Ok(None);
    };
    let mut replacements = Vec::new();
    for &(t, argument, _) in heads.iter().filter(|h| h.2) {
        let mut factors = Vec::new();
        let mut rest = Vec::new();
        for term in args(ctx, argument, B::Add)? {
            let (log, power) = match ctx.view(term)? {
                NodeView::Call {
                    function,
                    arguments: &[a, b],
                } if function == B::Multiply.id() => match reading::integer_exponent(ctx, a)? {
                    Some(n) if n.unsigned_abs() <= 64 => (b, n),
                    _ => (term, 1),
                },
                _ => (term, 1),
            };
            if let NodeView::Call {
                function,
                arguments: &[u],
            } = ctx.view(log)?
                && function == B::Log.id()
            {
                let positive = ctx.construct_builtin(B::Greater, &[u, b.integer(0)?])?;
                if ctx.call(always, &[Value::Expr(positive)])?
                    == Value::Truth(verin_kernel::Truth::True)
                {
                    factors.push(ctx.power(u, b.integer(power)?)?);
                    continue;
                }
            }
            rest.push(term);
        }
        if !factors.is_empty() {
            if !rest.is_empty() {
                factors.push(ctx.construct_builtin(B::Exp, &[b.add(&rest)?])?);
            }
            replacements.push((t, b.multiply(&factors)?));
        }
    }
    if replacements.is_empty() {
        return Ok(None);
    }
    verin_rewriting::substitute_exact(ctx, e, &replacements).map(Some)
}

/// Collect outer generators that can be compared over one formal
/// lower field. Never replace a generator used in another argument.
fn composed_field(
    b: &Builder<'_, '_>,
    heads: &[(Expr, Expr, bool)],
    exponential: bool,
) -> Result<Option<(Vec<Expr>, Generators)>, Error> {
    let ctx = b.ctx;
    let dep = &mut Dependence::new(b.variable);
    let mut inner = Vec::new();
    let mut candidates = Vec::new();
    let mut base_exponentials = Vec::new();
    for &head in heads {
        let mut generators = Vec::new();
        collect(ctx, dep, head.1, &mut generators)?;
        if head.2 == exponential {
            if exponential && generators.is_empty() {
                base_exponentials.push(head);
            } else {
                // Mixed relations can involve rational-argument heads
                // as well as genuinely composed heads.
                candidates.push(head);
            }
        }
        for h in generators {
            if !inner.contains(&h) {
                inner.push(h);
            }
        }
    }
    if candidates.len() < 2 {
        return Ok(None);
    }
    // Prefer a lower generator as a basis column when possible. This
    // avoids replacing a rational-argument exponential by a quotient of
    // two later generators, which needlessly raises tower height.
    base_exponentials.append(&mut candidates);
    let mut candidates = base_exponentials;
    // Never replace a generator also used inside another argument. In
    // particular, a replacement must not contain any of its own sources.
    let mut i = 0;
    while i < inner.len() {
        let (_, u, _) = inner[i];
        collect(ctx, dep, u, &mut inner)?;
        if inner.len() > 16 {
            return Ok(None);
        }
        i += 1;
    }
    candidates.retain(|h| !inner.contains(h));
    if candidates.len() < 2 {
        return Ok(None);
    }
    let mut parameters: Vec<_> = inner.into_iter().map(|h| h.0).collect();
    parameters.push(b.variable);
    parameters.sort_by(|&a, &b| ctx.compare(a, b));
    Ok(Some((parameters, candidates)))
}

fn formal_arguments(
    k: &K<'_, '_>,
    parameters: &[Expr],
    candidates: &[(Expr, Expr, bool)],
) -> Result<Option<Vec<F>>, Error> {
    let mut arguments = Vec::new();
    for &(t, u, _) in candidates {
        let dep = &mut Dependence::new(t);
        if !reading::parameters(k.ctx, dep, u)?
            .is_some_and(|ps| ps.iter().all(|p| parameters.contains(p)))
        {
            return Ok(None);
        }
        let arg = reading::read(k, dep, parameters, u)?;
        if !arg.numerator.degree().is_none_or(|n| n == 0) || arg.denominator.degree() != Some(0) {
            return Ok(None);
        }
        arguments.push(k.divide(
            &arg.numerator.coefficient(k, 0),
            &arg.denominator.coefficient(k, 0),
        )?);
    }
    Ok(Some(arguments))
}

/// Rational row reduction of tuples of formal rational functions. A
/// pivot is a coordinate index and the leading monomial of that entry.
fn formal_coordinates(
    k: &K<'_, '_>,
    vectors: impl IntoIterator<Item = Vec<F>>,
) -> Result<(Vec<usize>, Vec<Q>), Error> {
    type Pivot = (Rational, Vec<F>, Q);
    let q = &RationalField { ctx: k.ctx };
    let mut pivots = std::collections::BTreeMap::<(usize, Vec<i64>), Pivot>::new();
    let mut indices = Vec::new();
    let mut coordinates = Vec::new();
    for (i, mut row) in vectors.into_iter().enumerate() {
        let mut image = Q::zero();
        while let Some(j) = row.iter().position(|v| !k.is_zero(v)) {
            let Some((powers, c)) = log_derivative::leading(k, &row[j])? else {
                break;
            };
            k.check()?;
            if let Some((p, v, pre)) = pivots.get(&(j, powers.clone())) {
                let ratio = q.divide(&c, p)?;
                let scalar = k.rational(&ratio);
                for (value, col) in row.iter_mut().zip(v).skip(j) {
                    *value = k.subtract(value, &k.multiply(col, &scalar)?)?;
                }
                image = p::add(q, &image, &p::scale(q, pre, &ratio)?)?;
            } else {
                let unit = Q::monomial(q, q.one(), indices.len());
                pivots.insert((j, powers), (c, row, p::subtract(q, &unit, &image)?));
                indices.push(i);
                image = unit;
                break;
            }
        }
        coordinates.push(image);
    }
    Ok((indices, coordinates))
}

/// Formal equality of arguments suffices for exponentials. For
/// logarithms use all formal logarithmic partial derivatives to propose
/// a multiplicative identity, and then check the constant and branch.
pub(super) fn normalize_composed(
    b: &Builder<'_, '_>,
    e: Expr,
    heads: &[(Expr, Expr, bool)],
    exponential: bool,
) -> Result<Option<Expr>, Error> {
    let Some((parameters, candidates)) = composed_field(b, heads, exponential)? else {
        return Ok(None);
    };
    let k = &K::new(b.ctx, parameters.len());
    let Some(values) = formal_arguments(k, &parameters, &candidates)? else {
        return Ok(None);
    };
    if exponential {
        let (indices, coordinates) = formal_coordinates(k, values.into_iter().map(|a| vec![a]))?;
        return Ok(
            rewrite_exponentials(b, e, &candidates, indices, coordinates)?
                .map(|(reduced, _)| reduced),
        );
    }
    let mut vectors = Vec::with_capacity(values.len());
    for v in &values {
        if k.is_zero(v) {
            return Ok(None);
        }
        vectors.push(
            (0..parameters.len())
                .map(|j| k.divide(&base::partial(k, v, j)?, v))
                .collect::<Result<Vec<_>, _>>()?,
        );
    }
    let (indices, coordinates) = formal_coordinates(k, vectors)?;
    let arguments = candidates
        .into_iter()
        .zip(values)
        .map(|((t, u, _), v)| (t, u, v))
        .collect::<Vec<_>>();
    rewrite_logarithms(b, k, e, &arguments, &indices, &coordinates)
}

/// Clear the denominators and retain the coordinates of the original
/// rows in the selected independent rows.
fn linear_coordinates(
    q: &RationalField<'_, '_>,
    arguments: Vec<Pair<Rational>>,
) -> Result<(Vec<usize>, Vec<Q>), Error> {
    let common = arguments
        .iter()
        .try_fold(Q::constant(q, q.one()), |common, (_, d)| {
            p::multiply(q, &common, d)
        })?;
    let mut pivots = std::collections::BTreeMap::<usize, Pair<Rational>>::new();
    let mut basis = Vec::new();
    let mut coordinates = Vec::new();
    for (i, (a, d)) in arguments.into_iter().enumerate() {
        let mut row = p::multiply(q, &a, &p::divide_with_remainder(q, &common, &d)?.0)?;
        let mut image = Q::zero();
        while let Some(j) = row.degree() {
            let Some((v, pre)) = pivots.get(&j) else {
                break;
            };
            let c = q.divide(&row.leading_coefficient(q), &v.leading_coefficient(q))?;
            row = p::subtract(q, &row, &p::scale(q, v, &c)?)?;
            image = p::add(q, &image, &p::scale(q, pre, &c)?)?;
        }
        if let Some(j) = row.degree() {
            let unit = Q::monomial(q, q.one(), basis.len());
            pivots.insert(j, (row, p::subtract(q, &unit, &image)?));
            basis.push(i);
            image = unit;
        }
        coordinates.push(image);
    }
    Ok((basis, coordinates))
}

/// A linear relation between Dlog arguments fixes a multiplicative
/// relation up to a constant. Verify that constant is one and certify
/// positivity before taking real logarithms. Do not apply the identity
/// on a complex branch or discard an additive constant.
pub(super) fn normalize_logarithms(
    b: &Builder<'_, '_>,
    e: Expr,
    heads: &[(Expr, Expr, bool)],
) -> Result<Option<Expr>, Error> {
    if heads.iter().filter(|h| !h.2).take(2).count() != 2 {
        return Ok(None);
    }
    let ctx = b.ctx;
    let k = &K::new(ctx, 1);
    let q = &RationalField { ctx };
    let mut rates = Vec::new();
    let mut arguments = Vec::new();
    for &(t, argument, exp) in heads {
        if exp {
            continue;
        }
        if let Some(f) = tower::read(k, b.variable, t, t, argument)? {
            if k.is_zero(&f.u) {
                continue;
            }
            rates.push(base::parts(q, &k.divide(&f.du, &f.u)?)?);
            arguments.push((t, argument, f.u));
        }
    }
    if arguments.len() < 2 {
        return Ok(None);
    }
    let (basis, coordinates) = linear_coordinates(q, rates)?;
    rewrite_logarithms(b, k, e, &arguments, &basis, &coordinates)
}

fn rewrite_logarithms(
    b: &Builder<'_, '_>,
    k: &K<'_, '_>,
    e: Expr,
    arguments: &[(Expr, Expr, F)],
    basis: &[usize],
    coordinates: &[Q],
) -> Result<Option<Expr>, Error> {
    let ctx = b.ctx;
    let q = &RationalField { ctx };
    if basis.len() == arguments.len() {
        return Ok(None);
    }
    let Some(always) = ctx.operation("always") else {
        return Ok(None);
    };
    let zero = b.integer(0)?;
    let mut positive = vec![None; arguments.len()];
    let mut proves_positive = |i: usize| -> Result<bool, Error> {
        if let Some(value) = positive[i] {
            return Ok(value);
        }
        let condition = ctx.construct_builtin(B::Greater, &[arguments[i].1, zero])?;
        let result =
            ctx.call(always, &[Value::Expr(condition)])? == Value::Truth(verin_kernel::Truth::True);
        positive[i] = Some(result);
        Ok(result)
    };
    let mut replacements = Vec::new();
    for (i, coordinate) in coordinates.iter().enumerate() {
        if basis.contains(&i) || !proves_positive(i)? {
            continue;
        }
        let Some(identity) = multiplicative_identity(k, arguments, basis, coordinate, i)? else {
            continue;
        };
        let mut terms = Vec::new();
        for j in identity {
            if !proves_positive(basis[j])? {
                terms.clear();
                break;
            }
            terms.push(b.multiply(&[
                b.rational(&coordinate.coefficient(q, j))?,
                arguments[basis[j]].0,
            ])?);
        }
        if !terms.is_empty() {
            replacements.push((arguments[i].0, b.add(&terms)?));
        }
    }
    if replacements.is_empty() {
        return Ok(None);
    }
    verin_rewriting::substitute_exact(ctx, e, &replacements).map(Some)
}

fn multiplicative_identity(
    k: &K<'_, '_>,
    arguments: &[(Expr, Expr, F)],
    basis: &[usize],
    coordinates: &Q,
    i: usize,
) -> Result<Option<Vec<usize>>, Error> {
    let Some(scale) = coordinates
        .coefficients()
        .iter()
        .try_fold(1_i64, |scale, c| {
            let d = c.denominator().to_i64().filter(|&d| d <= 64)?;
            let lcm = scale / gcd(scale, d) * d;
            (lcm <= 64).then_some(lcm)
        })
    else {
        return Ok(None);
    };
    let q = &RationalField { ctx: k.ctx };
    let mut right = k.one();
    let mut used = Vec::new();
    for (j, c) in coordinates.coefficients().iter().enumerate() {
        if c.is_zero() {
            continue;
        }
        let n = q.multiply(c, &q.integer(scale)?)?;
        let Some(n) = n.numerator().to_i64().filter(|n| n.unsigned_abs() <= 64) else {
            return Ok(None);
        };
        let power = field_power(k, &arguments[basis[j]].2, n)?;
        right = k.multiply(&right, &power)?;
        used.push(j);
    }
    let left = field_power(k, &arguments[i].2, scale)?;
    Ok(k.is_zero(&k.subtract(&left, &right)?).then_some(used))
}

fn field_power(k: &K<'_, '_>, value: &F, n: i64) -> Result<F, Error> {
    let mut base = if n < 0 {
        k.inverse(value)?
    } else {
        value.clone()
    };
    let mut value = k.one();
    let mut n = n.unsigned_abs();
    while n != 0 {
        k.check()?;
        if !n.is_multiple_of(2) {
            value = k.multiply(&value, &base)?;
        }
        n /= 2;
        if n != 0 {
            base = k.multiply(&base, &base)?;
        }
    }
    Ok(value)
}

fn gcd(mut a: i64, mut b: i64) -> i64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}
