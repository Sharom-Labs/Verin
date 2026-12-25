//! Exact arithmetic for composing algebraic numbers. A monic triangular
//! presentation has a power basis even if the quotient has zero divisors.
//! Evaluating its generators at the actual values is a homomorphism. Thus
//! zero remainder proves vanishing without assuming independent conjugates.
use super::{
    internal,
    reading::{number, read_lambda},
};
use verin_arithmetic::Rational as Q;
use verin_execution::Run;
use verin_kernel::{BuiltinFunction as B, Ctx, Error, ErrorKind, Expr, IdMap, NodeView};
use verin_polynomials::{IntegerPolynomial as Poly, RationalPolynomial};

// Dense elimination is quadratic in space. Fail explicitly rather than
// allocating a product of arbitrary user-supplied degrees.
const MAX_DIMENSION: usize = 1024;
type Vector = Vec<Q>;
struct Level {
    stride: usize,
    // x^d = Σ relation[i] x^i, coefficients in the preceding quotient.
    relation: Vec<Vector>,
}

fn unsupported() -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: "expression".into(),
        },
        "expected a constant built from rationals, roots, sums, products and rational powers",
    )
}
fn limit() -> Error {
    Error::new(
        ErrorKind::SolutionNotFound,
        "algebraic composition exceeds the exact elimination budget",
    )
}

fn accumulate(v: &mut Vector, w: &[Q], scale: &Q, run: &Run) -> Result<(), Error> {
    if scale.is_zero() {
        return Ok(());
    }
    if v.len() < w.len() {
        v.resize(w.len(), Q::ZERO);
    }
    for (a, b) in v.iter_mut().zip(w) {
        if !b.is_zero() {
            *a = a.add(&b.multiply(scale, run)?, run)?;
        }
    }
    while v.last().is_some_and(Q::is_zero) {
        v.pop();
    }
    Ok(())
}
fn multiply(levels: &[Level], a: &[Q], b: &[Q], run: &Run) -> Result<Vector, Error> {
    if a.len() <= 1 || b.len() <= 1 {
        let (s, v) = if a.len() <= 1 { (a, b) } else { (b, a) };
        let mut out = vec![];
        if let Some(c) = s.first() {
            accumulate(&mut out, v, c, run)?;
        }
        return Ok(out);
    }
    run.check()?;
    let (level, rest) = levels.split_last().expect("nonconstant basis vector");
    let d = level.relation.len();
    let k = level.stride;
    if a.len() <= k && b.len() <= k {
        return multiply(rest, a, b, run);
    }
    let mut tmp = vec![Vector::new(); 2 * d - 1];
    for (i, x) in a.chunks(k).enumerate() {
        if x.iter().all(Q::is_zero) {
            continue;
        }
        for (j, y) in b.chunks(k).enumerate() {
            if y.iter().all(Q::is_zero) {
                continue;
            }
            accumulate(&mut tmp[i + j], &multiply(rest, x, y, run)?, &Q::ONE, run)?;
        }
    }
    for i in (d..tmp.len()).rev() {
        let top = std::mem::take(&mut tmp[i]);
        if top.is_empty() {
            continue;
        }
        for (j, c) in level.relation.iter().enumerate() {
            if !c.is_empty() {
                accumulate(
                    &mut tmp[i - d + j],
                    &multiply(rest, &top, c, run)?,
                    &Q::ONE,
                    run,
                )?;
            }
        }
    }
    let mut out = vec![];
    for (i, x) in tmp.into_iter().take(d).enumerate() {
        if !x.is_empty() {
            out.resize(i * k, Q::ZERO);
            out.extend(x);
        }
    }
    Ok(out)
}

/// The first dependence of 1,v,v²,… is the square-free composed resultant
/// when the quotient is reduced (repeated factors are harmless otherwise).
fn dependence(levels: &[Level], v: &[Q], max_degree: usize, run: &Run) -> Result<Vector, Error> {
    let mut pivots: IdMap<usize, (Vector, Vector)> = IdMap::default();
    let mut power = vec![Q::ONE];
    for i in 0..=max_degree {
        run.check()?;
        let mut row = power.clone();
        let mut combination = vec![Q::ZERO; i + 1];
        combination[i] = Q::ONE;
        loop {
            while row.last().is_some_and(Q::is_zero) {
                row.pop();
            }
            let Some(last) = row.last() else {
                return Ok(combination);
            };
            let j = row.len() - 1;
            let Some((base, coeffs)) = pivots.get(&j) else {
                pivots.insert(j, (row, combination));
                break;
            };
            let scale = last.negate().divide(&base[j], run)?;
            accumulate(&mut row, base, &scale, run)?;
            accumulate(&mut combination, coeffs, &scale, run)?;
        }
        if i < max_degree {
            power = multiply(levels, &power, v, run)?;
        }
    }
    Err(limit())
}
fn horner(levels: &[Level], v: &[Q], coefficients: &[Q], run: &Run) -> Result<Vector, Error> {
    let mut result = vec![];
    for c in coefficients.iter().rev() {
        result = multiply(levels, &result, v, run)?;
        accumulate(&mut result, std::slice::from_ref(c), &Q::ONE, run)?;
    }
    Ok(result)
}

#[derive(Default)]
struct Tower {
    levels: Vec<Level>,
    values: IdMap<Expr, Vector>,
    roots: IdMap<Expr, Vec<Vector>>,
    constant_residual: bool,
    trigonometric_values: IdMap<(bool, i64, i64), Vector>,
}
impl Tower {
    fn dimension_limit(&self) -> usize {
        if self.constant_residual {
            32
        } else {
            MAX_DIMENSION
        }
    }
    fn dimension(&self) -> usize {
        self.levels
            .last()
            .map_or(1, |l| l.stride * l.relation.len())
    }
    fn adjoin(&mut self, mut relation: Vec<Vector>) -> Result<Vector, Error> {
        if relation.len() == 1 {
            return Ok(relation.remove(0));
        }
        let stride = self.dimension();
        if relation.is_empty() || relation.len() > self.dimension_limit() / stride {
            return Err(limit());
        }
        self.levels.push(Level { stride, relation });
        let mut x = vec![Q::ZERO; stride + 1];
        x[stride] = Q::ONE;
        Ok(x)
    }
    fn root(&mut self, ctx: &Ctx<'_>, lambda: Expr) -> Result<Vector, Error> {
        let p = read_lambda(ctx, lambda)?.ok_or_else(unsupported)?;
        let run = ctx.run();
        let monic = RationalPolynomial::from_integer_polynomial(&p)
            .make_monic(run)
            .map_err(internal)?;
        let mut c: Vec<_> = monic
            .coefficients()
            .iter()
            .map(|a| vec![a.clone()])
            .collect();
        // Distinct canonical calls of the same lambda denote distinct roots.
        // Divide out each already chosen linear factor by synthetic division.
        for earlier in self.roots.get(&lambda).into_iter().flatten() {
            if c.len() < 3 {
                return Err(unsupported());
            }
            for j in (1..c.len() - 1).rev() {
                let t = multiply(&self.levels, earlier, &c[j + 1], run)?;
                accumulate(&mut c[j], &t, &Q::ONE, run)?;
            }
            c.remove(0);
        }
        c.pop();
        for a in c.iter_mut().flatten() {
            *a = a.negate();
        }
        let v = self.adjoin(c)?;
        self.roots.entry(lambda).or_default().push(v.clone());
        Ok(v)
    }
    fn inverse(&self, v: &[Q], run: &Run) -> Result<Vector, Error> {
        // A formal zero divisor can still denote a nonzero actual value.
        // Remove the powers of X first; the enclosure checks the actual pole.
        let p = dependence(&self.levels, v, MAX_DIMENSION, run)?;
        let j = p.iter().position(|q| !q.is_zero()).ok_or_else(limit)?;
        if j + 1 == p.len() {
            return Err(Error::new(
                ErrorKind::Undefined { condition: None },
                "division by an algebraic zero",
            ));
        }
        let mut out = horner(&self.levels, v, &p[j + 1..], run)?;
        let scale = p[j].negate().reciprocal()?;
        for c in &mut out {
            *c = c.multiply(&scale, run)?;
        }
        Ok(out)
    }

    fn power(&mut self, ctx: &Ctx<'_>, base: Expr, exponent: Expr) -> Result<Vector, Error> {
        let run = ctx.run();
        let e = number(ctx, exponent)?.ok_or_else(unsupported)?;
        let n = e.numerator().to_i64().ok_or_else(limit)?;
        let d = e.denominator().to_i64().ok_or_else(limit)? as usize;
        let mut k = n.unsigned_abs();
        if k > 65536 {
            return Err(limit());
        }
        if n < 0 && d > 1 {
            // The principal reciprocal is the inverse of the *same* positive
            // power, not a freely chosen root of the inverse base.
            let positive = ctx.power(base, ctx.rational(e.negate())?)?;
            let v = self.read(ctx, positive)?;
            return self.inverse(&v, run);
        }
        if n == 1 && d == 2 {
            // Share the generators of small positive rational surds. In
            // particular sqrt(6) must not introduce an independent root
            // when sqrt(2) and sqrt(3) are already in the tower.
            if let NodeView::Integer(value) = ctx.view(base)?
                && let Some(mut m) = value.to_i64().filter(|n| (2..=4096).contains(n))
            {
                // At most five distinct prime factors: 2·3·5·7·11·13 > 4096.
                let mut factors = [0; 5];
                let mut len = 0;
                let mut scale = 1;
                let mut p = 2;
                while p * p <= m {
                    let mut count = 0;
                    while m % p == 0 {
                        m /= p;
                        count += 1;
                    }
                    for _ in 0..count / 2 {
                        scale *= p;
                    }
                    if count % 2 != 0 {
                        factors[len] = p;
                        len += 1;
                    }
                    p += 1;
                }
                if m > 1 {
                    factors[len] = m;
                    len += 1;
                }
                if scale != 1 || len > 1 {
                    let mut out = vec![Q::from_integer(verin_kernel::Integer::from_i64(scale))];
                    for &p in &factors[..len] {
                        let atom =
                            ctx.power(ctx.integer(verin_kernel::Integer::from_i64(p))?, exponent)?;
                        let next = self.read(ctx, atom)?;
                        out = multiply(&self.levels, &out, &next, run)?;
                    }
                    return Ok(out);
                }
            }
            if let NodeView::Call {
                function,
                arguments: [a, b],
            } = ctx.view(base)?
                && function == B::Multiply.id()
                && number(ctx, *a)?.is_some_and(|q| q.signum() > 0)
            {
                let a = self.read(ctx, ctx.power(*a, exponent)?)?;
                let b = self.read(ctx, ctx.power(*b, exponent)?)?;
                return multiply(&self.levels, &a, &b, run);
            }
        }
        let mut v = self.read(ctx, base)?;
        if d > self.dimension_limit() / self.dimension() {
            return Err(limit());
        }
        if n < 0 {
            v = self.inverse(&v, run)?;
        }
        let mut out = vec![Q::ONE];
        while k > 0 {
            if k & 1 != 0 {
                out = multiply(&self.levels, &out, &v, run)?;
            }
            k >>= 1;
            if k > 0 {
                v = multiply(&self.levels, &v, &v, run)?;
            }
        }
        if d == 1 {
            return Ok(out);
        }
        let mut relation = vec![vec![]; d];
        relation[0] = out;
        self.adjoin(relation)
    }
    fn read(&mut self, ctx: &Ctx<'_>, e: Expr) -> Result<Vector, Error> {
        ctx.check()?;
        if let Some(v) = self.values.get(&e) {
            return Ok(v.clone());
        }
        if let Some(c) = number(ctx, e)? {
            return Ok(vec![c]);
        }
        let NodeView::Call {
            function,
            arguments,
        } = ctx.view(e)?
        else {
            return Err(unsupported());
        };
        let v = if function == B::Add.id() || function == B::Multiply.id() {
            let sum = function == B::Add.id();
            let mut v = if sum { vec![] } else { vec![Q::ONE] };
            for &term in arguments {
                let t = self.read(ctx, term)?;
                if sum {
                    accumulate(&mut v, &t, &Q::ONE, ctx.run())?;
                } else {
                    v = multiply(&self.levels, &v, &t, ctx.run())?;
                }
            }
            v
        } else if function == B::Power.id() {
            self.power(ctx, arguments[0], arguments[1])?
        } else if self.constant_residual
            && (function == B::Sin.id() || function == B::Cos.id() || function == B::Tan.id())
            && let [angle] = arguments
        {
            let key = super::trig_relation::key(ctx, function, *angle)?.ok_or_else(unsupported)?;
            if let Some(value) = self.trigonometric_values.get(&key) {
                value.clone()
            } else {
                let p = super::trig_relation::polynomial(ctx, function, *angle)?
                    .ok_or_else(unsupported)?;
                let monic = RationalPolynomial::from_integer_polynomial(&p)
                    .make_monic(ctx.run())
                    .map_err(internal)?;
                let relation = monic.coefficients()[..monic.coefficients().len() - 1]
                    .iter()
                    .map(|q| {
                        if q.is_zero() {
                            vec![]
                        } else {
                            vec![q.negate()]
                        }
                    })
                    .collect();
                let value = self.adjoin(relation)?;
                self.trigonometric_values.insert(key, value.clone());
                value
            }
        } else if Some(function) == ctx.registry().function("root") {
            self.root(ctx, arguments[0])?
        } else {
            return Err(unsupported());
        };
        self.values.insert(e, v.clone());
        Ok(v)
    }
}

/// Find a polynomial relation. This is search, not the certificate check.
pub fn annihilator(ctx: &Ctx<'_>, e: Expr) -> Result<Poly, Error> {
    bounded_annihilator(ctx, e, MAX_DIMENSION)
}

/// Find an exact rational relation without searching beyond `max_degree`.
/// An error means no relation was obtained within the bound, or the
/// expression could not be read into the exact quotient.
pub fn bounded_annihilator(ctx: &Ctx<'_>, e: Expr, max_degree: usize) -> Result<Poly, Error> {
    let mut t = Tower::default();
    let v = t.read(ctx, e)?;
    let coefficients = dependence(&t.levels, &v, max_degree.min(MAX_DIMENSION), ctx.run())?;
    Ok(RationalPolynomial::new(coefficients)
        .content_and_primitive_part(ctx.run())
        .map_err(internal)?
        .1)
}

/// Check an untrusted polynomial identity directly by Horner reduction.
pub(super) fn vanishes(ctx: &Ctx<'_>, e: Expr, p: &Poly) -> Result<bool, Error> {
    let mut t = Tower::default();
    let v = t.read(ctx, e)?;
    let q = RationalPolynomial::from_integer_polynomial(p);
    Ok(horner(&t.levels, &v, q.coefficients(), ctx.run())?
        .iter()
        .all(Q::is_zero))
}

/// Zero by exact reduction, without inferring that any divisor is defined.
pub(in crate::checkers) fn reduces_to_zero(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    let mut t = Tower::default();
    match t.read(ctx, e) {
        Ok(v) => Ok(v.iter().all(Q::is_zero)),
        Err(_) => {
            ctx.check()?;
            Ok(false)
        }
    }
}

/// Reconstruct a bounded relation for the constant-zero proof, enabling the
/// rational-angle generators only for this small, total grammar.
pub(super) fn residual_relation(ctx: &Ctx<'_>, e: Expr) -> Result<Vector, Error> {
    let mut t = Tower {
        constant_residual: true,
        ..Tower::default()
    };
    let v = t.read(ctx, e)?;
    dependence(&t.levels, &v, t.dimension_limit(), ctx.run())
}
