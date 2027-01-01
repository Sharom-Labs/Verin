//! Ring-scoped expressions. A generator holds its ring, not a workspace
//! symbol. Sparse monomials carry one exponent per ordered generator.
//! Constants (including zero) keep their owner until full evaluation.
use crate::operations::{split_guards, with_guards};
use std::collections::{BTreeMap, BTreeSet};
use verin_kernel::{
    BuiltinFunction as F, Ctx, Error, ErrorKind, Expr, FunctionDescriptor, IdSet, Integer,
    NodeView, PropertyValue, Rational, RegistrationError, RegistryBuilder, StandardDomain as D,
    Value,
};
use verin_number_theory::{NumberTheoryError, factor_u64, remainder_u64};

const RING: &str = "PolynomialRing";
const FIELD: &str = "FiniteField";
const GEN: &str = "Indeterminate";
const ELEMENT: &str = "ring_element";
const PARTIAL: &str = "ring_partial";

pub(super) fn register(b: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    let key = b.property_key("rounded_arithmetic");
    for (name, arity) in [
        (RING, Some(2)),
        (FIELD, Some(1)),
        (GEN, None),
        (ELEMENT, None),
        (PARTIAL, Some(3)),
    ] {
        let id = b.function(FunctionDescriptor {
            name: name.into(),
            decorations: Default::default(),
            arity,
            properties: Default::default(),
            construct: None,
            facts: None,
        })?;
        if matches!(name, GEN | ELEMENT | PARTIAL) {
            b.function_property(id, key, PropertyValue::Native(arithmetic))?;
        }
    }
    b.operation("polynomial_ring", create)?;
    b.operation("finite_field", field)?;
    b.operation("ring", ring)?;
    b.operation("polynomial_ring.apply", convert)?;
    b.operation("polynomial_ring.evaluate", evaluate)
}
fn invalid(p: &str, msg: &str) -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: p.into(),
        },
        msg,
    )
}
fn mixing() -> Error {
    invalid(
        "coefficient_domain",
        "use a value in this coefficient domain or convert explicitly into a common PolynomialRing; different rings cannot be mixed",
    )
}
fn call(ctx: &Ctx<'_>, name: &str, args: &[Expr]) -> Result<Expr, Error> {
    ctx.construct(ctx.registry().function(name).ok_or_else(mixing)?, args)
}
fn parts<'w>(ctx: &Ctx<'w>, e: Expr, name: &str) -> Result<Option<&'w [Expr]>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if Some(function) == ctx.registry().function(name) => Some(arguments),
        _ => None,
    })
}
fn int(ctx: &Ctx<'_>, n: i64) -> Result<Expr, Error> {
    ctx.integer(Integer::from_i64(n))
}
fn characteristic(ctx: &Ctx<'_>, n: &Integer) -> Result<u64, Error> {
    let bad = || {
        invalid(
            "q",
            "FiniteField needs a prime power greater than one fitting a machine word",
        )
    };
    let q = n
        .to_i128()
        .and_then(|i| u64::try_from(i).ok())
        .filter(|&q| q > 1)
        .ok_or_else(bad)?;
    let factors = factor_u64(q, ctx.run()).map_err(|e| match e {
        NumberTheoryError::Interrupted(i) => Error::from(i),
        _ => bad(),
    })?;
    match factors.factors() {
        [(p, _)] => Ok(*p),
        _ => Err(bad()),
    }
}
fn field(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let [Value::Integer(n)] = args else {
        return Err(invalid("q", "expected an integer"));
    };
    characteristic(ctx, n)?;
    Ok(Value::Expr(call(ctx, FIELD, &[ctx.integer(n.clone())?])?))
}
#[derive(Clone, Copy)]
pub enum Domain {
    Standard(u16),
    Finite(u64),
}
impl Domain {
    pub fn of(ctx: &Ctx<'_>, d: Expr) -> Result<Self, Error> {
        for (name, flag) in [
            ("Integers", D::INTEGERS),
            ("Rationals", D::RATIONALS),
            ("Reals", D::REALS),
            ("Complexes", D::COMPLEXES),
        ] {
            if parts(ctx, d, name)?.is_some() {
                return Ok(Self::Standard(flag));
            }
        }
        if let Some([q]) = parts(ctx, d, FIELD)?
            && let NodeView::Integer(n) = ctx.view(*q)?
        {
            return Ok(Self::Finite(characteristic(ctx, n)?));
        }
        Err(mixing())
    }
    pub fn coefficient(self, ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
        match self {
            Self::Standard(flag) => {
                let f = ctx.facts(e)?;
                if f.is_finite_scalar() && f.domain.standard.contains(flag | (flag - 1)) {
                    return Ok(e);
                }
            }
            Self::Finite(p) => {
                let value = match ctx.view(e)? {
                    NodeView::Integer(n) => remainder_u64(n, p),
                    NodeView::Rational(q) => verin_number_theory::Modulus::new(p)
                        .and_then(|m| {
                            m.divide(
                                remainder_u64(q.numerator(), p),
                                remainder_u64(q.denominator(), p),
                            )
                        })
                        .ok_or_else(mixing)?,
                    _ => return Err(mixing()),
                };
                return ctx.integer(Integer::from_u64(value));
            }
        }
        Err(mixing())
    }
    fn reduce(self, ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
        match self {
            Self::Standard(_) => Ok(e),
            Self::Finite(_) => self.coefficient(ctx, e),
        }
    }
}
fn label(ctx: &Ctx<'_>, name: &str) -> Result<Expr, Error> {
    let chars = name
        .chars()
        .map(|c| int(ctx, i64::from(u32::from(c))))
        .collect::<Result<Vec<_>, _>>()?;
    ctx.construct_builtin(F::Tuple, &chars)
}
fn tuple<'w>(ctx: &Ctx<'w>, value: Expr) -> Result<&'w [Expr], Error> {
    match ctx.view(value)? {
        NodeView::Call {
            function,
            arguments,
        } if function == F::Tuple.id() => Ok(arguments),
        _ => Err(mixing()),
    }
}
fn create(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let [names, Value::Expr(domain)] = args else {
        return Err(mixing());
    };
    let names = match names {
        Value::Text(_) => std::slice::from_ref(names),
        Value::List(names) => names,
        _ => return Err(invalid("names", "provide one or more indeterminate names")),
    };
    let mut seen = BTreeSet::new();
    let labels = names
        .iter()
        .map(|name| {
            let Value::Text(name) = name else {
                return Err(invalid(
                    "names",
                    "give each indeterminate its own string name",
                ));
            };
            if name.is_empty() || name.chars().any(char::is_whitespace) || !seen.insert(name) {
                return Err(invalid(
                    "names",
                    "use distinct nonempty names without whitespace; pass each name separately",
                ));
            }
            label(ctx, name)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let names = match labels.as_slice() {
        [] => return Err(invalid("names", "provide at least one indeterminate name")),
        [only] => *only, // Retain the original single-generator encoding.
        _ => ctx.construct_builtin(F::Tuple, &labels)?,
    };
    Domain::of(ctx, *domain)?;
    let r = call(ctx, RING, &[*domain, names])?;
    let ring = Ring::new(ctx, r)?;
    Ok(Value::List(
        std::iter::once(r)
            .chain(ring.generators)
            .map(Value::Expr)
            .collect(),
    ))
}
pub(super) fn owner(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Expr>, Error> {
    for name in [GEN, ELEMENT, PARTIAL] {
        if let Some([r, ..]) = parts(ctx, e, name)? {
            return Ok(Some(*r));
        }
    }
    Ok(None)
}
fn ring(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let [Value::Expr(e)] = args else {
        return Err(mixing());
    };
    Ok(Value::Expr(
        owner(ctx, split_guards(ctx, ctx.force(*e)?)?.0)?.ok_or_else(mixing)?,
    ))
}

type Polynomial = BTreeMap<Vec<u32>, Expr>;
const DEGREE_LIMIT: u32 = 100_000;
struct Ring<'c, 'w> {
    ctx: &'c Ctx<'w>,
    r: Expr,
    domain: Domain,
    labels: Vec<Expr>,
    generators: Vec<Expr>,
    zero: Expr,
    one: Expr,
}
impl<'c, 'w> Ring<'c, 'w> {
    fn new(ctx: &'c Ctx<'w>, r: Expr) -> Result<Self, Error> {
        let Some([d, names]) = parts(ctx, r, RING)? else {
            return Err(mixing());
        };
        let items = tuple(ctx, *names)?;
        let labels = match items.first() {
            Some(first) if matches!(ctx.view(*first)?, NodeView::Integer(_)) => vec![*names],
            Some(_) => items.to_vec(),
            None => return Err(mixing()),
        };
        let generators = if labels.len() == 1 {
            vec![call(ctx, GEN, &[r])?]
        } else {
            (0..labels.len())
                .map(|i| call(ctx, GEN, &[r, int(ctx, i as i64)?]))
                .collect::<Result<_, _>>()?
        };
        Ok(Self {
            ctx,
            r,
            domain: Domain::of(ctx, *d)?,
            labels,
            generators,
            zero: int(ctx, 0)?,
            one: int(ctx, 1)?,
        })
    }
    fn origin(&self) -> Vec<u32> {
        vec![0; self.labels.len()]
    }
    fn variable(&self, e: Expr) -> Option<usize> {
        self.generators.iter().position(|&v| v == e)
    }
    fn names_error(&self, parameter: &str) -> Result<Error, Error> {
        let mut names = Vec::new();
        for &label in &self.labels {
            let mut name = String::new();
            for &c in tuple(self.ctx, label)? {
                if let NodeView::Integer(n) = self.ctx.view(c)?
                    && let Some(c) = n
                        .to_i64()
                        .and_then(|v| u32::try_from(v).ok())
                        .and_then(char::from_u32)
                {
                    name.push(c);
                }
            }
            names.push(name);
        }
        Ok(invalid(
            parameter,
            &format!(
                "use a mapping keyed by this ring's distinct indeterminates: {}",
                names.join(", ")
            ),
        ))
    }
    fn constant(&self, c: Expr) -> Polynomial {
        if c == self.zero {
            Polynomial::new()
        } else {
            [(self.origin(), c)].into()
        }
    }
    fn exponent(&self, e: Expr) -> Result<u32, Error> {
        let NodeView::Integer(n) = self.ctx.view(e)? else {
            return Err(exponent_error());
        };
        n.to_i64()
            .and_then(|n| u32::try_from(n).ok())
            .filter(|&n| n <= DEGREE_LIMIT)
            .ok_or_else(exponent_error)
    }
    fn read(&self, e: Expr) -> Result<Polynomial, Error> {
        if let Some([r, value, _]) = parts(self.ctx, e, PARTIAL)? {
            if *r != self.r || parts(self.ctx, *value, PARTIAL)?.is_some() {
                return Err(mixing());
            }
            return self.read(*value);
        }
        if let Some(i) = self.variable(e) {
            let mut m = self.origin();
            m[i] = 1;
            return Ok([(m, self.one)].into());
        }
        if let Some([r, cs @ ..]) = parts(self.ctx, e, ELEMENT)? {
            if *r != self.r || cs.is_empty() {
                return Err(mixing());
            }
            let mut result = Polynomial::new();
            for (i, &term) in cs.iter().enumerate() {
                let (m, c) = if self.generators.len() == 1 {
                    (vec![i as u32], term)
                } else {
                    let [c, powers @ ..] = tuple(self.ctx, term)? else {
                        return Err(mixing());
                    };
                    if powers.len() != self.labels.len() {
                        return Err(mixing());
                    }
                    (
                        powers
                            .iter()
                            .map(|&e| self.exponent(e))
                            .collect::<Result<_, _>>()?,
                        *c,
                    )
                };
                if c != self.zero {
                    result.insert(m, c);
                }
            }
            return Ok(result);
        }
        Ok(self.constant(self.domain.coefficient(self.ctx, e)?))
    }
    fn build(&self, p: Polynomial) -> Result<Expr, Error> {
        if p.len() == 1
            && let Some((m, &c)) = p.first_key_value()
            && c == self.one
            && m.iter().copied().sum::<u32>() == 1
            && let Some(i) = m.iter().position(|&n| n == 1)
        {
            return Ok(self.generators[i]);
        }
        let mut args = vec![self.r];
        if self.generators.len() == 1 {
            let degree = p.last_key_value().map_or(0, |(m, _)| m[0]) as usize;
            args.resize(degree + 2, self.zero);
            for (m, c) in p {
                args[m[0] as usize + 1] = c;
            }
        } else {
            let p = if p.is_empty() {
                [(self.origin(), self.zero)].into()
            } else {
                p
            };
            for (m, c) in p {
                let mut term = vec![c];
                for n in m {
                    term.push(int(self.ctx, i64::from(n))?);
                }
                args.push(self.ctx.construct_builtin(F::Tuple, &term)?);
            }
        }
        call(self.ctx, ELEMENT, &args)
    }
    fn collect(&self, out: &mut Polynomial, m: Vec<u32>, c: Expr) -> Result<(), Error> {
        let c = if let Some(previous) = out.get(&m) {
            self.ctx.add(*previous, c)?
        } else {
            c
        };
        let c = self.domain.reduce(self.ctx, c)?;
        if c == self.zero {
            out.remove(&m);
        } else {
            out.insert(m, c);
        }
        Ok(())
    }
    fn product(&self, a: &Polynomial, b: &Polynomial) -> Result<Polynomial, Error> {
        let mut out = Polynomial::new();
        for (u, &c) in a {
            for (v, &d) in b {
                self.ctx.check()?;
                let m: Vec<u32> = u.iter().zip(v).map(|(i, j)| i + j).collect();
                if m.iter().map(|&n| u64::from(n)).sum::<u64>() > u64::from(DEGREE_LIMIT) {
                    return Err(exponent_error());
                }
                self.collect(&mut out, m, self.ctx.multiply(c, d)?)?;
            }
        }
        Ok(out)
    }
    fn pow(&self, mut a: Polynomial, e: Expr) -> Result<Polynomial, Error> {
        if matches!(self.ctx.view(e)?,NodeView::Integer(n) if n.to_i64()==Some(-1)) {
            let Some(&c) = a.get(&self.origin()).filter(|_| a.len() == 1) else {
                return Err(exponent_error());
            };
            if !matches!(
                self.ctx.view(c)?,
                NodeView::Integer(_) | NodeView::Rational(_)
            ) {
                return Err(exponent_error());
            }
            return Ok(self.constant(self.domain.coefficient(self.ctx, self.ctx.power(c, e)?)?));
        }
        let mut n = self.exponent(e)?;
        let mut b = self.constant(self.one);
        while n > 0 {
            if n % 2 == 1 {
                b = self.product(&a, &b)?;
            }
            n /= 2;
            if n > 0 {
                a = self.product(&a, &a)?;
            }
        }
        Ok(b)
    }
    fn guard_depends_on_generator(
        &self,
        guard: Expr,
        sources: &[Option<Expr>],
        points: Option<&[Option<Expr>]>,
    ) -> Result<bool, Error> {
        let ctx = self.ctx;
        let mut seen = IdSet::default();
        let mut pending = vec![guard];
        while let Some(e) = pending.pop() {
            ctx.check()?;
            if !seen.insert(e) {
                continue;
            }
            if let Some(r) = owner(ctx, e)? {
                // A scoped constant is not variable dependence. Inspect the
                // polynomial, not its encoding (which includes ring metadata).
                if r == self.r
                    && self.read(e)?.keys().any(|m| {
                        m.iter()
                            .enumerate()
                            .any(|(i, &n)| n != 0 && points.is_none_or(|at| at[i].is_some()))
                    })
                {
                    return Ok(true);
                }
                continue;
            }
            match ctx.view(e)? {
                NodeView::Symbol(id) if !sources.is_empty() => {
                    let def = ctx.symbol_definition(id)?;
                    if sources.contains(&Some(e))
                        || (def.decorations.is_empty()
                            && self.labels.contains(&label(ctx, def.name)?))
                    {
                        return Ok(true);
                    }
                }
                NodeView::Call { arguments, .. } => pending.extend_from_slice(arguments),
                NodeView::Apply { head, arguments } => {
                    pending.push(head);
                    pending.extend_from_slice(arguments);
                }
                NodeView::Guarded { value, conditions } => {
                    pending.push(value);
                    pending.extend_from_slice(conditions);
                }
                NodeView::Lambda { body, .. } | NodeView::Operator { formula: body, .. } => {
                    pending.push(body)
                }
                NodeView::Pending(_) => pending.push(ctx.force(e)?),
                _ => {}
            }
        }
        Ok(false)
    }

    fn import(&self, e: Expr, sources: &mut [Option<Expr>]) -> Result<Expr, Error> {
        let ctx = self.ctx;
        ctx.check()?;
        if owner(ctx, e)?.is_some() {
            self.read(e)?;
            return Ok(e);
        }
        match ctx.view(e)? {
            NodeView::Symbol(id) => {
                if let Some(i) = sources.iter().position(|s| *s == Some(e)) {
                    return Ok(self.generators[i]);
                }
                let def = ctx.symbol_definition(id)?;
                if def.decorations.is_empty()
                    && let Some(i) = {
                        let label = label(ctx, def.name)?;
                        self.labels.iter().position(|&l| l == label)
                    }
                {
                    if sources[i].is_some() {
                        return Err(invalid(
                            "variables",
                            "two symbols map to one indeterminate; use distinct variables",
                        ));
                    }
                    sources[i] = Some(e);
                    return Ok(self.generators[i]);
                }
            }
            NodeView::Apply { head, arguments } => {
                // The head can be a value of its own, as in `f(x)(2)`.
                if !matches!(ctx.view(head)?, NodeView::Symbol(_))
                    && self.guard_depends_on_generator(head, sources, None)?
                {
                    return Err(not_a_polynomial());
                }
                for &a in arguments {
                    if self.import(a, sources)? != a {
                        return Err(not_a_polynomial());
                    }
                }
            }
            NodeView::Pending(_) if self.guard_depends_on_generator(e, sources, None)? => {
                return self.import(ctx.force(e)?, sources);
            }
            NodeView::Lambda { .. } | NodeView::Operator { .. } | NodeView::Guarded { .. }
                if self.guard_depends_on_generator(e, sources, None)? =>
            {
                return Err(not_a_polynomial());
            }
            NodeView::Call {
                function,
                arguments,
            } => {
                let mapped = arguments
                    .iter()
                    .map(|&a| self.import(a, sources))
                    .collect::<Result<Vec<_>, _>>()?;
                if mapped != arguments {
                    if ![F::Add, F::Multiply, F::Power]
                        .iter()
                        .any(|f| f.id() == function)
                    {
                        return Err(invalid(
                            "expression",
                            "use a polynomial in the mapped variables",
                        ));
                    }
                    return ctx.construct(function, &mapped);
                }
            }
            _ => {}
        }
        Ok(e)
    }
}
fn not_a_polynomial() -> Error {
    invalid(
        "expression",
        "a function of an indeterminate is not a polynomial",
    )
}
fn exponent_error() -> Error {
    invalid(
        "exponent",
        "use a nonnegative integer exponent within the polynomial degree limit",
    )
}
fn arithmetic(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let [Value::Text(op), rest @ ..] = args else {
        return Ok(Value::Nothing);
    };
    let mut r = None;
    let mut es = Vec::new();
    for arg in rest {
        let Value::Expr(e) = arg else {
            return Err(mixing());
        };
        if let Some(k) = owner(ctx, *e)? {
            r = Some(k);
        }
        es.push(*e);
    }
    let ring = Ring::new(ctx, r.ok_or_else(mixing)?)?;
    let Some((&base, tail)) = es.split_first() else {
        return Err(mixing());
    };
    let mut a = ring.read(base)?;
    for &e in tail {
        match op.as_str() {
            "power" => a = ring.pow(a, e)?,
            "multiply" => a = ring.product(&a, &ring.read(e)?)?,
            "add" => {
                for (m, c) in ring.read(e)? {
                    ring.collect(&mut a, m, c)?;
                }
            }
            _ => return Err(mixing()),
        }
    }
    Ok(Value::Expr(ring.build(a)?))
}
fn convert(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let [Value::Expr(r), Value::Expr(e), mapping] = args else {
        return Err(mixing());
    };
    let ring = Ring::new(ctx, *r)?;
    let mut sources = vec![None; ring.generators.len()];
    let bad = || {
        invalid(
            "variables",
            "map each symbol to a distinct indeterminate of the destination ring",
        )
    };
    match mapping {
        Value::Expr(s) if sources.len() == 1 && matches!(ctx.view(*s)?, NodeView::Symbol(_)) => {
            sources[0] = Some(*s)
        }
        Value::List(pairs) => {
            for pair in pairs {
                let Value::List(pair) = pair else {
                    return Err(bad());
                };
                let [Value::Expr(s), Value::Expr(x)] = pair.as_slice() else {
                    return Err(bad());
                };
                let i = ring.variable(*x).ok_or_else(bad)?;
                if sources.contains(&Some(*s))
                    || sources[i].is_some()
                    || !matches!(ctx.view(*s)?, NodeView::Symbol(_))
                {
                    return Err(bad());
                }
                sources[i] = Some(*s);
            }
        }
        Value::Nothing => {}
        _ => return Err(bad()),
    }
    let (value, guards) = split_guards(ctx, ctx.force(*e)?)?;
    let converted = ring.import(value, &mut sources)?;
    for &guard in &guards {
        if ring.guard_depends_on_generator(guard, &sources, None)? {
            return Err(invalid(
                "expression",
                "resolve conditions on the polynomial variable before converting",
            ));
        }
    }
    Ok(Value::Expr(with_guards(
        ctx,
        ring.build(ring.read(converted)?)?,
        &guards,
    )?))
}
fn evaluate(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let [Value::Expr(p), at] = args else {
        return Err(invalid(
            "values",
            "pass a single mapping, such as p({x: 2, y: 5})",
        ));
    };
    let (p, mut guards) = split_guards(ctx, ctx.force(*p)?)?;
    let ring = Ring::new(ctx, owner(ctx, p)?.ok_or_else(mixing)?)?;
    let mut points = vec![None; ring.generators.len()];
    match at {
        Value::Expr(at) if points.len() == 1 => points[0] = Some(*at),
        Value::List(pairs) => {
            for pair in pairs {
                let Value::List(pair) = pair else {
                    return Err(ring.names_error("values")?);
                };
                let [Value::Expr(x), Value::Expr(v)] = pair.as_slice() else {
                    return Err(ring.names_error("values")?);
                };
                let Some(i) = ring.variable(*x) else {
                    return Err(ring.names_error("values")?);
                };
                if points[i].replace(*v).is_some() {
                    return Err(ring.names_error("values")?);
                }
            }
        }
        _ => return Err(ring.names_error("values")?),
    }
    if ring.generators.len() > 1 && points.iter().all(Option::is_none) {
        return Ok(Value::Expr(with_guards(ctx, p, &guards)?));
    }
    let mut assigned: Vec<_> = points.iter().map(Option::is_some).collect();
    if let Some([_, _, previous]) = parts(ctx, p, PARTIAL)? {
        for &index in tuple(ctx, *previous)? {
            let i = ring.exponent(index)? as usize;
            *assigned.get_mut(i).ok_or_else(mixing)? = true;
        }
    }
    let full = assigned.iter().all(|&done| done);
    for point in points.iter_mut().flatten() {
        let (v, g) = split_guards(ctx, ctx.force(*point)?)?;
        *point = if full && matches!(ring.domain, Domain::Standard(_)) {
            v
        } else {
            ring.domain.coefficient(ctx, v)?
        };
        guards.extend(g);
    }
    // A point must not leave a stale guard involving the coordinate it
    // replaced. Conditions on other generators or external parameters
    // remain scoped exactly as before.
    for &guard in &guards {
        if ring.guard_depends_on_generator(guard, &[], Some(&points))? {
            return Err(invalid(
                "values",
                "resolve conditions on the polynomial variable before evaluating it",
            ));
        }
    }
    let mut result = Polynomial::new();
    for (mut m, mut c) in ring.read(p)? {
        for (n, at) in m.iter_mut().zip(&points) {
            if *n > 0
                && let Some(at) = at
            {
                let factor = ctx.power(*at, int(ctx, i64::from(*n))?)?;
                c = ring.domain.reduce(ctx, ctx.multiply(c, factor)?)?;
                *n = 0;
            }
        }
        ring.collect(&mut result, m, c)?;
    }
    let result = if full {
        result.get(&ring.origin()).copied().unwrap_or(ring.zero)
    } else {
        let value = ring.build(result)?;
        let indices = assigned
            .iter()
            .enumerate()
            .filter(|&(_, &done)| done)
            .map(|(i, _)| int(ctx, i as i64))
            .collect::<Result<Vec<_>, _>>()?;
        if indices.is_empty() {
            value
        } else {
            let indices = ctx.construct_builtin(F::Tuple, &indices)?;
            call(ctx, PARTIAL, &[ring.r, value, indices])?
        }
    };
    Ok(Value::Expr(with_guards(ctx, result, &guards)?))
}
/// Builds a formal polynomial over a finite field or a scoped polynomial
/// ring. For R[x, ...], R[x, ...][t] has the original ordered generators
/// followed by the fresh formal variable t, with coefficients in R.
pub fn formal_polynomial(
    ctx: &Ctx<'_>,
    domain: Expr,
    variable: Expr,
    coefficients: &[Expr],
) -> Result<Expr, Error> {
    let bad = || {
        invalid(
            "variable",
            "give a fresh, undecorated symbol for the formal polynomial variable",
        )
    };
    let NodeView::Symbol(id) = ctx.view(variable)? else {
        return Err(bad());
    };
    let symbol = ctx.symbol_definition(id)?;
    if !symbol.decorations.is_empty() || symbol.name.chars().any(char::is_whitespace) {
        return Err(bad());
    }
    let t = label(ctx, symbol.name)?;
    let (r, source) = if let Some([base, _]) = parts(ctx, domain, RING)? {
        let source = Ring::new(ctx, domain)?;
        if source.labels.contains(&t) {
            return Err(bad());
        }
        let names = ctx.construct_builtin(
            F::Tuple,
            &source.labels.iter().copied().chain([t]).collect::<Vec<_>>(),
        )?;
        (call(ctx, RING, &[*base, names])?, Some(source))
    } else {
        (call(ctx, RING, &[domain, t])?, None)
    };
    let ring = Ring::new(ctx, r)?;
    let mut p = Polynomial::new();
    for (degree, &coefficient) in coefficients.iter().rev().enumerate() {
        ctx.check()?;
        let degree = u32::try_from(degree).map_err(|_| exponent_error())?;
        if degree > DEGREE_LIMIT {
            return Err(exponent_error());
        }
        if let Some(source) = &source {
            for (mut monomial, c) in source.read(coefficient)? {
                monomial.push(degree);
                if monomial.iter().map(|&n| u64::from(n)).sum::<u64>() > u64::from(DEGREE_LIMIT) {
                    return Err(exponent_error());
                }
                p.insert(monomial, c);
            }
        } else if coefficient != ring.zero {
            p.insert(vec![degree], ring.domain.coefficient(ctx, coefficient)?);
        }
    }
    ring.build(p)
}

/// Exact coefficients of a univariate scoped polynomial over Z or Q,
/// constant term first. The caller's symbol must name its indeterminate.
/// In particular, coefficients in a finite field are not lifted to Q.
pub fn rational_scoped_coefficients(
    ctx: &Ctx<'_>,
    polynomial: Expr,
    variable: Expr,
) -> Result<Option<Vec<Rational>>, Error> {
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(polynomial)?
    else {
        return Ok(None);
    };
    let Some(head) = ctx.registry().function_descriptor(function) else {
        return Ok(None);
    };
    let (ring, coefficients) = match (head.name.as_str(), arguments) {
        (GEN, [ring]) => (*ring, None),
        (ELEMENT, [ring, coefficients @ ..])
            if !coefficients.is_empty() && coefficients.len() - 1 <= DEGREE_LIMIT as usize =>
        {
            (*ring, Some(coefficients))
        }
        _ => return Ok(None),
    };
    let Some([domain, names]) = parts(ctx, ring, RING)? else {
        return Ok(None);
    };
    let rational = parts(ctx, *domain, "Rationals")?.is_some_and(<[_]>::is_empty);
    if !rational && !parts(ctx, *domain, "Integers")?.is_some_and(<[_]>::is_empty) {
        return Ok(None);
    }
    let NodeView::Symbol(id) = ctx.view(variable)? else {
        return Ok(None);
    };
    let variable = ctx.symbol_definition(id)?;
    if !variable.decorations.is_empty() || label(ctx, variable.name)? != *names {
        return Ok(None);
    }
    let Some(coefficients) = coefficients else {
        return Ok(Some(vec![Rational::ZERO, Rational::ONE]));
    };
    let mut result = Vec::with_capacity(coefficients.len());
    for &coefficient in coefficients {
        ctx.check()?;
        result.push(match ctx.view(coefficient)? {
            NodeView::Integer(n) => Rational::from_integer(n.clone()),
            NodeView::Rational(q) if rational => q.clone(),
            _ => return Ok(None),
        });
    }
    Ok(Some(result))
}

pub(super) fn degree(ctx: &Ctx<'_>, p: Expr, vars: &[Expr]) -> Result<Option<Value>, Error> {
    let Some(r) = owner(ctx, p)? else {
        return Ok(None);
    };
    let ring = Ring::new(ctx, r)?;
    let mut indices = BTreeSet::new();
    for &v in vars {
        let Some(i) = ring.variable(v) else {
            return Err(ring.names_error("variables")?);
        };
        if !indices.insert(i) {
            return Err(ring.names_error("variables")?);
        }
    }
    let m = ring
        .read(p)?
        .keys()
        .map(|m| indices.iter().map(|&i| u64::from(m[i])).sum())
        .max()
        .ok_or_else(|| {
            Error::new(
                ErrorKind::Undefined { condition: None },
                "the zero polynomial has no degree",
            )
        })?;
    Ok(Some(Value::Integer(Integer::from_u64(m))))
}
pub(super) fn coefficient(ctx: &Ctx<'_>, p: Expr, power: Expr) -> Result<Option<Expr>, Error> {
    let Some(r) = owner(ctx, p)? else {
        return Ok(None);
    };
    let ring = Ring::new(ctx, r)?;
    let monomial = ring.read(power)?;
    let Some((m, &c)) = monomial.first_key_value() else {
        return Err(invalid(
            "power",
            "give a monomial in this ring's indeterminates",
        ));
    };
    if monomial.len() != 1 || c != ring.one {
        return Err(invalid(
            "power",
            "give a monomial in this ring's indeterminates",
        ));
    }
    Ok(Some(ring.read(p)?.get(m).copied().unwrap_or(ring.zero)))
}

/// Equality in a polynomial ring is formal, not equality of the induced functions.
#[doc(hidden)]
pub fn ring_equality(ctx: &Ctx<'_>, c: Expr) -> Result<Expr, Error> {
    let NodeView::Call {
        function,
        arguments: [a, b],
    } = ctx.view(c)?
    else {
        return Ok(c);
    };
    if function != F::Equal.id() && function != F::NotEqual.id() {
        return Ok(c);
    }
    let Some(r) = owner(ctx, *a)?.or(owner(ctx, *b)?) else {
        return Ok(c);
    };
    let ring = Ring::new(ctx, r)?;
    let (a, b) = (ring.read(*a)?, ring.read(*b)?);
    if a.values().chain(b.values()).any(|&v| {
        !matches!(
            ctx.view(v),
            Ok(NodeView::Integer(_) | NodeView::Rational(_))
        )
    }) {
        return Ok(c);
    }
    let yes = (a == b) == (function == F::Equal.id());
    ctx.construct_builtin(if yes { F::True } else { F::False }, &[])
}
