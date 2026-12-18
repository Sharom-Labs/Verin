//! Ring-scoped expressions. A generator holds its ring, not a workspace
//! symbol. Coefficients in ascending order keep even zero attached to the
//! ring, and Horner evaluation leaves the ring without name substitution.
use crate::operations::{split_guards, with_guards};
use verin_kernel::{
    BuiltinFunction as F, Ctx, Error, ErrorKind, Expr, FunctionDescriptor, Integer, NodeView,
    PropertyValue, RegistrationError, RegistryBuilder, StandardDomain as D, Value,
};
use verin_number_theory::{NumberTheoryError, factor_u64, remainder_u64};

const RING: &str = "PolynomialRing";
const FIELD: &str = "FiniteField";
const GEN: &str = "Indeterminate";
const ELEMENT: &str = "ring_element";

pub(super) fn register(b: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    let key = b.property_key("rounded_arithmetic");
    for (name, arity) in [
        (RING, Some(2)),
        (FIELD, Some(1)),
        (GEN, Some(1)),
        (ELEMENT, None),
    ] {
        let id = b.function(FunctionDescriptor {
            name: name.into(),
            decorations: Default::default(),
            arity,
            properties: Default::default(),
            construct: None,
            facts: None,
        })?;
        if matches!(name, GEN | ELEMENT) {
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
enum Domain {
    Standard(u16),
    Finite(u64),
}
impl Domain {
    fn of(ctx: &Ctx<'_>, d: Expr) -> Result<Self, Error> {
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
    fn coefficient(self, ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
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
fn create(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let [Value::Text(name), Value::Expr(domain)] = args else {
        return Err(mixing());
    };
    if name.trim().is_empty() {
        return Err(invalid("name", "give the indeterminate a nonempty name"));
    }
    Domain::of(ctx, *domain)?;
    let chars = name
        .chars()
        .map(|c| int(ctx, c as i64))
        .collect::<Result<Vec<_>, _>>()?;
    let r = call(
        ctx,
        RING,
        &[*domain, ctx.construct_builtin(F::Tuple, &chars)?],
    )?;
    Ok(Value::List(vec![
        Value::Expr(r),
        Value::Expr(call(ctx, GEN, &[r])?),
    ]))
}
pub(super) fn owner(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Expr>, Error> {
    for name in [GEN, ELEMENT] {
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
struct Ring<'c, 'w> {
    ctx: &'c Ctx<'w>,
    r: Expr,
    domain: Domain,
    x: Expr,
    zero: Expr,
    one: Expr,
}
impl<'c, 'w> Ring<'c, 'w> {
    fn new(ctx: &'c Ctx<'w>, r: Expr) -> Result<Self, Error> {
        let Some([d, _]) = parts(ctx, r, RING)? else {
            return Err(mixing());
        };
        Ok(Self {
            ctx,
            r,
            domain: Domain::of(ctx, *d)?,
            x: call(ctx, GEN, &[r])?,
            zero: int(ctx, 0)?,
            one: int(ctx, 1)?,
        })
    }
    fn read(&self, e: Expr) -> Result<Vec<Expr>, Error> {
        if e == self.x {
            return Ok(vec![self.zero, self.one]);
        }
        if let Some([r, cs @ ..]) = parts(self.ctx, e, ELEMENT)? {
            if *r != self.r || cs.is_empty() {
                return Err(mixing());
            }
            return Ok(cs.to_vec());
        }
        Ok(vec![self.domain.coefficient(self.ctx, e)?])
    }
    fn build(&self, mut c: Vec<Expr>) -> Result<Expr, Error> {
        while c.len() > 1 && c.last() == Some(&self.zero) {
            c.pop();
        }
        if c == [self.zero, self.one] {
            return Ok(self.x);
        }
        c.insert(0, self.r);
        call(self.ctx, ELEMENT, &c)
    }
    fn product(&self, a: &[Expr], b: &[Expr]) -> Result<Vec<Expr>, Error> {
        let mut out = vec![self.zero; a.len() + b.len() - 1];
        for (i, &u) in a.iter().enumerate() {
            self.ctx.check()?;
            if u == self.zero {
                continue;
            }
            for (j, &v) in b.iter().enumerate() {
                if v != self.zero {
                    out[i + j] = self.domain.reduce(
                        self.ctx,
                        self.ctx.add(out[i + j], self.ctx.multiply(u, v)?)?,
                    )?;
                }
            }
        }
        Ok(out)
    }
    fn pow(&self, mut a: Vec<Expr>, e: Expr) -> Result<Vec<Expr>, Error> {
        let error = || {
            invalid(
                "exponent",
                "use a nonnegative integer exponent within the polynomial degree limit",
            )
        };
        let NodeView::Integer(n) = self.ctx.view(e)? else {
            return Err(error());
        };
        if n.to_i64() == Some(-1)
            && a.len() == 1
            && matches!(
                self.ctx.view(a[0])?,
                NodeView::Integer(_) | NodeView::Rational(_)
            )
        {
            let reciprocal = self.ctx.power(a[0], e)?;
            return Ok(vec![self.domain.coefficient(self.ctx, reciprocal)?]);
        }
        let mut n = n
            .to_i64()
            .filter(|&n| (0..=100000).contains(&n))
            .ok_or_else(error)?;
        if (a.len() - 1).saturating_mul(n as usize) > 100000 {
            return Err(error());
        }
        let mut b = vec![self.one];
        while n > 0 {
            if n % 2 == 1 {
                b = self.product(&a, &b)?
            }
            n /= 2;
            if n > 0 {
                a = self.product(&a, &a)?
            }
        }
        Ok(b)
    }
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
            r = Some(k)
        }
        es.push(*e)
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
                let b = ring.read(e)?;
                a.resize(a.len().max(b.len()), ring.zero);
                for (x, y) in a.iter_mut().zip(b) {
                    *x = ring.domain.reduce(ctx, ctx.add(*x, y)?)?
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
    let bad = || {
        invalid(
            "variables",
            "map each symbol to a distinct indeterminate of the destination ring",
        )
    };
    let mut source = None;
    if let Value::List(pairs) = mapping {
        for pair in pairs {
            let Value::List(pair) = pair else {
                return Err(bad());
            };
            let [Value::Expr(s), Value::Expr(x)] = pair.as_slice() else {
                return Err(bad());
            };
            if *x != ring.x
                || source.replace(*s).is_some()
                || !matches!(ctx.view(*s)?, NodeView::Symbol(_))
            {
                return Err(bad());
            }
        }
    } else if !matches!(mapping, Value::Nothing) {
        return Err(bad());
    }
    let (value, guards) = split_guards(ctx, ctx.force(*e)?)?;
    let converted = ring.import(value, &mut source)?;
    // Cancellation can remove a variable from the body but leave it
    // in a guard (x/x). It must not turn into a constant polynomial.
    for &guard in &guards {
        if ring.import(guard, &mut source)? != guard {
            return Err(invalid(
                "expression",
                "resolve conditions on the polynomial variable before converting",
            ));
        }
    }
    let result = ring.build(ring.read(converted)?)?;
    Ok(Value::Expr(with_guards(ctx, result, &guards)?))
}
impl Ring<'_, '_> {
    fn import(&self, e: Expr, source: &mut Option<Expr>) -> Result<Expr, Error> {
        let ctx = self.ctx;
        ctx.check()?;
        if owner(ctx, e)?.is_some() {
            self.read(e)?;
            return Ok(e);
        }
        match ctx.view(e)? {
            NodeView::Symbol(id) => {
                let def = ctx.symbol_definition(id)?;
                let chars = def
                    .name
                    .chars()
                    .map(|c| int(ctx, c as i64))
                    .collect::<Result<Vec<_>, _>>()?;
                let label = ctx.construct_builtin(F::Tuple, &chars)?;
                if *source == Some(e)
                    || (def.decorations.is_empty()
                        && parts(ctx, self.r, RING)?.is_some_and(|a| a.get(1) == Some(&label)))
                {
                    if source.is_some_and(|s| s != e) {
                        return Err(invalid(
                            "variables",
                            "two symbols map to one indeterminate; use distinct variables",
                        ));
                    }
                    *source = Some(e);
                    return Ok(self.x);
                }
            }
            NodeView::Apply { arguments, .. } => {
                for &a in arguments {
                    if self.import(a, source)? != a {
                        return Err(invalid(
                            "expression",
                            "a function of the variable is not a polynomial",
                        ));
                    }
                }
            }
            NodeView::Call {
                function,
                arguments,
            } => {
                let mut mapped = Vec::new();
                for &a in arguments {
                    mapped.push(self.import(a, source)?)
                }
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
fn evaluate(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let [Value::Expr(p), Value::Expr(at)] = args else {
        return Err(mixing());
    };
    let (p, guards) = split_guards(ctx, ctx.force(*p)?)?;
    let ring = Ring::new(ctx, owner(ctx, p)?.ok_or_else(mixing)?)?;
    let mut cs = ring.read(p)?;
    let mut result = cs.pop().ok_or_else(mixing)?;
    for c in cs.into_iter().rev() {
        result = ring
            .domain
            .reduce(ctx, ctx.add(ctx.multiply(result, *at)?, c)?)?;
    }
    Ok(Value::Expr(with_guards(ctx, result, &guards)?))
}

pub(super) fn degree(ctx: &Ctx<'_>, p: Expr, vars: &[Expr]) -> Result<Option<Value>, Error> {
    let Some(r) = owner(ctx, p)? else {
        return Ok(None);
    };
    let ring = Ring::new(ctx, r)?;
    if vars != [ring.x] {
        return Err(invalid("variables", "use this ring's indeterminate"));
    }
    let cs = ring.read(p)?;
    if cs == [ring.zero] {
        return Err(Error::new(
            ErrorKind::Undefined { condition: None },
            "the zero polynomial has no degree",
        ));
    }
    Ok(Some(Value::Integer(Integer::from_i64(
        (cs.len() - 1) as i64,
    ))))
}

pub(super) fn coefficient(ctx: &Ctx<'_>, p: Expr, power: Expr) -> Result<Option<Expr>, Error> {
    let Some(r) = owner(ctx, p)? else {
        return Ok(None);
    };
    let ring = Ring::new(ctx, r)?;
    let monomial = ring.read(power)?;
    if monomial.last() != Some(&ring.one)
        || monomial[..monomial.len() - 1]
            .iter()
            .any(|v| *v != ring.zero)
    {
        return Err(invalid(
            "power",
            "give a power of this ring's indeterminate",
        ));
    }
    Ok(Some(
        ring.read(p)?
            .get(monomial.len() - 1)
            .copied()
            .unwrap_or(ring.zero),
    ))
}

/// Equality in a polynomial ring is formal, not equality of the induced
/// functions on a finite field. Undecided coefficients remain undecided.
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
    if a.iter().chain(&b).any(|&v| {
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
