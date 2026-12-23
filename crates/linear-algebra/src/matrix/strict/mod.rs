//! Explicit entry rings. The tagged matrix keeps its ring even when all
//! entries reduce to zero or happen to be ordinary integer representatives.

mod elimination;
mod square;

pub(crate) use elimination::span_condition;

use verin_algebra::CoefficientDomain;
use verin_kernel::{
    BuiltinFunction as F, Ctx, Error, ErrorKind, Expr, FactBits, FactSlotDescriptor, FactValue,
    Facts, FunctionDescriptor, FunctionId, Integer, NodeView, RegistrationError, RegistryBuilder,
    Value,
};

use super::{Dense, build, read_dense, split_guards, with_guards};
use crate::operations::{expression, integer_value, invalid, not_square, size};

pub(crate) const HEAD: &str = "matrix_in_ring";
const SLOT: &str = "matrix.entry_ring";

pub(crate) fn register(b: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    b.fact_slot(FactSlotDescriptor {
        name: SLOT.into(),
        hook: |_, _| Ok(None),
    })?;
    let id = b.function(FunctionDescriptor {
        name: HEAD.into(),
        arity: Some(2),
        decorations: Default::default(),
        properties: Default::default(),
        construct: Some(validate),
        facts: Some(facts),
    })?;
    let key = b.property_key(verin_algebraic_numbers::MINIMAL_POLYNOMIAL_HOOK);
    b.function_property(
        id,
        key,
        verin_kernel::PropertyValue::Native(minimal_polynomial),
    )
}

fn minimal_polynomial(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    dispatch(ctx, "minimal_polynomial", args)?.ok_or_else(domain_error)
}

fn validate(
    c: &mut verin_kernel::Construction<'_, '_>,
) -> Result<verin_kernel::RuleOutcome, Error> {
    let [domain, body] = c.arguments() else {
        return Err(domain_error());
    };
    let ctx = c.ctx();
    let dense = read_dense(ctx, "Matrix", *body)?;
    let ring = Ring::new(ctx, *domain)?;
    for &value in &dense.entries {
        if ring.coefficient(value)? != value {
            return Err(invalid(
                "entry_domain",
                "construct a matrix in its entry ring with Matrix(rows, entry_domain=...)",
            ));
        }
    }
    Ok(verin_kernel::RuleOutcome::Keep)
}
fn facts(ctx: &Ctx<'_>, _: FunctionId, args: &[Expr]) -> Facts {
    let [domain, body] = args else {
        return Facts::default();
    };
    let Ok(mut result) = ctx.facts(*body).map(std::borrow::Cow::into_owned) else {
        return Facts::default();
    };
    result.domain.standard = Default::default();
    annotate(ctx, &mut result, *domain);
    result
}
pub(crate) fn annotate(ctx: &Ctx<'_>, facts: &mut Facts, domain: Expr) {
    if let Some(slot) = ctx.fact_slot(SLOT) {
        facts.slots.push((slot, FactValue(domain.to_bits())));
    }
}
pub(crate) fn domain_of(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Expr>, Error> {
    let (e, _) = split_guards(ctx, e)?;
    match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments: [domain, _],
        } if Some(function) == ctx.registry().function(HEAD) => Ok(Some(*domain)),
        NodeView::Pending(_) => {
            let Some(slot) = ctx.fact_slot(SLOT) else {
                return Ok(None);
            };
            Ok(ctx
                .facts(e)?
                .slots
                .iter()
                .find_map(|&(id, v)| (id == slot).then(|| Expr::from_bits(v.0))))
        }
        _ => Ok(None),
    }
}
pub(crate) fn explicit(ctx: &Ctx<'_>, e: Expr) -> Result<(Option<Expr>, Expr), Error> {
    Ok(match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments: [domain, body],
        } if Some(function) == ctx.registry().function(HEAD) => (Some(*domain), *body),
        _ => (None, e),
    })
}
fn domain_error() -> Error {
    invalid(
        "entry_domain",
        "matrix entry domains do not match or an entry is not in the ring; use Matrix(M, entry_domain=...) to move matrices explicitly into a common ring",
    )
}

struct Ring<'c, 'w> {
    ctx: &'c Ctx<'w>,
    domain: Expr,
    coeff: Option<CoefficientDomain>,
    zero: Expr,
    one: Expr,
}
impl<'c, 'w> Ring<'c, 'w> {
    fn new(ctx: &'c Ctx<'w>, domain: Expr) -> Result<Self, Error> {
        let coeff = if matches!(ctx.view(domain)?,NodeView::Call{function,..} if Some(function)==ctx.registry().function("PolynomialRing"))
        {
            None
        } else {
            Some(CoefficientDomain::of(ctx, domain).map_err(|e| {
                if matches!(e.kind, ErrorKind::InvalidArgument { .. }) {
                    domain_error()
                } else {
                    e
                }
            })?)
        };
        let mut ring = Self {
            ctx,
            domain,
            coeff,
            zero: ctx.integer(Integer::ZERO)?,
            one: ctx.integer(Integer::ONE)?,
        };
        ring.zero = ring.coefficient(ring.zero)?;
        ring.one = ring.coefficient(ring.one)?;
        Ok(ring)
    }
    fn coefficient(&self, e: Expr) -> Result<Expr, Error> {
        if let Some(coeff) = self.coeff {
            return coeff.coefficient(self.ctx, e).map_err(|error| {
                if matches!(error.kind, ErrorKind::InvalidArgument { .. }) {
                    domain_error()
                } else {
                    error
                }
            });
        }
        let coerced = self.ctx.call_named(
            "polynomial_ring.apply",
            &[Value::Expr(self.domain), Value::Expr(e), Value::Nothing],
        ).map_err(|error| {
            if matches!(&error.kind, ErrorKind::InvalidArgument { parameter } if parameter == "coefficient_domain") {
                domain_error()
            } else {
                error
            }
        })?;
        match coerced {
            Value::Expr(result) => Ok(result),
            _ => Err(domain_error()),
        }
    }
    fn integer(&self, n: usize) -> Result<Expr, Error> {
        self.coefficient(self.ctx.integer(Integer::from_u64(n as u64))?)
    }
    fn add(&self, a: Expr, b: Expr) -> Result<Expr, Error> {
        self.coefficient(self.ctx.add(a, b)?)
    }
    fn mul(&self, a: Expr, b: Expr) -> Result<Expr, Error> {
        self.coefficient(self.ctx.multiply(a, b)?)
    }
    fn neg(&self, a: Expr) -> Result<Expr, Error> {
        self.coefficient(
            self.ctx
                .multiply(self.ctx.integer(Integer::from_i64(-1))?, a)?,
        )
    }
    fn sub(&self, a: Expr, b: Expr) -> Result<Expr, Error> {
        self.add(a, self.neg(b)?)
    }
    fn divide(&self, a: Expr, b: Expr) -> Result<Expr, Error> {
        if self.is_zero(b)? {
            return Err(crate::operations::inverse::singular());
        }
        if !self.known_nonzero(b)? {
            return Err(invalid(
                "entry_domain",
                "division needs a provably nonzero divisor in the entry ring",
            ));
        }
        let inverse = self
            .ctx
            .power(b, self.ctx.integer(Integer::from_i64(-1))?)?;
        let inverse = if matches!(self.coeff, Some(CoefficientDomain::Finite(_))) {
            self.coefficient(inverse)?
        } else {
            inverse
        };
        self.coefficient(self.ctx.multiply(a, inverse)?)
    }
    fn is_zero(&self, e: Expr) -> Result<bool, Error> {
        Ok(e == self.zero || self.ctx.facts(e)?.bits.contains(FactBits::ZERO))
    }
    fn known_nonzero(&self, e: Expr) -> Result<bool, Error> {
        if self.is_zero(e)? {
            return Ok(false);
        }
        if self.ctx.facts(e)?.bits.contains(FactBits::NONZERO)
            || matches!(
                self.ctx.view(e)?,
                NodeView::Integer(_) | NodeView::Rational(_)
            )
        {
            return Ok(true);
        }
        if self.coeff.is_none() {
            let eq = self.ctx.construct_builtin(F::Equal, &[e, self.zero])?;
            let eq = verin_algebra::ring_equality(self.ctx, eq)?;
            return Ok(
                matches!(self.ctx.view(eq)?,NodeView::Call{function,..} if function==F::False.id()),
            );
        }
        Ok(false)
    }
    fn build(&self, d: &Dense) -> Result<Expr, Error> {
        let body = build(self.ctx, d.rows, d.columns, &d.entries)?;
        self.ctx.construct(
            self.ctx
                .registry()
                .function(HEAD)
                .ok_or_else(domain_error)?,
            &[self.domain, body],
        )
    }
    fn result(&self, d: &Dense, g: &[Expr]) -> Result<Value, Error> {
        Ok(Value::Expr(with_guards(self.ctx, self.build(d)?, g)?))
    }
    fn scalar(&self, v: Expr, g: &[Expr]) -> Result<Value, Error> {
        Ok(Value::Expr(with_guards(self.ctx, v, g)?))
    }
    fn identity(&self, n: usize) -> Dense {
        let mut entries = vec![self.zero; n * n];
        for i in 0..n {
            entries[i * n + i] = self.one;
        }
        Dense {
            rows: n,
            columns: n,
            entries,
        }
    }
    fn sum(&self, a: &Dense, b: &Dense) -> Result<Dense, Error> {
        if (a.rows, a.columns) != (b.rows, b.columns) {
            return Err(shapes());
        }
        let entries = a
            .entries
            .iter()
            .zip(&b.entries)
            .map(|(&u, &v)| self.add(u, v))
            .collect::<Result<_, _>>()?;
        Ok(Dense {
            rows: a.rows,
            columns: a.columns,
            entries,
        })
    }
    fn product(&self, a: &Dense, b: &Dense) -> Result<Dense, Error> {
        if a.columns != b.rows {
            return Err(shapes());
        }
        let mut entries = Vec::new();
        for i in 0..a.rows {
            for j in 0..b.columns {
                let mut c = self.zero;
                for k in 0..a.columns {
                    self.ctx.check()?;
                    c = self.add(c, self.mul(a.entry(i, k), b.entry(k, j))?)?;
                }
                entries.push(c);
            }
        }
        Ok(Dense {
            rows: a.rows,
            columns: b.columns,
            entries,
        })
    }
    fn scale(&self, mut a: Dense, k: Expr) -> Result<Dense, Error> {
        let k = self.coefficient(k)?;
        for e in &mut a.entries {
            *e = self.mul(*e, k)?;
        }
        Ok(a)
    }
    fn power(&self, mut a: Dense, args: &[Value]) -> Result<Dense, Error> {
        let Some(Value::Integer(n)) = args.get(1) else {
            return Err(invalid("exponent", "use an integer exponent"));
        };
        let Some(n) = n.to_i64() else {
            return Err(invalid(
                "exponent",
                "the exponent is outside the supported machine range",
            ));
        };
        let mut result = self.identity(a.rows);
        if n < 0 {
            a = self.inverse(&a)?;
        }
        let mut n = n.unsigned_abs();
        while n > 0 {
            if n & 1 == 1 {
                result = self.product(&result, &a)?;
            }
            n >>= 1;
            if n > 0 {
                a = self.product(&a, &a)?;
            }
        }
        Ok(result)
    }
}
fn shapes() -> Error {
    Error::new(
        ErrorKind::ShapeMismatch,
        "matrix shapes do not agree for this operation",
    )
}

pub(crate) fn matrix(
    ctx: &Ctx<'_>,
    d: Dense,
    domain: Expr,
    guards: &[Expr],
) -> Result<Value, Error> {
    let ring = Ring::new(ctx, domain)?;
    let mut d = d;
    for e in &mut d.entries {
        *e = ring.coefficient(*e)?;
    }
    ring.result(&d, guards)
}

/// Reject a known nonunit at construction, in the matrix's own ring. Keep
/// preflight bounded: no deferred operands, symbolic entries or large integers.
pub(crate) fn check_tiny_inverse(ctx: &Ctx<'_>, e: Expr) -> Result<(), Error> {
    let (e, _) = split_guards(ctx, e)?;
    let (Some(domain), body) = explicit(ctx, e)? else {
        return Ok(());
    };
    let NodeView::Call {
        arguments: rows, ..
    } = ctx.view(body)?
    else {
        return Ok(());
    };
    if !(1..=2).contains(&rows.len()) {
        return Ok(());
    }
    let mut small = Vec::with_capacity(rows.len() * rows.len());
    for &row in rows {
        let Some(entries) = super::row_entries(ctx, row)? else {
            return Ok(());
        };
        for &entry in entries {
            let NodeView::Integer(n) = ctx.view(entry)? else {
                return Ok(());
            };
            let Some(n) = n.to_i64() else { return Ok(()) };
            small.push(i128::from(n));
        }
    }
    let det = match small.as_slice() {
        [a] => *a,
        [a, b, c, d] => a * d - b * c,
        _ => return Ok(()),
    };
    // The value was normalized on construction. Only the standard integer
    // ring and a finite field need an extra check for these integer entries.
    match CoefficientDomain::of(ctx, domain) {
        Ok(CoefficientDomain::Standard(verin_kernel::StandardDomain::INTEGERS)) => {
            if det == 0 {
                return Err(crate::operations::inverse::singular());
            }
            if det != 1 && det != -1 {
                return Err(invalid(
                    "entry_domain",
                    "an integer matrix is invertible over Integers only when its determinant is 1 or -1",
                ));
            }
        }
        Ok(field @ CoefficientDomain::Finite(_)) => {
            let det = field.coefficient(ctx, ctx.integer(Integer::from_i128(det))?)?;
            if ctx.facts(det)?.bits.contains(FactBits::ZERO) {
                return Err(crate::operations::inverse::singular());
            }
        }
        Ok(CoefficientDomain::Standard(_)) if det == 0 => {
            return Err(crate::operations::inverse::singular());
        }
        Ok(_) => {}
        Err(e) if matches!(e.kind, ErrorKind::InvalidArgument { .. }) => {}
        Err(e) => return Err(e),
    }
    Ok(())
}

/// Intercept only explicit entry rings. Ordinary matrices retain their
/// inference, deferred shortcuts, and existing certificate paths.
pub(crate) fn dispatch(ctx: &Ctx<'_>, op: &str, args: &[Value]) -> Result<Option<Value>, Error> {
    let binary = matches!(op, "matrix_add" | "matrix_multiply" | "linear_solve");
    let a = expression(op, args, 0)?;
    let b = if binary {
        Some(expression(op, args, 1)?)
    } else {
        None
    };
    let pa = domain_of(ctx, a)?;
    let pb = b.map(|b| domain_of(ctx, b)).transpose()?.flatten();
    if pa.or(pb).is_none() {
        return Ok(None);
    }
    let (a, mut guards) = split_guards(ctx, ctx.force(a)?)?;
    let (da, a) = explicit(ctx, a)?;
    let (db, b) = if let Some(b) = b {
        let (b, gb) = split_guards(ctx, ctx.force(b)?)?;
        guards.extend(gb);
        let (domain, body) = explicit(ctx, b)?;
        (domain, Some(body))
    } else {
        (None, None)
    };
    let domain = da.or(db).ok_or_else(domain_error)?;
    let ring = Ring::new(ctx, domain)?;
    let mut left = da.map(|_| read_dense(ctx, op, a)).transpose()?;
    let right = if let (Some(_), Some(b)) = (db, b) {
        Some(read_dense(ctx, op, b)?)
    } else {
        None
    };
    let result = match op {
        "matrix_add" | "linear_solve" => {
            if da != db {
                return Err(domain_error());
            }
            let (Some(a), Some(b)) = (left, right) else {
                return Err(domain_error());
            };
            let d = if op == "matrix_add" {
                ring.sum(&a, &b)?
            } else {
                ring.solve(&a, &b)?
            };
            ring.result(&d, &guards)?
        }
        "matrix_multiply" => {
            let result = match (left, right, b) {
                (Some(a), Some(b), _) if da == db => ring.product(&a, &b)?,
                (Some(a), None, Some(b)) => {
                    if let Some((components, component_guards)) =
                        crate::geometry::vector_entries(ctx, b)?
                    {
                        guards.extend(component_guards);
                        let entries = components
                            .iter()
                            .map(|&entry| ring.coefficient(entry))
                            .collect::<Result<Vec<_>, _>>()?;
                        let column = Dense {
                            rows: entries.len(),
                            columns: 1,
                            entries,
                        };
                        let result = ring.product(&a, &column)?;
                        let vector = crate::geometry::vector(ctx, &result.entries)?;
                        return Ok(Some(Value::Expr(with_guards(ctx, vector, &guards)?)));
                    }
                    if ctx.facts(b)?.domain.shape.is_some() {
                        return Err(domain_error());
                    }
                    ring.scale(a, b)?
                }
                (None, Some(b), _) if ctx.facts(a)?.domain.shape.is_none() => ring.scale(b, a)?,
                _ => return Err(domain_error()),
            };
            ring.result(&result, &guards)?
        }
        _ => {
            let a = left.take().ok_or_else(domain_error)?;
            if matches!(
                op,
                "trace"
                    | "determinant"
                    | "inverse"
                    | "matrix_power"
                    | "exp"
                    | "characteristic_polynomial"
                    | "minimal_polynomial"
                    | "cofactor"
                    | "adjugate"
                    | "cofactor_matrix"
                    | "is_nilpotent"
            ) && !a.is_square()
            {
                return Err(not_square(op, &a));
            }
            match op {
                "entry" => {
                    let i = size(args, 1, "row")?;
                    let j = size(args, 2, "column")?;
                    if i >= a.rows || j >= a.columns {
                        return Err(invalid("index", "the index is outside the matrix"));
                    }
                    ring.scalar(a.entry(i, j), &guards)?
                }
                "transpose" => ring.result(&transpose(&a), &guards)?,
                "trace" => ring.scalar(
                    (0..a.rows).try_fold(ring.zero, |sum, i| ring.add(sum, a.entry(i, i)))?,
                    &guards,
                )?,
                "determinant" => ring.scalar(ring.det(&a)?, &guards)?,
                "is_invertible" => Value::Truth(ring.invertibility(&a, &guards)?),
                "inverse" => ring.result(&ring.inverse(&a)?, &guards)?,
                "matrix_power" => ring.result(&ring.power(a, args)?, &guards)?,
                "exp" => ring.result(&ring.exp(&a)?, &guards)?,
                "adjugate" => ring.result(&ring.adjugate(&a)?, &guards)?,
                "cofactor_matrix" => ring.result(&transpose(&ring.adjugate(&a)?), &guards)?,
                "cofactor" => {
                    let i = size(args, 1, "row")?;
                    let j = size(args, 2, "column")?;
                    if i >= a.rows || j >= a.columns {
                        return Err(invalid("index", "the index is outside the matrix"));
                    }
                    ring.scalar(ring.cofactor(&a, i, j)?, &guards)?
                }
                "minimal_polynomial" => {
                    let coefficients = match ring.coeff {
                        Some(CoefficientDomain::Standard(_)) => {
                            let body = build(ctx, a.rows, a.columns, &a.entries)?;
                            crate::operations::spectral::rational_minimal_polynomial(ctx, body)?
                                .coefficients()
                                .iter()
                                .rev()
                                .map(|coefficient| {
                                    crate::operations::rational_expression(ctx, coefficient)
                                })
                                .collect::<Result<Vec<_>, _>>()?
                        }
                        Some(CoefficientDomain::Finite(p)) => {
                            let modulus =
                                verin_number_theory::Modulus::new(p).ok_or_else(domain_error)?;
                            let entries = a
                                .entries
                                .iter()
                                .map(|&e| {
                                    let NodeView::Integer(value) = ctx.view(e)? else {
                                        return Err(domain_error());
                                    };
                                    Ok(verin_number_theory::remainder_u64(value, p))
                                })
                                .collect::<Result<Vec<_>, Error>>()?;
                            crate::exact::finite_minimal::coefficients(
                                &entries,
                                a.rows,
                                modulus,
                                ctx.run(),
                            )?
                            .into_iter()
                            .map(|c| ctx.integer(Integer::from_u64(c)))
                            .collect::<Result<Vec<_>, _>>()?
                        }
                        None => {
                            return Err(invalid(
                                "entry_domain",
                                "minimal_polynomial does not support a polynomial entry ring",
                            ));
                        }
                    };
                    let variable = expression(op, args, 1)?;
                    let polynomial =
                        verin_algebra::formal_polynomial(ctx, domain, variable, &coefficients)?;
                    ring.scalar(polynomial, &guards)?
                }
                "characteristic_polynomial" => {
                    let x = expression(op, args, 1)?;
                    let cs = ring.characteristic(&a)?;
                    if matches!(ctx.view(x)?, NodeView::Symbol(_)) {
                        let polynomial = verin_algebra::formal_polynomial(ctx, domain, x, &cs)?;
                        crate::operations::characteristic::finish(
                            ctx, args, x, polynomial, &guards,
                        )?
                    } else {
                        let x = ring.coefficient(x)?;
                        let value = cs[1..]
                            .iter()
                            .try_fold(cs[0], |v, &c| ring.add(ring.mul(v, x)?, c))?;
                        ring.scalar(value, &guards)?
                    }
                }
                "is_nilpotent" => {
                    let cs = ring.characteristic(&a)?;
                    let mut conditions = Vec::new();
                    for &c in &cs[1..] {
                        conditions.push(ctx.construct_builtin(F::Equal, &[c, ring.zero])?);
                    }
                    ring.scalar(ctx.construct_builtin(F::And, &conditions)?, &guards)?
                }
                "rank" | "row_reduce" | "echelon_form" | "pivot_columns" | "row_space"
                | "column_space" | "null_space" => ring.reduction(op, &a, &guards)?,
                _ => {
                    return Err(invalid(
                        "entry_domain",
                        format!("{op} is not defined for this entry ring"),
                    ));
                }
            }
        }
    };
    Ok(Some(result))
}
fn transpose(a: &Dense) -> Dense {
    let entries = (0..a.columns)
        .flat_map(|j| (0..a.rows).map(move |i| a.entry(i, j)))
        .collect();
    Dense {
        rows: a.columns,
        columns: a.rows,
        entries,
    }
}
