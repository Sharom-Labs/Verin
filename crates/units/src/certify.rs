//! The `unit_conversion` checker for `convert_units`: an independent, exact
//! confirmation that the result equals the input.
//!
//! It never builds expressions. Each side is read as a monomial: an exact
//! rational coefficient times powers of atoms (symbols and π),
//! and every unit atom contributes its catalogue scale (with its prefix as
//! a power of ten) and the base-unit exponents of its dimension. The two
//! sides agree when the coefficients are equal and every atom's exponent
//! matches, all in exact rational arithmetic. So a wrong scale, a dropped
//! prefix, or a coefficient that does not cancel is caught, and nothing
//! relies on the construction rules that made the result. Sums are not
//! monomials; they are reported as unsupported rather than guessed.
//!
//! The result must also be in the target's units: `c * target` with only
//! coherent SI units (scale one) left in `c`, never `kilometer` for a
//! conversion to meters.

use verin_checking::core::units::{self, MonomialKind, Node};

use verin_kernel::{
    BuiltinFunction, Ctx, Error, EvidenceLevel, Expr, FactBits, Integer, NodeView, Rational,
    RegistrationError, RegistryBuilder, Value,
};

use crate::atoms::unit_of;
use crate::catalogue::Scale;

pub(crate) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    builder.checker("convert_units", check)
}

fn check(ctx: &Ctx<'_>, inputs: &[Value], output: &Value) -> Result<EvidenceLevel, Error> {
    let ([Value::Expr(value), Value::Expr(target)], Value::Expr(result)) = (inputs, output) else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let mut reader = Reader::default();
    let Some(left) = reader.lower(ctx, *value, 0)? else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let Some(right) = reader.lower(ctx, *result, 0)? else {
        return Ok(EvidenceLevel::Unsupported);
    };
    match units::equivalent(
        &reader.nodes,
        left,
        right,
        10 + reader.atoms.len(),
        ctx.run(),
    )? {
        None => return Ok(EvidenceLevel::Unsupported),
        Some(false) => return Ok(EvidenceLevel::Failed),
        Some(true) => {}
    }
    // Zero is zero times any target.
    if crate::checks::is_zero(ctx, *result)? {
        return Ok(EvidenceLevel::VerinProved);
    }
    // Equal is not enough: the claim is `c * target` with `c` free of
    // units, so `kilometer` is not `kilometer` converted to meters (R4 in
    // docs/design/checker-extraction.md). The units of `c` (the result's
    // beyond the target's) may only be coherent SI units of scale one:
    // those that turn a quantity symbol (`m` of kind mass, in SI units)
    // into a number, as in `1000*m/kg*g`.
    let (Some(wanted), Some(mut found)) = (units_in(ctx, *target)?, units_in(ctx, *result)?) else {
        return Ok(EvidenceLevel::Unsupported);
    };
    for (unit, exponent) in wanted {
        let entry = found.entry(unit).or_insert(Rational::ZERO);
        *entry = entry.subtract(&exponent, ctx.run())?;
    }
    for (unit, exponent) in found {
        if !exponent.is_zero() && !coherent(ctx, unit)? {
            return Ok(EvidenceLevel::Failed);
        }
    }
    Ok(EvidenceLevel::VerinProved)
}

/// Whether `unit` is a coherent SI unit: its scale, prefix included, is
/// exactly one.
fn coherent(ctx: &Ctx<'_>, unit: Expr) -> Result<bool, Error> {
    let Some(unit) = unit_of(ctx, unit)? else {
        return Ok(false);
    };
    let Scale::Exact {
        numerator,
        denominator,
        pi: 0,
    } = unit.entry.scale
    else {
        return Ok(false);
    };
    let ten = Rational::from_integer(Integer::from_i64(10));
    let scale = Rational::new(
        Integer::from_i128(numerator),
        Integer::from_i128(denominator),
        ctx.run(),
    )?
    .multiply(
        &ten.power(i64::from(unit.prefix_exponent()), ctx.run())?,
        ctx.run(),
    )?;
    Ok(scale == Rational::ONE)
}

/// The unit atoms of `e` (by content) and their exponents, when `e` is a
/// product of unit powers and factors free of units; `None` otherwise.
fn units_in(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Units>, Error> {
    let mut units = Units::default();
    if !collect_units(ctx, e, &Rational::ONE, &mut units)? {
        return Ok(None);
    }
    Ok(Some(units))
}

type Units = verin_kernel::IdMap<Expr, Rational>;

fn collect_units(
    ctx: &Ctx<'_>,
    e: Expr,
    exponent: &Rational,
    into: &mut Units,
) -> Result<bool, Error> {
    if unit_of(ctx, e)?.is_some() {
        let entry = into.entry(e).or_insert(Rational::ZERO);
        *entry = entry.add(exponent, ctx.run())?;
        return Ok(true);
    }
    match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if function == BuiltinFunction::Multiply.id() => {
            for &argument in arguments {
                if !collect_units(ctx, argument, exponent, into)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        NodeView::Call {
            function,
            arguments: [base, power],
        } if function == BuiltinFunction::Power.id() && mentions_unit(ctx, *base)? => {
            let power = match ctx.view(*power)? {
                NodeView::Integer(value) => Rational::from_integer(value.clone()),
                NodeView::Rational(value) => value.clone(),
                _ => return Ok(false),
            };
            collect_units(ctx, *base, &power.multiply(exponent, ctx.run())?, into)
        }
        // Any other part must be free of units.
        _ => Ok(!mentions_unit(ctx, e)?),
    }
}

/// Whether a unit occurs anywhere in `e`.
fn mentions_unit(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    let mut seen = verin_kernel::IdSet::default();
    let mut todo = vec![e];
    while let Some(e) = todo.pop() {
        if !seen.insert(e) {
            continue;
        }
        if seen.len().is_multiple_of(256) {
            ctx.check()?;
        }
        if unit_of(ctx, e)?.is_some() {
            return Ok(true);
        }
        match ctx.view(e)? {
            NodeView::Call { arguments, .. } => todo.extend_from_slice(arguments),
            NodeView::Apply { head, arguments } => {
                todo.extend_from_slice(arguments);
                todo.push(head);
            }
            NodeView::Guarded { .. } | NodeView::Pending(_) | NodeView::Lambda { .. } => {
                return Ok(true);
            }
            _ => {}
        }
    }
    Ok(false)
}

/// The catalogue's nine axes and π have fixed numbers. All other scalar
/// atoms use shared expression handles; no content hash collision is an
/// equality witness.
#[derive(Default)]
struct Reader {
    nodes: Vec<Node>,
    atoms: verin_kernel::IdMap<Expr, usize>,
}

impl Reader {
    fn push(&mut self, kind: MonomialKind, nonnegative: bool, nonzero: bool) -> usize {
        let index = self.nodes.len();
        self.nodes.push(Node {
            kind,
            nonnegative,
            nonzero,
        });
        index
    }

    fn product(&mut self, children: &[usize]) -> usize {
        match children {
            [] => self.push(MonomialKind::Number(Rational::ONE), true, true),
            [child] => *child,
            _ => {
                let (left, right) = children.split_at(children.len() / 2);
                let l = self.product(left);
                let r = self.product(right);
                self.push(
                    MonomialKind::Product(l, r),
                    self.nodes[l].nonnegative && self.nodes[r].nonnegative,
                    self.nodes[l].nonzero && self.nodes[r].nonzero,
                )
            }
        }
    }

    fn lower(&mut self, ctx: &Ctx<'_>, e: Expr, depth: usize) -> Result<Option<usize>, Error> {
        if depth > 128 || self.nodes.len() >= 4096 {
            return Ok(None);
        }
        let facts = ctx.facts(e)?;
        if facts.bits.contains(FactBits::HAS_INFINITY) {
            return Ok(None);
        }
        let positive = facts.bits.contains(FactBits::POSITIVE);
        let mut nonnegative = positive || facts.bits.contains(FactBits::NONNEGATIVE);
        let mut nonzero = positive || facts.bits.contains(FactBits::NONZERO);
        let kind = if let Some(unit) = unit_of(ctx, e)? {
            let Scale::Exact {
                numerator,
                denominator,
                pi,
            } = unit.entry.scale
            else {
                return Ok(None);
            };
            let scale = Rational::new(
                Integer::from_i128(numerator),
                Integer::from_i128(denominator),
                ctx.run(),
            )?
            .multiply(
                &Rational::from_integer(Integer::from_i64(10))
                    .power(i64::from(unit.prefix_exponent()), ctx.run())?,
                ctx.run(),
            )?;
            let mut axes = Vec::new();
            for base in 0..7 {
                let (n, d) = unit.entry.dimension.exponent(base);
                if n != 0 {
                    axes.push((
                        base,
                        Rational::new(
                            Integer::from_i64(n.into()),
                            Integer::from_i64(d.into()),
                            ctx.run(),
                        )?,
                    ));
                }
            }
            for (base, n) in [(7, unit.entry.radians), (8, unit.entry.steradians)] {
                if n != 0 {
                    axes.push((base, Rational::from_integer(Integer::from_i64(n.into()))));
                }
            }
            if pi != 0 {
                axes.push((9, Rational::from_integer(Integer::from_i64(i64::from(pi)))));
            }
            let mut factors = vec![self.push(MonomialKind::Number(scale), true, true)];
            for (i, power) in axes {
                let axis = self.push(MonomialKind::Atom(i), true, true);
                factors.push(self.push(MonomialKind::Power(axis, power), true, true));
            }
            return Ok(Some(self.product(&factors)));
        } else {
            match ctx.view(e)? {
                NodeView::Integer(x) => MonomialKind::Number(Rational::from_integer(x.clone())),
                NodeView::Rational(x) => MonomialKind::Number(x.clone()),
                NodeView::Call {
                    function,
                    arguments,
                } if function == BuiltinFunction::Multiply.id() => {
                    let mut children = Vec::new();
                    for &argument in arguments {
                        let Some(child) = self.lower(ctx, argument, depth + 1)? else {
                            return Ok(None);
                        };
                        children.push(child);
                    }
                    let i = self.product(&children);
                    self.nodes[i].nonzero |= nonzero;
                    self.nodes[i].nonnegative |= nonnegative;
                    return Ok(Some(i));
                }
                NodeView::Call {
                    function,
                    arguments: [base, power],
                } if function == BuiltinFunction::Power.id() => {
                    let q = match ctx.view(*power)? {
                        NodeView::Integer(x) => Rational::from_integer(x.clone()),
                        NodeView::Rational(x) => x.clone(),
                        _ => return Ok(None),
                    };
                    let Some(base) = self.lower(ctx, *base, depth + 1)? else {
                        return Ok(None);
                    };
                    nonzero |= self.nodes[base].nonzero || q.is_zero();
                    nonnegative |= self.nodes[base].nonnegative || q.is_zero();
                    MonomialKind::Power(base, q)
                }
                NodeView::Call {
                    function,
                    arguments: [],
                } if ctx
                    .registry()
                    .function_descriptor(function)
                    .is_some_and(|d| d.name == "pi") =>
                {
                    nonnegative = true;
                    nonzero = true;
                    MonomialKind::Atom(9)
                }
                NodeView::Symbol(_) if facts.is_finite_scalar() => {
                    let next = 10 + self.atoms.len();
                    let i = if let Some(&i) = self.atoms.get(&e) {
                        i
                    } else {
                        self.atoms.insert(e, next);
                        next
                    };
                    MonomialKind::Atom(i)
                }
                // No totality or finiteness assumption on opaque calls.
                // In particular, never absorb an undefined call into a unit
                // conversion by multiplying it by a zero coefficient.
                _ => return Ok(None),
            }
        };
        Ok(Some(self.push(kind, nonnegative, nonzero)))
    }
}
