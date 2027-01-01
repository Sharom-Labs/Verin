//! What a series needs of its parameters. An expansion divides by leading
//! coefficients and takes roots of them; one with a symbol in it
//! (`1/(s·x + 1)` at `∞` divides by `s`) may be zero for some values, and
//! there the expansion is another one. The arithmetic records every such
//! coefficient ([`super::coefficient::Arithmetic::require_nonzero`]), and
//! the result carries `u ≠ 0` for each, unless it is known, or the result
//! states it already by being undefined there (`1/s`).

use verin_kernel::{
    BuiltinFunction, Ctx, Error, ErrorKind, Expr, FactBits, Integer, NodeView, Rational,
};
use verin_rewriting::free_symbols;

use super::coefficient::{Arithmetic, Coefficient};
use super::expand::Expander;
use super::point::Place;
use super::symbolic::{self, Symbolic};
use super::truncated::{Bound, Series};
use crate::derivative::dependence::Dependence;
use crate::limit::enclosure::excludes_zero;

/// `u ≠ 0`.
pub(crate) fn not_zero(ctx: &Ctx<'_>, u: Expr) -> Result<Expr, Error> {
    ctx.construct_builtin(BuiltinFunction::NotEqual, &[u, ctx.integer(Integer::ZERO)?])
}

/// The `u` of a condition `u ≠ 0`.
pub(crate) fn nonzero_argument(ctx: &Ctx<'_>, condition: Expr) -> Result<Option<Expr>, Error> {
    Ok(match ctx.view(condition)? {
        NodeView::Call {
            function,
            arguments: &[u, zero],
        } if function == BuiltinFunction::NotEqual.id()
            && matches!(ctx.view(zero)?, NodeView::Integer(n) if n.is_zero()) =>
        {
            Some(u)
        }
        _ => None,
    })
}

/// The stop of an expansion whose conditions can't be stated.
pub(super) fn unreadable_divisor() -> Error {
    Error::new(
        ErrorKind::PrecisionNotReached,
        "the expansion divides by a coefficient that varies and is not known to stay away from zero",
    )
}

/// Whether `u` is known to be nonzero: by its facts, or, for a constant,
/// by an enclosure of its real or imaginary part (`1 + ⅈ`, `exp(ⅈ) - 1`).
pub(crate) fn provably_nonzero(ctx: &Ctx<'_>, u: Expr) -> Result<bool, Error> {
    if ctx.facts(u)?.bits.contains(FactBits::NONZERO) {
        return Ok(true);
    }
    Ok(!matches!(ctx.view(u)?, NodeView::Symbol(_))
        && free_symbols(ctx, u)?.is_empty()
        && excludes_zero(ctx, u)?)
}

/// The conditions that the coefficients of a stored `series` state by being
/// undefined elsewhere (`a ≠ 0` for `1/a`). They hold for the whole value,
/// so whatever is computed from it needs them, also where the coefficient
/// itself drops out.
pub(super) fn stated(ctx: &Ctx<'_>, place: Place, series: &Series) -> Result<Vec<Expr>, Error> {
    let mut conditions = Vec::new();
    if !series.coefficients.iter().any(Coefficient::is_symbolic) {
        return Ok(conditions);
    }
    let arithmetic = Arithmetic::new(ctx);
    let mut defined = Defined::default();
    for c in &series.coefficients {
        if c.is_symbolic() {
            defined.add_value(ctx, arithmetic.to_expr(c)?)?;
        }
    }
    let mut dependence = Dependence::new(ctx, vec![place.variable])?;
    for u in defined.nonzero {
        // `log t` is defined and nonzero near the point.
        if dependence.mentions(ctx, u, 0)? || provably_nonzero(ctx, u)? {
            continue;
        }
        let condition = not_zero(ctx, u)?;
        if !conditions.contains(&condition) {
            conditions.push(condition);
        }
    }
    Ok(conditions)
}

/// `guards` with those of `conditions` that `coefficients` and `guards`
/// don't state.
pub(super) fn with_unstated(
    ctx: &Ctx<'_>,
    mut guards: Vec<Expr>,
    conditions: Vec<Expr>,
    coefficients: &[Coefficient],
) -> Result<Vec<Expr>, Error> {
    let open = unstated(&Arithmetic::new(ctx), conditions, &guards, coefficients)?;
    guards.extend(open);
    Ok(guards)
}

fn unstated(
    arithmetic: &Arithmetic<'_, '_>,
    mut open: Vec<Expr>,
    guards: &[Expr],
    coefficients: &[Coefficient],
) -> Result<Vec<Expr>, Error> {
    let ctx = arithmetic.ctx;
    if open.is_empty() {
        return Ok(open);
    }
    let mut defined = Defined::default();
    for &guard in guards {
        defined.add_condition(ctx, guard)?;
    }
    defined.remove_from(ctx, &mut open)?;
    for c in coefficients {
        if open.is_empty() {
            break;
        }
        if c.is_symbolic() {
            defined.add_value(ctx, arithmetic.to_expr(c)?)?;
            defined.remove_from(ctx, &mut open)?;
        }
    }
    Ok(open)
}

impl Expander<'_, '_> {
    /// The conditions met on the way, without `u ≠ 0` where `u` has a
    /// nonzero leading term at the point. An expansion only speaks about
    /// points near its own, and `1 - x ≠ 0` holds at all of them for `x = 1`.
    pub(super) fn guards_near_point(&mut self) -> Result<Vec<Expr>, Error> {
        let mut open = Vec::new();
        for guard in std::mem::take(&mut self.guards) {
            let holds = match nonzero_argument(self.ctx, guard)? {
                Some(u) if self.mentions(u)? => self.nonzero_near_point(u)?,
                _ => false,
            };
            if !holds {
                open.push(guard);
            }
        }
        Ok(open)
    }

    fn nonzero_near_point(&self, u: Expr) -> Result<bool, Error> {
        // On its own, so that nothing this needs mixes with the expansion.
        let mut other = Expander::new(self.ctx, self.place)?;
        let series = match other.expand(u, Bound::new(1, 1)) {
            Ok(series) => series,
            Err(error) if crate::limit::outcome::is_fatal(&error) => return Err(error),
            // No expansion for it: the condition stays.
            Err(_) => return Ok(false),
        };
        Ok(series.valuation().is_some()
            && matches!(series.coefficients[0], Coefficient::Rational(_))
            && other.guards.is_empty()
            && other.arithmetic.take_required().is_empty())
    }

    /// The conditions `u ≠ 0` on the parameters under which every
    /// coefficient divided by so far is nonzero near the point; `None` when
    /// one depends on the variable in a way that is not read.
    pub(crate) fn nonzero_conditions(&mut self) -> Result<Option<Vec<Expr>>, Error> {
        let mut conditions = Vec::new();
        for divisor in self.arithmetic.take_required() {
            let Some(needed) = self.needed(&divisor)? else {
                return Ok(None);
            };
            for u in needed {
                let condition = not_zero(self.ctx, u)?;
                if !conditions.contains(&condition) {
                    conditions.push(condition);
                }
            }
        }
        Ok(Some(conditions))
    }

    /// The constants that must not vanish for `divisor` to be nonzero near
    /// the point.
    fn needed(&mut self, divisor: &Symbolic) -> Result<Option<Vec<Expr>>, Error> {
        let ctx = self.ctx;
        let mut varies = false;
        for &(atom, _) in divisor.terms.iter().flat_map(|(monomial, _)| monomial) {
            varies = varies || self.mentions(atom)?;
        }
        let parts = if varies {
            let Some(parts) = self.by_logarithms(divisor)? else {
                return Ok(None);
            };
            parts
        } else {
            vec![(Vec::new(), divisor.terms.clone())]
        };
        // A polynomial in the logarithms that is not zero has no zeros near
        // t = 0: one nonzero coefficient is enough.
        for (_, terms) in &parts {
            if let [(monomial, _)] = terms.as_slice() {
                let mut known = true;
                for &(atom, _) in monomial {
                    known = known && provably_nonzero(ctx, atom)?;
                }
                if known {
                    return Ok(Some(Vec::new()));
                }
            } else if provably_nonzero(ctx, symbolic::to_expr(ctx, terms)?)? {
                return Ok(Some(Vec::new()));
            }
        }
        let Some((_, top)) = parts.first() else {
            // Zero in a form that was not collected.
            return Ok(None);
        };
        let [(monomial, _)] = top.as_slice() else {
            return Ok(Some(vec![symbolic::to_expr(ctx, top)?]));
        };
        // A product: each of its factors.
        let mut needed = Vec::new();
        for &(atom, _) in monomial {
            if provably_nonzero(ctx, atom)? {
                continue;
            }
            needed.push(match ctx.view(atom)? {
                NodeView::Call {
                    function,
                    arguments: &[base, exponent],
                } if function == BuiltinFunction::Power.id()
                    && matches!(
                        ctx.view(exponent)?,
                        NodeView::Integer(_) | NodeView::Rational(_)
                    ) =>
                {
                    base
                }
                _ => atom,
            });
        }
        Ok(Some(needed))
    }

    /// The recorded conditions that `series`, defined under `guards`, does
    /// not state itself.
    pub(super) fn conditions_beside(
        &mut self,
        series: &Series,
        guards: &[Expr],
    ) -> Result<Vec<Expr>, Error> {
        let Some(open) = self.nonzero_conditions()? else {
            return Err(unreadable_divisor());
        };
        unstated(&self.arithmetic, open, guards, &series.coefficients)
    }

    /// `ℓ`, the logarithm in `log t = ±ℓ`, and that sign.
    fn log_atom(&self) -> Result<(Expr, i8), Error> {
        let log = self.place.log_basis(self.ctx)?;
        Ok(match self.ctx.view(log)? {
            NodeView::Call {
                function,
                arguments: &[_, atom],
            } if function == BuiltinFunction::Multiply.id() => (atom, -1),
            _ => (log, 1),
        })
    }

    /// `1` for `ℓ`, `k + 1` for the logarithm of a multiple of an atom of
    /// depth `k`: each tends to infinity, more slowly than every power of
    /// the one before. `None` for anything else.
    fn log_depth(&self, atom: Expr, log: Expr) -> Result<Option<usize>, Error> {
        let ctx = self.ctx;
        let (mut inner, mut depth) = (atom, 1);
        loop {
            if inner == log {
                return Ok(Some(depth));
            }
            let NodeView::Call {
                function,
                arguments: &[argument],
            } = ctx.view(inner)?
            else {
                return Ok(None);
            };
            if function != BuiltinFunction::Log.id() {
                return Ok(None);
            }
            inner = match ctx.view(argument)? {
                NodeView::Call {
                    function,
                    arguments: &[q, rest],
                } if function == BuiltinFunction::Multiply.id()
                    && matches!(ctx.view(q)?, NodeView::Integer(_) | NodeView::Rational(_)) =>
                {
                    rest
                }
                _ => argument,
            };
            depth += 1;
        }
    }

    /// `divisor` as a polynomial in `log t`, `log(log t)`, ... and their
    /// reciprocals: the degrees in them, the strongest first, with the
    /// coefficients. `None` when the variable occurs in another way.
    fn by_logarithms(&mut self, divisor: &Symbolic) -> Result<Option<LogTerms>, Error> {
        let ctx = self.ctx;
        let (log, sign) = self.log_atom()?;
        let basis = self.place.log_basis(ctx)?;
        let mut atoms: Vec<Option<Expr>> = Vec::new();
        let mut groups: LogTerms = Vec::new();
        for (monomial, q) in &divisor.terms {
            let mut degrees: Vec<i64> = Vec::new();
            let mut rest = Vec::with_capacity(monomial.len());
            let mut q = q.clone();
            for &(atom, count) in monomial {
                if !self.mentions(atom)? {
                    rest.push((atom, count));
                    continue;
                }
                let (base, exponent) = match ctx.view(atom)? {
                    NodeView::Call {
                        function,
                        arguments: &[base, exponent],
                    } if function == BuiltinFunction::Power.id() => match ctx.view(exponent)? {
                        NodeView::Integer(n) => match n.to_i64() {
                            Some(n) => (base, n),
                            None => return Ok(None),
                        },
                        _ => return Ok(None),
                    },
                    _ => (atom, 1),
                };
                let Some(degree) = exponent.checked_mul(i64::from(count)) else {
                    return Ok(None);
                };
                let base = if base == basis {
                    if sign < 0 && degree % 2 != 0 {
                        q = q.negate();
                    }
                    log
                } else {
                    base
                };
                let Some(depth) = self.log_depth(base, log)? else {
                    return Ok(None);
                };
                // One logarithm of each depth: `log(2ℓ)` and `log(ℓ)`
                // differ by a constant.
                if atoms.len() < depth {
                    atoms.resize(depth, None);
                }
                if *atoms[depth - 1].get_or_insert(base) != base {
                    return Ok(None);
                }
                if degrees.len() < depth {
                    degrees.resize(depth, 0);
                }
                degrees[depth - 1] += degree;
            }
            while degrees.last() == Some(&0) {
                degrees.pop();
            }
            match groups.iter_mut().find(|(known, _)| *known == degrees) {
                Some((_, terms)) => terms.push((rest, q)),
                None => groups.push((degrees, vec![(rest, q)])),
            }
        }
        let mut result = Vec::with_capacity(groups.len());
        for (degrees, terms) in groups {
            let terms = symbolic::collect(ctx, terms)?;
            if !terms.is_empty() {
                result.push((degrees, terms));
            }
        }
        let length = atoms.len();
        for (degrees, _) in &mut result {
            degrees.resize(length, 0);
        }
        result.sort_by(|(a, _), (b, _)| b.cmp(a));
        Ok(Some(result))
    }
}

/// Coefficients by the degrees in `log t`, `log(log t)`, ...
type LogTerms = Vec<(Vec<i64>, Vec<(symbolic::Monomial, Rational)>)>;

/// Expressions that are nonzero wherever some values are defined.
#[derive(Default)]
pub(crate) struct Defined {
    nonzero: Vec<Expr>,
}

impl Defined {
    /// Adds what the definedness of `value` says: the bases of negative
    /// powers, the arguments of logarithms, and its guards. Only functions
    /// that need every argument defined are looked into.
    pub(crate) fn add_value(&mut self, ctx: &Ctx<'_>, value: Expr) -> Result<(), Error> {
        let mut stack = vec![value];
        while let Some(node) = stack.pop() {
            match ctx.view(node)? {
                NodeView::Guarded { value, conditions } => {
                    stack.push(value);
                    for &condition in conditions {
                        self.add_condition(ctx, condition)?;
                    }
                }
                NodeView::Call {
                    function,
                    arguments,
                } => {
                    let is = |b: BuiltinFunction| function == b.id();
                    if is(BuiltinFunction::Log)
                        || (is(BuiltinFunction::Power) && negative(ctx, arguments[1])?)
                    {
                        self.nonzero.push(arguments[0]);
                    }
                    if [
                        BuiltinFunction::Add,
                        BuiltinFunction::Multiply,
                        BuiltinFunction::Power,
                        BuiltinFunction::Sqrt,
                        BuiltinFunction::Exp,
                        BuiltinFunction::Log,
                        BuiltinFunction::Sin,
                        BuiltinFunction::Cos,
                        BuiltinFunction::Tan,
                    ]
                    .into_iter()
                    .any(is)
                    {
                        stack.extend_from_slice(arguments);
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// Adds what a condition says: `u ≠ 0`, or `¬(u ∈ NonpositiveReals)`.
    pub(crate) fn add_condition(&mut self, ctx: &Ctx<'_>, condition: Expr) -> Result<(), Error> {
        if let Some(u) = nonzero_argument(ctx, condition)? {
            self.nonzero.push(u);
        } else if let Some(u) = super::branches::off_cut_value(ctx, condition)? {
            self.nonzero.push(u);
        }
        Ok(())
    }

    /// The expressions added so far.
    pub(crate) fn nonzero(&self) -> &[Expr] {
        &self.nonzero
    }

    /// Drops the conditions `u ≠ 0` that follow.
    fn remove_from(&self, ctx: &Ctx<'_>, conditions: &mut Vec<Expr>) -> Result<(), Error> {
        let mut open = Vec::with_capacity(conditions.len());
        for &condition in conditions.iter() {
            match nonzero_argument(ctx, condition)? {
                Some(u) if self.is_nonzero(ctx, u)? => {}
                _ => open.push(condition),
            }
        }
        *conditions = open;
        Ok(())
    }

    /// Whether `u` is nonzero wherever the values are defined.
    pub(crate) fn is_nonzero(&self, ctx: &Ctx<'_>, u: Expr) -> Result<bool, Error> {
        if self.nonzero.is_empty() {
            return Ok(false);
        }
        if self.has(ctx, u)? {
            return Ok(true);
        }
        // `2s + 2` may be stated by `1/(s + 1)`: compare the reciprocals.
        let inverse = match ctx.power(u, ctx.integer(Integer::from_i64(-1))?) {
            Ok(inverse) => inverse,
            Err(error) if matches!(error.kind, ErrorKind::Undefined { .. }) => return Ok(false),
            Err(error) => return Err(error),
        };
        let inverse = match ctx.view(inverse)? {
            NodeView::Guarded { value, .. } => value,
            _ => inverse,
        };
        for factor in factors(ctx, inverse)? {
            match ctx.view(factor)? {
                NodeView::Integer(_) | NodeView::Rational(_) => {}
                NodeView::Call {
                    function,
                    arguments,
                } if function == BuiltinFunction::Power.id()
                    && negative(ctx, arguments[1])?
                    && self.has(ctx, arguments[0])? => {}
                _ => return Ok(false),
            }
        }
        Ok(true)
    }

    /// Whether `u`, or a product with the factor `u`, is one of them.
    fn has(&self, ctx: &Ctx<'_>, u: Expr) -> Result<bool, Error> {
        for &known in &self.nonzero {
            for factor in factors(ctx, known)? {
                if factor == u {
                    return Ok(true);
                }
                if let NodeView::Call {
                    function,
                    arguments,
                } = ctx.view(factor)?
                    && arguments.first() == Some(&u)
                    && (function == BuiltinFunction::Sqrt.id()
                        || (function == BuiltinFunction::Power.id()
                            && matches!(
                                ctx.view(arguments[1])?,
                                NodeView::Integer(_) | NodeView::Rational(_)
                            )))
                {
                    return Ok(true);
                }
            }
            if known == u {
                return Ok(true);
            }
        }
        Ok(false)
    }
}

fn negative(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Integer(n) => n.signum() < 0,
        NodeView::Rational(q) => q.signum() < 0,
        _ => false,
    })
}

fn factors(ctx: &Ctx<'_>, e: Expr) -> Result<Vec<Expr>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if function == BuiltinFunction::Multiply.id() => arguments.to_vec(),
        _ => vec![e],
    })
}
