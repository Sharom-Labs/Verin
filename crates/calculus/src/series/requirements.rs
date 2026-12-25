//! What a series needs of its parameters. An expansion divides by leading
//! coefficients and takes roots of them; one with a symbol in it
//! (`1/(s·x + 1)` at `∞` divides by `s`) may be zero for some values, and
//! there the expansion is another one. The arithmetic records every such
//! coefficient ([`super::coefficient::Arithmetic::require_nonzero`]), and
//! the result carries `u ≠ 0` for each, unless it is known, or the result
//! states it already by being undefined there (`1/s`).

use verin_kernel::{BuiltinFunction, Ctx, Error, ErrorKind, Expr, FactBits, Integer, NodeView};

use super::coefficient::Coefficient;
use super::expand::Expander;
use super::leading::split_by_log;
use super::symbolic::{self, Symbolic};
use super::truncated::Series;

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

fn known_nonzero(ctx: &Ctx<'_>, u: Expr) -> Result<bool, Error> {
    Ok(ctx.facts(u)?.bits.contains(FactBits::NONZERO))
}

impl Expander<'_, '_> {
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
        if let [(monomial, _)] = divisor.terms.as_slice() {
            // A product: each of its factors.
            let mut needed = Vec::new();
            for &(atom, _) in monomial {
                if known_nonzero(ctx, atom)? {
                    continue;
                }
                if self.mentions(atom)? {
                    // log t → -∞.
                    if atom != self.place.log_basis(ctx)? {
                        return Ok(None);
                    }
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
            return Ok(Some(needed));
        }
        let whole = symbolic::to_expr(ctx, &divisor.terms)?;
        if known_nonzero(ctx, whole)? {
            return Ok(Some(Vec::new()));
        }
        if !self.mentions(whole)? {
            return Ok(Some(vec![whole]));
        }
        // A polynomial in log t that is not zero has no zeros near t = 0:
        // one nonzero coefficient is enough.
        let coefficient = Coefficient::Symbolic(std::rc::Rc::new(divisor.clone()));
        let log = self.place.log_basis(ctx)?;
        let mut top = None;
        for (_, c) in split_by_log(self, &coefficient, log)? {
            if self.mentions(c)? {
                return Ok(None);
            }
            if known_nonzero(ctx, c)? {
                return Ok(Some(Vec::new()));
            }
            top = Some(c);
        }
        Ok(top.map(|c| vec![c]))
    }

    /// The recorded conditions that `series`, defined under `guards`, does
    /// not state itself.
    pub(super) fn conditions_beside(
        &mut self,
        series: &Series,
        guards: &[Expr],
    ) -> Result<Vec<Expr>, Error> {
        let ctx = self.ctx;
        let Some(mut open) = self.nonzero_conditions()? else {
            return Err(unreadable_divisor());
        };
        if open.is_empty() {
            return Ok(open);
        }
        let mut defined = Defined::default();
        for &guard in guards {
            defined.add_condition(ctx, guard)?;
        }
        defined.remove_from(ctx, &mut open)?;
        for c in &series.coefficients {
            if open.is_empty() {
                break;
            }
            if c.is_symbolic() {
                defined.add_value(ctx, self.arithmetic.to_expr(c)?)?;
                defined.remove_from(ctx, &mut open)?;
            }
        }
        Ok(open)
    }
}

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
