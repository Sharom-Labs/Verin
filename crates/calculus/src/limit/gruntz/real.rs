//! Reality and nonvanishing on a tail `y → +∞`, where the facts of the
//! positive symbol `y` don't show them: `log(log y)` is real once `y > 1`,
//! and `log(y) - 1` is nonzero once `y > e`.
//!
//! `ω = exp(G)` is a positive real only for a real `G`, and `log ω = G`
//! only then too (`log(exp(4ⅈ - y))` is `4ⅈ - 2πⅈ - y`), so the rewrite
//! asks here. A coefficient that is divided by is nonzero on a tail where
//! its own leading coefficient is, and in the end where a constant is: one
//! with a parameter in it becomes a condition of the answer.

use verin_kernel::{BuiltinFunction, Expr, Integer, NodeView};

use super::{DEPTH, Gruntz, Lead};
use crate::derivative::named::Named;
use crate::limit::conditions::{is_nonzero, symbol_in};
use crate::limit::outcome::{Outcome, Stop, attempt, is_real, soften};
use crate::series::branches::off_cut_value;
use crate::series::requirements::{nonzero_argument, not_zero};

/// The first index of the symbols standing for arguments.
const ARGUMENT_SYMBOLS: u32 = 260;

impl Gruntz<'_, '_> {
    /// Whether `e` is known to be real on a tail.
    pub(super) fn eventually_real(&mut self, e: Expr) -> Result<bool, Stop> {
        if is_real(self.ctx, e)? {
            return Ok(true);
        }
        if !self.mentions(e)? {
            return Ok(false);
        }
        if let Some(&known) = self.real.get(&e) {
            return Ok(known);
        }
        self.enter()?;
        let result = self.eventually_real_uncached(e);
        self.depth -= 1;
        let result = result?;
        self.real.insert(e, result);
        Ok(result)
    }

    fn eventually_real_uncached(&mut self, e: Expr) -> Result<bool, Stop> {
        let ctx = self.ctx;
        let (function, arguments) = match ctx.view(e)? {
            NodeView::Guarded { value, .. } => return self.eventually_real(value),
            NodeView::Call {
                function,
                arguments,
            } => (function, arguments),
            _ => return Ok(false),
        };
        let sum =
            function == BuiltinFunction::Add.id() || function == BuiltinFunction::Multiply.id();
        if let &[u] = arguments
            && let Some(head) = self.named.of(ctx, function)
            && let Some(real) = self.real_on_interval(head, u)?
        {
            return Ok(real);
        }
        // The call at symbols with the arguments' signs: its facts say
        // whether real arguments of these signs give a real value.
        let mut symbols = Vec::with_capacity(arguments.len());
        for (index, &argument) in arguments.iter().enumerate() {
            if !self.eventually_real(argument)? {
                return Ok(false);
            }
            if sum {
                continue;
            }
            symbols.push(if self.mentions(argument)? {
                let (set, offset) = match soften(self.sign(argument))? {
                    Some(1) => ("PositiveReals", 0),
                    Some(-1) => ("NegativeReals", 1),
                    _ => ("Reals", 2),
                };
                symbol_in(ctx, set, ARGUMENT_SYMBOLS + 3 * index as u32 + offset)?
            } else {
                argument
            });
        }
        if sum {
            return Ok(true);
        }
        Ok(match attempt(ctx.construct(function, &symbols))? {
            Some(call) => is_real(ctx, call)?,
            None => false,
        })
    }

    /// Whether `head(u)` is real because `u` stays in the interval where it
    /// is: `(-1, 1)`, or `(1, ∞)` for `arcosh`. `None` for other heads.
    fn real_on_interval(&mut self, head: Named, u: Expr) -> Result<Option<bool>, Stop> {
        let ctx = self.ctx;
        let one = ctx.integer(Integer::ONE)?;
        let minus_one = ctx.integer(Integer::from_i64(-1))?;
        let positive = match head {
            Named::Arcsin | Named::Arccos | Named::Artanh => {
                let negative = ctx.multiply(minus_one, u)?;
                vec![ctx.add(one, u)?, ctx.add(one, negative)?]
            }
            Named::Arcosh => vec![ctx.add(u, minus_one)?],
            _ => return Ok(None),
        };
        if !self.eventually_real(u)? {
            return Ok(Some(false));
        }
        for e in positive {
            if soften(self.sign(e))? != Some(1) {
                return Ok(Some(false));
            }
        }
        Ok(Some(true))
    }

    /// `g` as a real part and a constant added to it, if any:
    /// `exp(y + 4ⅈ) = exp(4ⅈ)·exp(y)`. Undecided when the part that varies
    /// is not known to be real.
    pub(super) fn real_exponent(&mut self, g: Expr) -> Result<(Expr, Option<Expr>), Stop> {
        if self.eventually_real(g)? {
            return Ok((g, None));
        }
        let ctx = self.ctx;
        let NodeView::Call {
            function,
            arguments,
        } = ctx.view(g)?
        else {
            return Err(Stop::Undecided);
        };
        if function != BuiltinFunction::Add.id() {
            return Err(Stop::Undecided);
        }
        let (mut varying, mut constant) = (Vec::new(), Vec::new());
        for &term in arguments {
            if self.mentions(term)? {
                varying.push(term);
            } else {
                constant.push(term);
            }
        }
        if constant.is_empty() || varying.is_empty() {
            return Err(Stop::Undecided);
        }
        let sum = |terms: &[Expr]| match terms {
            [single] => Ok(*single),
            _ => ctx.construct_builtin(BuiltinFunction::Add, terms),
        };
        let varying = sum(&varying)?;
        if !self.eventually_real(varying)? {
            return Err(Stop::Undecided);
        }
        Ok((varying, Some(sum(&constant)?)))
    }

    /// Requires `u ≠ 0` on a tail. A constant that is not known to be
    /// nonzero becomes a condition.
    pub(crate) fn eventually_nonzero(&mut self, u: Expr) -> Result<(), Stop> {
        let ctx = self.ctx;
        if !self.mentions(u)? {
            return match is_nonzero(ctx, u)? {
                Some(true) => Ok(()),
                Some(false) => Err(Stop::Undecided),
                None => {
                    self.condition(not_zero(ctx, u)?);
                    Ok(())
                }
            };
        }
        if ctx.facts(u)?.bits.contains(verin_kernel::FactBits::NONZERO)
            || self.nonzero_on_tail.contains(&u)
            || matches!(
                self.limits.get(&u),
                Some(Outcome::PositiveInfinity | Outcome::NegativeInfinity)
            )
        {
            return Ok(());
        }
        self.enter()?;
        let result = self.eventually_nonzero_uncached(u);
        self.depth -= 1;
        result?;
        self.nonzero_on_tail.insert(u);
        Ok(())
    }

    fn eventually_nonzero_uncached(&mut self, u: Expr) -> Result<(), Stop> {
        let ctx = self.ctx;
        if let NodeView::Guarded { value, conditions } = ctx.view(u)? {
            for &condition in conditions {
                self.accept(condition)?;
            }
            return self.eventually_nonzero(value);
        }
        if let NodeView::Call {
            function,
            arguments,
        } = ctx.view(u)?
        {
            let is = |b: BuiltinFunction| function == b.id();
            if is(BuiltinFunction::Exp) {
                return Ok(());
            }
            if is(BuiltinFunction::Log) {
                // `|log u| → ∞` where `|u| → ∞` or `u → 0`.
                match soften(self.limit(arguments[0]))? {
                    Some(
                        Outcome::PositiveInfinity
                        | Outcome::NegativeInfinity
                        | Outcome::ComplexInfinity(_),
                    ) => return Ok(()),
                    Some(Outcome::Value(c)) if matches!(ctx.view(c)?, NodeView::Integer(n) if n.is_zero()) =>
                    {
                        return Ok(());
                    }
                    _ => {}
                }
            }
            if is(BuiltinFunction::Multiply) {
                for &factor in arguments {
                    self.eventually_nonzero(factor)?;
                }
                return Ok(());
            }
            if is(BuiltinFunction::Sqrt)
                || (is(BuiltinFunction::Power)
                    && matches!(
                        ctx.view(arguments[1])?,
                        NodeView::Integer(_) | NodeView::Rational(_)
                    ))
            {
                return self.eventually_nonzero(arguments[0]);
            }
        }
        match self.lead(u)? {
            Lead::Vanishes => Err(Stop::Undecided),
            Lead::Term {
                coefficient,
                may_vanish,
                ..
            } => {
                if may_vanish && self.mrv(coefficient)?.may_vanish {
                    return match self.limit(coefficient)? {
                        Outcome::Value(c) if !self.mentions(c)? => self.eventually_nonzero(c),
                        Outcome::PositiveInfinity
                        | Outcome::NegativeInfinity
                        | Outcome::ComplexInfinity(_) => Ok(()),
                        _ => Err(Stop::Undecided),
                    };
                }
                self.eventually_nonzero(coefficient)
            }
        }
    }

    /// Requires a guard on a tail: `u ≠ 0` and `¬(w ∈ NonpositiveReals)`
    /// are read, and one that does not mention `y` can stay a condition.
    pub(super) fn accept(&mut self, guard: Expr) -> Result<(), Stop> {
        let ctx = self.ctx;
        if let Some(u) = nonzero_argument(ctx, guard)? {
            return self.eventually_nonzero(u);
        }
        if let Some(w) = off_cut_value(ctx, guard)? {
            match self.sign(w) {
                Ok(1) => return Ok(()),
                Ok(_) => return Err(Stop::Undecided),
                // An error of one method, or not decided.
                Err(stop) => {
                    soften::<i8>(Err(stop))?;
                }
            }
        }
        if self.mentions(guard)? {
            return Err(Stop::Undecided);
        }
        self.condition(guard);
        Ok(())
    }

    fn condition(&mut self, condition: Expr) {
        if !self.conditions.contains(&condition) {
            self.conditions.push(condition);
        }
    }

    /// One level deeper, within the bounds.
    fn enter(&mut self) -> Result<(), Stop> {
        self.ctx.check().map_err(verin_kernel::Error::from)?;
        if self.depth >= DEPTH {
            return Err(Stop::Undecided);
        }
        self.depth += 1;
        Ok(())
    }

    /// The sign of a leading coefficient. One that may be far smaller than
    /// its class allows (`sin(y)/y`) leads only when it tends to something
    /// nonzero (`1 + sin(y)/y`).
    pub(super) fn leading_sign(&mut self, coefficient: Expr, may_vanish: bool) -> Result<i8, Stop> {
        let sign = if may_vanish && self.mrv(coefficient)?.may_vanish {
            match self.limit(coefficient)? {
                Outcome::PositiveInfinity => 1,
                Outcome::NegativeInfinity => -1,
                Outcome::Value(c) if !self.mentions(c)? => {
                    crate::limit::outcome::constant_sign(self.ctx, c)?
                }
                _ => 0,
            }
        } else {
            self.sign(coefficient)?
        };
        if sign == 0 {
            // Zero in disguise: the term is not the leading one.
            return Err(Stop::Undecided);
        }
        Ok(sign)
    }

    /// The limit of `c·ω^e`, `e < 0`: `±∞` where the direction of `c`
    /// tends to `±1`, and `complex_infinity` where only the modulus is
    /// known to diverge (`exp(4ⅈ)·ω⁻¹`).
    pub(super) fn diverging(
        &mut self,
        coefficient: Expr,
        may_vanish: bool,
    ) -> Result<Outcome, Stop> {
        let stop = match self.leading_sign(coefficient, may_vanish) {
            Ok(sign) => return Ok(Outcome::infinite(sign)),
            Err(stop) => stop,
        };
        soften::<i8>(Err(stop))?;
        if let Some(Outcome::Value(c)) = soften(self.limit(coefficient))?
            && !self.mentions(c)?
            && !is_real(self.ctx, c)?
            && is_nonzero(self.ctx, c)? == Some(true)
        {
            return Ok(Outcome::ComplexInfinity(Some(c)));
        }
        Err(Stop::Undecided)
    }
}
