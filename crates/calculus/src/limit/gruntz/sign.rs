//! The eventual sign of an exp-log function as `y → +∞`: `1`, `-1`, or `0`
//! (identically zero). Products multiply signs; `exp` of a real argument,
//! `y`, and positive bases to real powers are positive; `log(u)` of an
//! eventually positive `u` has the sign of `u - 1`; anything else has the sign of its leading coefficient
//! in the most rapidly varying scale.

use verin_kernel::{BuiltinFunction, Expr, Integer, NodeView};

use super::{Gruntz, Lead};
use crate::limit::outcome::{Outcome, Stop, constant_sign, is_real};

impl Gruntz<'_, '_> {
    pub(crate) fn sign(&mut self, e: Expr) -> Result<i8, Stop> {
        if !self.mentions(e)? {
            return constant_sign(self.ctx, e);
        }
        if e == self.y {
            return Ok(1);
        }
        // The most rapidly varying set contains exponentials only after
        // their exponents have already been shown to diverge. Their
        // cached limits determine those signs without expanding again.
        match self.limits.get(&e) {
            Some(Outcome::PositiveInfinity) => return Ok(1),
            Some(Outcome::NegativeInfinity) => return Ok(-1),
            _ => {}
        }
        let ctx = self.ctx;
        if let NodeView::Guarded { value, conditions } = ctx.view(e)? {
            for &condition in conditions {
                if !crate::limit::operation::is_nonzero_guard(ctx, condition)? {
                    return Err(Stop::Undecided);
                }
            }
            return self.sign(value);
        }
        if let NodeView::Call {
            function,
            arguments,
        } = ctx.view(e)?
        {
            let is = |builtin: BuiltinFunction| function == builtin.id();
            if is(BuiltinFunction::Multiply) {
                let mut sign = 1;
                for &factor in arguments {
                    sign *= self.sign(factor)?;
                    if sign == 0 {
                        return Ok(0);
                    }
                }
                return Ok(sign);
            }
            if is(BuiltinFunction::Exp) && is_real(ctx, arguments[0])? {
                return Ok(1);
            }
            if is(BuiltinFunction::Sqrt) && self.sign(arguments[0])? == 1 {
                return Ok(1);
            }
            if is(BuiltinFunction::Power) {
                let (base, exponent) = (arguments[0], arguments[1]);
                if let NodeView::Integer(n) = ctx.view(exponent)? {
                    let even = n.to_i64().is_some_and(|v| v % 2 == 0);
                    let base_sign = self.sign(base)?;
                    return Ok(if base_sign == 0 {
                        0
                    } else if even {
                        1
                    } else {
                        base_sign
                    });
                }
                if is_real(ctx, exponent)? && self.sign(base)? == 1 {
                    return Ok(1);
                }
            }
            // log(u) of a negative u is not real: its leading term decides.
            if is(BuiltinFunction::Log) && self.sign(arguments[0])? == 1 {
                let minus_one = ctx.integer(Integer::from_i64(-1))?;
                let shifted = ctx.add(arguments[0], minus_one)?;
                return self.sign(shifted);
            }
        }
        match self.lead(e)? {
            Lead::Term {
                coefficient,
                may_vanish,
                ..
            } => {
                if may_vanish && self.mrv(coefficient)?.may_vanish {
                    return Err(Stop::Undecided);
                }
                let sign = self.sign(coefficient)?;
                if sign == 0 {
                    // A coefficient zero in disguise: the term is not the
                    // leading one.
                    return Err(Stop::Undecided);
                }
                Ok(sign)
            }
            Lead::Vanishes => Err(Stop::Undecided),
        }
    }
}
