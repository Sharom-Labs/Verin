//! Deciding conditions at a point, from exact values or boxes. Boxes
//! decide `≠` (disjoint), order (separated real balls), and membership
//! where every point of the box agrees; otherwise the truth is unknown.

use std::cmp::Ordering;

use verin_kernel::{BuiltinFunction, Error, Expr, FactBits, NodeView, StandardDomain, Truth};

use super::boxes::ComplexBox;
use super::compare::{Agreement, agreement, order, sign};
use super::evaluate::{Evaluation, Evaluator};
use super::gaussian::Gaussian;

fn decided(holds: bool) -> Truth {
    if holds { Truth::True } else { Truth::False }
}

impl Evaluator<'_, '_> {
    /// Whether every condition holds.
    pub(crate) fn all(&mut self, conditions: &[Expr]) -> Result<Truth, Error> {
        let mut result = Truth::True;
        for &condition in conditions {
            match self.truth(condition)? {
                Truth::False => return Ok(Truth::False),
                Truth::Unknown | Truth::UnknownWith(_) => result = Truth::Unknown,
                Truth::True => {}
            }
        }
        Ok(result)
    }

    /// Decides a condition at this point. A comparison with an undefined
    /// side is false: it is not a statement about any value.
    pub(crate) fn truth(&mut self, condition: Expr) -> Result<Truth, Error> {
        let Some(known) = self.closed_guards else {
            return self.truth_uncached(condition);
        };
        if let Some(value) = known.borrow().get(&condition).copied() {
            return Ok(decided(value));
        }
        let result = self.truth_uncached(condition)?;
        match result {
            Truth::True | Truth::False => {
                known.borrow_mut().insert(condition, result == Truth::True);
            }
            Truth::Unknown | Truth::UnknownWith(_) => {}
        }
        Ok(result)
    }

    fn truth_uncached(&mut self, condition: Expr) -> Result<Truth, Error> {
        if self.closed_exact {
            return Ok(match super::closed::guard(self.ctx, condition)? {
                crate::core::closed::Exact::Boolean(b) => decided(b),
                _ => {
                    self.note_needed_boxes();
                    Truth::Unknown
                }
            });
        }
        let (function, arguments) = match self.ctx.view(condition)? {
            NodeView::Call {
                function,
                arguments,
            } => (function, arguments),
            NodeView::Guarded { value, conditions } => {
                return Ok(match self.all(conditions)? {
                    Truth::True => self.truth(value)?,
                    other => other,
                });
            }
            _ => return Ok(Truth::Unknown),
        };
        let is = |b: BuiltinFunction| function == b.id();
        if is(BuiltinFunction::True) {
            return Ok(Truth::True);
        }
        if is(BuiltinFunction::False) {
            return Ok(Truth::False);
        }
        if is(BuiltinFunction::And) {
            return self.all(arguments);
        }
        if is(BuiltinFunction::Or) {
            let mut result = Truth::False;
            for &argument in arguments {
                match self.truth(argument)? {
                    Truth::True => return Ok(Truth::True),
                    Truth::Unknown | Truth::UnknownWith(_) => result = Truth::Unknown,
                    Truth::False => {}
                }
            }
            return Ok(result);
        }
        if is(BuiltinFunction::Not) && arguments.len() == 1 {
            return Ok(match self.truth(arguments[0])? {
                Truth::True => Truth::False,
                Truth::False => Truth::True,
                Truth::Unknown | Truth::UnknownWith(_) => Truth::Unknown,
            });
        }
        if is(BuiltinFunction::Implies) && arguments.len() == 2 {
            return Ok(match self.truth(arguments[0])? {
                Truth::False => Truth::True,
                Truth::True => self.truth(arguments[1])?,
                Truth::Unknown | Truth::UnknownWith(_) => match self.truth(arguments[1])? {
                    Truth::True => Truth::True,
                    _ => Truth::Unknown,
                },
            });
        }
        if arguments.len() != 2 {
            return Ok(Truth::Unknown);
        }
        if is(BuiltinFunction::Element) {
            return self.element(arguments[0], arguments[1]);
        }
        let (left, right) = (self.value(arguments[0])?, self.value(arguments[1])?);
        if left == Evaluation::Undefined || right == Evaluation::Undefined {
            return Ok(Truth::False);
        }
        if !left.is_value() || !right.is_value() {
            self.guard_needs_bits |=
                left == Evaluation::Undecided || right == Evaluation::Undecided;
            return Ok(Truth::Unknown);
        }
        let (precision, run) = (self.precision(), self.ctx.run());
        if is(BuiltinFunction::Equal) || is(BuiltinFunction::NotEqual) {
            let equal = match agreement(&left, &right, precision, run)? {
                Agreement::Equal => true,
                Agreement::Different => false,
                Agreement::Consistent | Agreement::Undecided => {
                    self.guard_needs_bits = true;
                    return Ok(Truth::Unknown);
                }
            };
            return Ok(decided(equal == is(BuiltinFunction::Equal)));
        }
        // Order compares real values only.
        let Some(ordering) = order(&left, &right, precision, run)? else {
            let approximate_real = |value: &Evaluation| matches!(value, Evaluation::Approximate(box_) if box_.is_real());
            self.guard_needs_bits |= approximate_real(&left) || approximate_real(&right);
            return Ok(Truth::Unknown);
        };
        Ok(if is(BuiltinFunction::Less) {
            decided(ordering.is_lt())
        } else if is(BuiltinFunction::LessOrEqual) {
            decided(ordering.is_le())
        } else if is(BuiltinFunction::Greater) {
            decided(ordering.is_gt())
        } else if is(BuiltinFunction::GreaterOrEqual) {
            decided(ordering.is_ge())
        } else {
            Truth::Unknown
        })
    }

    /// Only the standard number sets are characterized by member facts.
    /// Other sets can impose constraints not represented by those facts.
    fn element(&mut self, member: Expr, set: Expr) -> Result<Truth, Error> {
        let NodeView::Call {
            function,
            arguments,
        } = self.ctx.view(set)?
        else {
            return Ok(Truth::Unknown);
        };
        if Some(function) == self.ctx.registry().function("Interval")
            && let Ok(interval) = <[Expr; 4]>::try_from(arguments)
        {
            let member = self.value(member)?;
            return self.within(&member, interval);
        }
        let Some(descriptor) = self.ctx.registry().function_descriptor(function) else {
            return Ok(Truth::Unknown);
        };
        if !arguments.is_empty()
            || !descriptor.decorations.is_empty()
            || !matches!(
                descriptor.name.as_str(),
                "Naturals"
                    | "Integers"
                    | "Rationals"
                    | "Reals"
                    | "Complexes"
                    | "PositiveReals"
                    | "NegativeReals"
                    | "NonpositiveReals"
                    | "NonnegativeReals"
            )
        {
            return Ok(Truth::Unknown);
        }
        let value = self.value(member)?;
        let Some(facts) = self.ctx.domain_facts(set)? else {
            return Ok(Truth::Unknown);
        };
        if facts.domain.custom.is_some() || facts.domain.shape.is_some() {
            return Ok(Truth::Unknown);
        }
        let holds = match &value {
            Evaluation::Value(value) => satisfies(value, facts.domain.standard, facts.bits),
            Evaluation::Approximate(value) => {
                box_satisfies(value, facts.domain.standard, facts.bits)
            }
            _ => None,
        };
        Ok(match holds {
            Some(holds) => decided(holds),
            None => Truth::Unknown,
        })
    }

    /// Whether a value lies in `Interval(lo, hi, left_open, right_open)`,
    /// given by its arguments.
    pub(crate) fn within(
        &mut self,
        member: &Evaluation,
        [lo, hi, left_open, right_open]: [Expr; 4],
    ) -> Result<Truth, Error> {
        let lower = self.interval_end(member, lo, left_open, Ordering::Less)?;
        let upper = self.interval_end(member, hi, right_open, Ordering::Greater)?;
        Ok(match (lower, upper) {
            (Truth::False, _) | (_, Truth::False) => Truth::False,
            (Truth::True, Truth::True) => Truth::True,
            _ => Truth::Unknown,
        })
    }

    fn interval_end(
        &mut self,
        member: &Evaluation,
        endpoint: Expr,
        open: Expr,
        outside: Ordering,
    ) -> Result<Truth, Error> {
        // Values are finite, so an infinite end excludes no real one.
        let real = match member {
            Evaluation::Value(value) => value.is_real(),
            Evaluation::Approximate(value) => value.is_real(),
            _ => false,
        };
        let infinite = if outside == Ordering::Less {
            BuiltinFunction::NegativeInfinity
        } else {
            BuiltinFunction::Infinity
        };
        if real
            && matches!(self.ctx.view(endpoint)?, NodeView::Call { function, arguments: [] }
                if function == infinite.id())
        {
            return Ok(Truth::True);
        }
        let endpoint = self.value(endpoint)?;
        if matches!(member, Evaluation::Undefined) || endpoint == Evaluation::Undefined {
            return Ok(Truth::False);
        }
        let Some(side) = order(member, &endpoint, self.precision(), self.ctx.run())? else {
            self.note_needed_boxes();
            return Ok(Truth::Unknown);
        };
        if side == Ordering::Equal {
            return Ok(match self.truth(open)? {
                Truth::True => Truth::False,
                Truth::False => Truth::True,
                _ => Truth::Unknown,
            });
        }
        Ok(decided(side != outside))
    }
}

/// Whether `value` belongs to the standard domain and has the sign facts;
/// `None` for domains this checker does not decide.
pub(crate) fn satisfies(value: &Gaussian, domain: StandardDomain, bits: FactBits) -> Option<bool> {
    let real = value.is_real();
    let sign = value.real.signum();
    let mut holds = if domain.contains(StandardDomain::NATURALS) {
        real && value.real.is_integer() && sign >= 0
    } else if domain.contains(StandardDomain::INTEGERS) {
        real && value.real.is_integer()
    } else if domain.contains(StandardDomain::RATIONALS) || domain.contains(StandardDomain::REALS) {
        real
    } else if domain.contains(StandardDomain::COMPLEXES) {
        true
    } else if domain.contains(StandardDomain::EXTENDED_REALS) {
        // A finite member of the extended reals.
        real
    } else {
        return None;
    };
    let needs_real =
        FactBits::POSITIVE | FactBits::NEGATIVE | FactBits::NONNEGATIVE | FactBits::NONPOSITIVE;
    if bits.0 & needs_real != 0 {
        holds &= real;
    }
    for (flag, allowed) in [
        (FactBits::POSITIVE, sign > 0),
        (FactBits::NEGATIVE, sign < 0),
        (FactBits::ZERO, value.is_zero()),
        (FactBits::NONZERO, !value.is_zero()),
        (FactBits::NONNEGATIVE, sign >= 0),
        (FactBits::NONPOSITIVE, sign <= 0),
    ] {
        if bits.contains(flag) {
            holds &= allowed;
        }
    }
    Some(holds)
}

/// Three-valued conjunction: false wins, then unknown.
fn and(left: Option<bool>, right: Option<bool>) -> Option<bool> {
    match (left, right) {
        (Some(false), _) | (_, Some(false)) => Some(false),
        (Some(true), Some(true)) => Some(true),
        _ => None,
    }
}

/// [`satisfies`] for a box: decided only when every point of the box
/// agrees. Rationality and integrality are never decided from a box.
fn box_satisfies(value: &ComplexBox, domain: StandardDomain, bits: FactBits) -> Option<bool> {
    let real = if value.is_real() {
        Some(true)
    } else if value.imaginary.contains_zero() {
        None
    } else {
        Some(false)
    };
    let mut holds = if domain.contains(StandardDomain::NATURALS)
        || domain.contains(StandardDomain::INTEGERS)
        || domain.contains(StandardDomain::RATIONALS)
    {
        and(real, None)
    } else if domain.contains(StandardDomain::REALS) {
        real
    } else if domain.contains(StandardDomain::COMPLEXES) {
        Some(true)
    } else {
        return None;
    };
    let needs_real =
        FactBits::POSITIVE | FactBits::NEGATIVE | FactBits::NONNEGATIVE | FactBits::NONPOSITIVE;
    if bits.0 & needs_real != 0 {
        holds = and(holds, real);
    }
    let sign = sign(&value.real);
    let has = |allowed: fn(Ordering) -> bool| sign.map(allowed);
    let zero = if value.is_zero() {
        Some(true)
    } else if value.contains_zero() {
        None
    } else {
        Some(false)
    };
    for (flag, allowed) in [
        (FactBits::POSITIVE, has(Ordering::is_gt)),
        (FactBits::NEGATIVE, has(Ordering::is_lt)),
        (FactBits::ZERO, zero),
        (FactBits::NONZERO, zero.map(|zero| !zero)),
        (FactBits::NONNEGATIVE, has(Ordering::is_ge)),
        (FactBits::NONPOSITIVE, has(Ordering::is_le)),
    ] {
        if bits.contains(flag) {
            holds = and(holds, allowed);
        }
    }
    holds
}
