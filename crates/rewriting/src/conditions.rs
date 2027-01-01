//! Deciding a rule's `where=` condition once its placeholders are bound.
//!
//! A rule fires only when its condition is proved: `Unknown` never fires.
//! When an `always` operation is registered (the conditions area), it
//! decides. Otherwise this file decides from build-time facts alone, using
//! sufficient conditions only, so `True` is always a proof.
//!
//! Either way, `True` means true wherever the condition is defined:
//! `1/x = 1/x` is true, yet says nothing at 0. Before a rule fires,
//! [`has_domain_of`] tells whether nothing is claimed there.

use verin_kernel::{
    BuiltinFunction, Ctx, Error, ErrorKind, Expr, FactBits, Integer, NodeView, Truth, Value,
};

use crate::matching::pattern::{DomainTest, domain_test};

pub fn decide(ctx: &Ctx<'_>, condition: Expr) -> Result<Truth, Error> {
    // A rule cannot discard the domain on which a guarded predicate
    // was asked. The old facts-only path declined these as well.
    if matches!(ctx.view(condition)?, NodeView::Guarded { .. }) {
        return Ok(Truth::Unknown);
    }
    if let Some(always) = ctx.operation("always") {
        return match ctx.call(always, &[Value::Expr(condition)])? {
            Value::Truth(truth) => Ok(truth),
            Value::Bool(true) => Ok(Truth::True),
            Value::Bool(false) => Ok(Truth::False),
            _ => Ok(Truth::Unknown),
        };
    }
    from_facts(ctx, condition)
}

/// Whether `condition` is defined wherever all of `others` are.
pub fn has_domain_of(ctx: &Ctx<'_>, condition: Expr, others: &[Expr]) -> Result<bool, Error> {
    if verin_core_functions::condition_is_total(ctx, condition)? {
        return Ok(true);
    }
    use BuiltinFunction as F;
    let mut values = Vec::new();
    let mut pending = vec![condition];
    while let Some(part) = pending.pop() {
        ctx.check()?;
        let NodeView::Call {
            function,
            arguments,
        } = ctx.view(part)?
        else {
            return Ok(false);
        };
        let is_any = |builtins: &[F]| builtins.iter().any(|builtin| function == builtin.id());
        if is_any(&[F::And, F::Or, F::Implies, F::Not]) {
            pending.extend_from_slice(arguments);
        } else if is_any(&[
            F::Equal,
            F::NotEqual,
            F::Greater,
            F::GreaterOrEqual,
            F::Less,
            F::LessOrEqual,
            F::Element,
        ]) {
            values.extend_from_slice(arguments);
        } else if !is_any(&[F::True, F::False]) {
            return Ok(false);
        }
    }
    verin_core_functions::defined_with(ctx, &values, others)
}

/// What the facts say about a condition, and where.
///
/// `1/a ≠ 0` is true at every `a` where it has a value, and has none at
/// `a = 0`. Whoever replaces such a condition by `True` loses `a ≠ 0`, so
/// this isn't a [`Truth`]: a caller has to choose between [`proved`],
/// which is false here, and [`where_defined`], which wants a reason.
///
/// [`proved`]: Decision::proved
/// [`where_defined`]: Decision::where_defined
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[must_use]
pub enum Decision {
    /// The condition has this value at every point.
    Everywhere(bool),
    /// It has this value wherever it has one, and may have none.
    WhereDefined(bool),
    Unknown,
}

impl Decision {
    /// True at every point, so that the condition can be dropped.
    pub fn proved(self) -> bool {
        self == Decision::Everywhere(true)
    }

    /// True nowhere. A method that needs the condition can't be used; this
    /// says nothing about where the negation is defined.
    pub fn refuted(self) -> bool {
        matches!(
            self,
            Decision::Everywhere(false) | Decision::WhereDefined(false)
        )
    }

    /// The answer at every point; `Unknown` where the condition may have no
    /// value.
    pub fn everywhere(self) -> Truth {
        match self {
            Decision::Everywhere(true) => Truth::True,
            Decision::Everywhere(false) => Truth::False,
            Decision::WhereDefined(_) | Decision::Unknown => Truth::Unknown,
        }
    }

    /// The answer at the points where the condition has a value. Right only
    /// if the other points are excluded by something else: `reason` says
    /// what.
    pub fn where_defined(self, reason: &'static str) -> Truth {
        debug_assert!(!reason.is_empty(), "say what excludes the other points");
        match self {
            Decision::Everywhere(value) | Decision::WhereDefined(value) => {
                if value {
                    Truth::True
                } else {
                    Truth::False
                }
            }
            Decision::Unknown => Truth::Unknown,
        }
    }
}

/// Decides `condition` from facts alone, uniformly on its parameters:
/// "false" means impossible, not only that a counterexample exists.
pub fn decide_condition(ctx: &Ctx<'_>, condition: Expr) -> Result<Decision, Error> {
    let value = match from_facts(ctx, condition)? {
        Truth::True => true,
        Truth::False => false,
        Truth::Unknown | Truth::UnknownWith(_) => return Ok(Decision::Unknown),
    };
    Ok(
        if verin_core_functions::condition_is_total(ctx, condition)? {
            Decision::Everywhere(value)
        } else {
            Decision::WhereDefined(value)
        },
    )
}

/// Decides from facts where the condition is defined.
fn from_facts(ctx: &Ctx<'_>, condition: Expr) -> Result<Truth, Error> {
    use BuiltinFunction as F;
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(condition)?
    else {
        return Ok(Truth::Unknown);
    };
    let is = |builtin: BuiltinFunction| function == builtin.id();
    if is(F::True) {
        return Ok(Truth::True);
    }
    if is(F::False) {
        return Ok(Truth::False);
    }
    if is(F::And) {
        let mut result = Truth::True;
        for &part in arguments {
            match from_facts(ctx, part)? {
                Truth::False => return Ok(Truth::False),
                Truth::Unknown | Truth::UnknownWith(_) => result = Truth::Unknown,
                Truth::True => {}
            }
        }
        return Ok(result);
    }
    if is(F::Or) {
        let mut result = Truth::False;
        for &part in arguments {
            match from_facts(ctx, part)? {
                Truth::True => return Ok(Truth::True),
                Truth::Unknown | Truth::UnknownWith(_) => result = Truth::Unknown,
                Truth::False => {}
            }
        }
        return Ok(result);
    }
    match (arguments, function) {
        (&[part], _) if is(F::Not) => Ok(negate(from_facts(ctx, part)?)),
        (&[left, right], _) if is(F::Implies) => {
            match (from_facts(ctx, left)?, from_facts(ctx, right)?) {
                (Truth::False, _) | (_, Truth::True) => Ok(Truth::True),
                (Truth::True, Truth::False) => Ok(Truth::False),
                _ => Ok(Truth::Unknown),
            }
        }
        (&[left, right], _) if is(F::Equal) => equal(ctx, left, right),
        (&[left, right], _) if is(F::NotEqual) => Ok(negate(equal(ctx, left, right)?)),
        (&[left, right], _) if is(F::Greater) => order(ctx, left, right, Order::Greater),
        (&[left, right], _) if is(F::GreaterOrEqual) => {
            order(ctx, left, right, Order::GreaterOrEqual)
        }
        (&[left, right], _) if is(F::Less) => order(ctx, right, left, Order::Greater),
        (&[left, right], _) if is(F::LessOrEqual) => order(ctx, right, left, Order::GreaterOrEqual),
        (&[element, set], _) if is(F::Element) => match domain_test(ctx, set)? {
            DomainTest::Custom(_) | DomainTest::Any => {
                Ok(if ctx.facts(element)?.domain.custom == Some(set) {
                    Truth::True
                } else {
                    Truth::Unknown
                })
            }
            test => Ok(if test.admits(ctx, element)? {
                Truth::True
            } else {
                Truth::Unknown
            }),
        },
        _ => Ok(Truth::Unknown),
    }
}

fn negate(truth: Truth) -> Truth {
    match truth {
        Truth::True => Truth::False,
        Truth::False => Truth::True,
        Truth::Unknown | Truth::UnknownWith(_) => Truth::Unknown,
    }
}

/// The facts of `left - right`, built through construction (numbers fold
/// exactly); `None` where the difference is undefined.
fn difference(ctx: &Ctx<'_>, left: Expr, right: Expr) -> Result<Option<u32>, Error> {
    let minus_one = ctx.integer(Integer::from_i64(-1))?;
    let built = ctx
        .multiply(minus_one, right)
        .and_then(|negated| ctx.add(left, negated));
    match built {
        Ok(difference) => Ok(Some(ctx.facts(difference)?.bits.0)),
        Err(Error {
            kind: ErrorKind::Undefined { .. },
            ..
        }) => Ok(None),
        Err(error) => Err(error),
    }
}

fn equal(ctx: &Ctx<'_>, left: Expr, right: Expr) -> Result<Truth, Error> {
    if left == right {
        return Ok(Truth::True);
    }
    let Some(bits) = difference(ctx, left, right)? else {
        return Ok(Truth::Unknown);
    };
    let bits = FactBits(bits);
    Ok(if bits.contains(FactBits::ZERO) {
        Truth::True
    } else if bits.contains(FactBits::NONZERO | FactBits::POSITIVE | FactBits::NEGATIVE) {
        Truth::False
    } else {
        Truth::Unknown
    })
}

#[derive(Clone, Copy)]
enum Order {
    Greater,
    GreaterOrEqual,
}

/// `left > right` or `left >= right`, from the sign of the difference.
fn order(ctx: &Ctx<'_>, left: Expr, right: Expr, order: Order) -> Result<Truth, Error> {
    let Some(bits) = difference(ctx, left, right)? else {
        return Ok(Truth::Unknown);
    };
    let positive = bits & FactBits::POSITIVE != 0;
    let nonnegative = bits & (FactBits::POSITIVE | FactBits::NONNEGATIVE | FactBits::ZERO) != 0;
    let negative = bits & FactBits::NEGATIVE != 0;
    let nonpositive = bits & (FactBits::NEGATIVE | FactBits::NONPOSITIVE | FactBits::ZERO) != 0;
    Ok(match order {
        Order::Greater if positive => Truth::True,
        Order::Greater if nonpositive => Truth::False,
        Order::GreaterOrEqual if nonnegative => Truth::True,
        Order::GreaterOrEqual if negative => Truth::False,
        _ => Truth::Unknown,
    })
}
