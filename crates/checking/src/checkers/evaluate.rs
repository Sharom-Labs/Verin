//! Exact evaluation of expressions and conditions at a point, in complex
//! rationals.

use std::collections::HashMap;

use cedar_arithmetic::Rational;
use cedar_kernel::{
    BuiltinFunction, Ctx, Error, Expr, FactBits, NodeView, StandardDomain, SymbolId, Truth,
};

use super::gaussian::{Gaussian, PowerResult};

/// The value of an expression at a point.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Evaluation {
    Value(Gaussian),
    /// The expression is not defined at this point.
    Undefined,
    /// Not exactly evaluable here (an irrational power, an unknown function).
    Unknown,
}

/// Evaluates expressions at one point, remembering shared subexpressions.
pub(crate) struct Evaluator<'c, 'w> {
    ctx: &'c Ctx<'w>,
    point: &'c HashMap<SymbolId, Gaussian>,
    memory: HashMap<Expr, Evaluation>,
}

impl<'c, 'w> Evaluator<'c, 'w> {
    pub(crate) fn new(ctx: &'c Ctx<'w>, point: &'c HashMap<SymbolId, Gaussian>) -> Self {
        Evaluator {
            ctx,
            point,
            memory: HashMap::new(),
        }
    }

    pub(crate) fn value(&mut self, e: Expr) -> Result<Evaluation, Error> {
        if let Some(known) = self.memory.get(&e) {
            return Ok(known.clone());
        }
        self.ctx.check()?;
        let result = self.compute(e)?;
        self.memory.insert(e, result.clone());
        Ok(result)
    }

    /// The value of `function(arguments)` without building the call.
    pub(crate) fn call(
        &mut self,
        function: cedar_kernel::FunctionId,
        arguments: &[Expr],
    ) -> Result<Evaluation, Error> {
        let run = self.ctx.run();
        let mut values = Vec::with_capacity(arguments.len());
        for &argument in arguments {
            match self.value(argument)? {
                Evaluation::Value(value) => values.push(value),
                other => return Ok(other),
            }
        }
        let builtin = |b: BuiltinFunction| function == b.id();
        if builtin(BuiltinFunction::Add) {
            let mut sum = Gaussian::from_i64(0);
            for value in &values {
                sum = sum.add(value, run)?;
            }
            Ok(Evaluation::Value(sum))
        } else if builtin(BuiltinFunction::Multiply) {
            let mut product = Gaussian::from_i64(1);
            for value in &values {
                product = product.multiply(value, run)?;
            }
            Ok(Evaluation::Value(product))
        } else if builtin(BuiltinFunction::Power) && values.len() == 2 {
            Ok(match values[0].power(&values[1], run)? {
                PowerResult::Value(value) => Evaluation::Value(value),
                PowerResult::Undefined => Evaluation::Undefined,
                PowerResult::NotExact => Evaluation::Unknown,
            })
        } else {
            Ok(Evaluation::Unknown)
        }
    }

    fn compute(&mut self, e: Expr) -> Result<Evaluation, Error> {
        Ok(match self.ctx.view(e)? {
            NodeView::Integer(value) => {
                Evaluation::Value(Gaussian::real(Rational::from_integer(value.clone())))
            }
            NodeView::Rational(value) => Evaluation::Value(Gaussian::real(value.clone())),
            NodeView::Symbol(id) => match self.point.get(&id) {
                Some(value) => Evaluation::Value(value.clone()),
                None => Evaluation::Unknown,
            },
            NodeView::Call {
                function,
                arguments,
            } => self.call(function, arguments)?,
            NodeView::Guarded { value, conditions } => match self.all(conditions)? {
                Truth::True => self.value(value)?,
                Truth::False => Evaluation::Undefined,
                Truth::Unknown => Evaluation::Unknown,
            },
            _ => Evaluation::Unknown,
        })
    }

    /// Whether every condition holds.
    pub(crate) fn all(&mut self, conditions: &[Expr]) -> Result<Truth, Error> {
        let mut result = Truth::True;
        for &condition in conditions {
            match self.truth(condition)? {
                Truth::False => return Ok(Truth::False),
                Truth::Unknown => result = Truth::Unknown,
                Truth::True => {}
            }
        }
        Ok(result)
    }

    /// Decides a condition at this point. A comparison with an undefined
    /// side is false: it is not a statement about any value.
    pub(crate) fn truth(&mut self, condition: Expr) -> Result<Truth, Error> {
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
                    Truth::Unknown => result = Truth::Unknown,
                    Truth::False => {}
                }
            }
            return Ok(result);
        }
        if is(BuiltinFunction::Not) && arguments.len() == 1 {
            return Ok(match self.truth(arguments[0])? {
                Truth::True => Truth::False,
                Truth::False => Truth::True,
                Truth::Unknown => Truth::Unknown,
            });
        }
        if is(BuiltinFunction::Implies) && arguments.len() == 2 {
            return Ok(match self.truth(arguments[0])? {
                Truth::False => Truth::True,
                Truth::True => self.truth(arguments[1])?,
                Truth::Unknown => match self.truth(arguments[1])? {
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
        let (left, right) = match (self.value(arguments[0])?, self.value(arguments[1])?) {
            (Evaluation::Value(left), Evaluation::Value(right)) => (left, right),
            (Evaluation::Undefined, _) | (_, Evaluation::Undefined) => return Ok(Truth::False),
            _ => return Ok(Truth::Unknown),
        };
        let decided = |holds: bool| if holds { Truth::True } else { Truth::False };
        if is(BuiltinFunction::Equal) {
            return Ok(decided(left == right));
        }
        if is(BuiltinFunction::NotEqual) {
            return Ok(decided(left != right));
        }
        // Order compares real values only.
        if !left.is_real() || !right.is_real() {
            return Ok(Truth::Unknown);
        }
        let order = left.real.cmp(&right.real);
        Ok(if is(BuiltinFunction::Less) {
            decided(order.is_lt())
        } else if is(BuiltinFunction::LessOrEqual) {
            decided(order.is_le())
        } else if is(BuiltinFunction::Greater) {
            decided(order.is_gt())
        } else if is(BuiltinFunction::GreaterOrEqual) {
            decided(order.is_ge())
        } else {
            Truth::Unknown
        })
    }

    /// Membership in a set whose members' facts the sets crate knows.
    fn element(&mut self, member: Expr, set: Expr) -> Result<Truth, Error> {
        let Evaluation::Value(value) = self.value(member)? else {
            return Ok(Truth::Unknown);
        };
        let Some(facts) = self.ctx.domain_facts(set)? else {
            return Ok(Truth::Unknown);
        };
        if facts.domain.custom.is_some() || facts.domain.shape.is_some() {
            return Ok(Truth::Unknown);
        }
        Ok(match satisfies(&value, facts.domain.standard, facts.bits) {
            Some(true) => Truth::True,
            Some(false) => Truth::False,
            None => Truth::Unknown,
        })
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
