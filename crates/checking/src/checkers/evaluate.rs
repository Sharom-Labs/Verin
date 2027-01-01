//! Evaluation of expressions at a point: exactly in complex rationals where
//! possible, and as guaranteed complex boxes where not (calls of functions
//! with an enclosure, irrational powers). Conditions are in `truth`.

use std::cell::RefCell;
use std::rc::Rc;

use verin_arithmetic::{Integer, Rational};
use verin_kernel::{
    BuiltinFunction, Ctx, Error, Expr, FunctionId, IdMap, NodeView, PropertyKey, SymbolId, Truth,
};

use super::boxes::ComplexBox;
use super::compare::boxed;
use super::enclosures::{Enclosures, classify};
use super::gaussian::{Gaussian, PowerResult};
use super::undefined::{Sampled, Term, sample};

mod grouped;
mod partials;

/// A product of one enclosure and any number of exact signed binary
/// powers on the real and imaginary axes is a scaling and a quarter-turn.
/// Combine those factors before touching the enclosure: `i*x/2` need not
/// multiply two rounded rectangles merely to move their axes.
fn exact_axis_product(values: &[Evaluation]) -> Option<ComplexBox> {
    let mut found = None;
    let mut shift = 0i64;
    let mut turns = 0u8;
    for value in values {
        match value {
            Evaluation::Approximate(boxed) if found.is_none() => found = Some(boxed),
            Evaluation::Value(exact) => {
                let (part, axis) = if exact.is_real() {
                    (&exact.real, 0)
                } else if exact.real.is_zero() {
                    (&exact.imaginary, 1)
                } else {
                    return None;
                };
                let n = part.numerator().to_i64()?;
                let d = part.denominator().to_i64()? as u64;
                if !n.unsigned_abs().is_power_of_two() || !d.is_power_of_two() {
                    return None;
                }
                let exponent = i64::from(n.trailing_zeros()) - i64::from(d.trailing_zeros());
                shift = shift.checked_add(exponent)?;
                turns = (turns + axis + if n < 0 { 2 } else { 0 }) & 3;
            }
            _ => return None,
        }
    }
    found?.scale_binary(shift, turns)
}

/// The value of an expression at a point.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Evaluation {
    /// The exact value.
    Value(Gaussian),
    /// A box guaranteed to hold the value (which is defined).
    Approximate(ComplexBox),
    /// The expression is not defined at this point.
    Undefined,
    /// The boxes were too wide to decide (definedness or the value); more
    /// precision may decide.
    Undecided,
    /// Not evaluable here (an unknown function, a huge exponent).
    Unknown,
}

impl Evaluation {
    pub(crate) fn is_value(&self) -> bool {
        matches!(self, Evaluation::Value(_) | Evaluation::Approximate(_))
    }
}

/// Sampled functions by head and number of arguments; `None` for a head that
/// is no declared function.
pub(super) type Samples = IdMap<(Expr, u32), Option<Rc<Sampled>>>;

/// Evaluates expressions at one point, exactly only or also with boxes at
/// one precision, remembering shared subexpressions.
pub(crate) struct Evaluator<'c, 'w> {
    pub(super) ctx: &'c Ctx<'w>,
    point: &'c IdMap<SymbolId, Gaussian>,
    /// The box precision in bits; `None` evaluates exactly only.
    precision: Option<u64>,
    /// Whether some value needed boxes that were off.
    needed_boxes: bool,
    /// Only the extracted tree may supply closed entries to exact checkers.
    pub(super) closed_exact: bool,
    enclosures: Enclosures<'c, 'w>,
    definition_key: Option<PropertyKey>,
    memory: IdMap<Expr, Evaluation>,
    /// The check's seed, from which undefined functions are sampled.
    pub(crate) seed: u128,
    /// The functions sampled so far. They depend on the seed and not on the
    /// point, so a loop over points hands them on.
    pub(super) samples: Samples,
    sample_functions: bool,
    closed_root: bool,
    pub(super) guard_needs_bits: bool,
    pub(super) closed_guards: Option<&'c RefCell<IdMap<Expr, bool>>>,
}

/// The precision comparisons of exact values pass along (unused by them).
const EXACT_ONLY: u64 = 64;

impl<'c, 'w> Evaluator<'c, 'w> {
    /// An evaluator at `point`, with boxes at `precision` bits, or exact
    /// only for `None`; undefined functions are sampled from `seed`.
    pub(crate) fn new(
        ctx: &'c Ctx<'w>,
        point: &'c IdMap<SymbolId, Gaussian>,
        precision: Option<u64>,
        seed: u128,
    ) -> Self {
        Evaluator {
            ctx,
            point,
            precision,
            needed_boxes: false,
            closed_exact: false,
            enclosures: Enclosures::new(ctx),
            definition_key: ctx.registry().property_key("elementary_definition"),
            memory: IdMap::default(),
            seed,
            samples: Samples::default(),
            sample_functions: true,
            closed_root: false,
            guard_needs_bits: false,
            closed_guards: None,
        }
    }

    /// The sample of `head` called with `arity` arguments (see [`sample`]).
    pub(crate) fn sampled(
        &mut self,
        head: Expr,
        arity: usize,
    ) -> Result<Option<Rc<Sampled>>, Error> {
        if let Some(known) = self.samples.get(&(head, arity as u32)) {
            return Ok(known.clone());
        }
        let sampled = sample(self.ctx, self.seed, head, arity)?.map(Rc::new);
        self.samples.insert((head, arity as u32), sampled.clone());
        Ok(sampled)
    }

    /// Closed numeric evaluation must never invent values for undefined functions.
    pub(crate) fn without_function_samples(mut self) -> Self {
        self.sample_functions = false;
        self
    }

    /// Seed a fresh evaluator with simultaneous solution values, including
    /// enclosures. No dependent expression has been evaluated yet.
    pub(super) fn bind(&mut self, symbol: Expr, value: Evaluation) {
        self.memory.insert(symbol, value);
    }

    /// The sample point: a value for each symbol.
    pub(crate) fn point(&self) -> &IdMap<SymbolId, Gaussian> {
        self.point
    }

    /// The box precision, or `None` when only exact values are computed.
    pub(crate) fn box_setting(&self) -> Option<u64> {
        self.precision
    }

    /// Notes that a value needed boxes (for an inner evaluation at a point
    /// derived from this one).
    pub(crate) fn note_needed_boxes(&mut self) {
        self.needed_boxes |= self.precision.is_none();
    }

    /// The working precision of boxes, in bits.
    pub(crate) fn precision(&self) -> u64 {
        self.precision.unwrap_or(EXACT_ONLY)
    }

    /// Whether boxes are on (a precision is set).
    pub(crate) fn boxes_on(&self) -> bool {
        self.precision.is_some()
    }

    /// Whether an exact-only evaluation met a value only boxes can give.
    pub(crate) fn needed_boxes(&self) -> bool {
        self.needed_boxes
    }

    /// The box precision, or `None` (noting the need) when boxes are off.
    fn box_precision(&mut self) -> Option<u64> {
        self.needed_boxes |= self.precision.is_none();
        self.precision
    }

    pub(crate) fn value(&mut self, e: Expr) -> Result<Evaluation, Error> {
        if let Some(known) = self.memory.get(&e) {
            return Ok(known.clone());
        }
        self.ctx.check()?;
        let result = if self.closed_exact {
            use crate::core::closed::Exact;
            match super::closed::evaluate(self.ctx, e)? {
                Exact::Number(v) => Evaluation::Value(v),
                Exact::Undefined => Evaluation::Undefined,
                _ => {
                    self.note_needed_boxes();
                    Evaluation::Unknown
                }
            }
        } else {
            let node = self.ctx.view(e)?;
            // A literal already lives in the workspace. Caching a clone in
            // the DAG map adds an allocation on the first unary call and
            // can cost more than loading the literal again on shared input.
            match node {
                NodeView::Integer(n) => {
                    return Ok(Evaluation::Value(Gaussian::real(Rational::from_integer(
                        n.clone(),
                    ))));
                }
                NodeView::Rational(q) => return Ok(Evaluation::Value(Gaussian::real(q.clone()))),
                _ => self.compute_view(e, node, false)?,
            }
        };
        self.memory.insert(e, result.clone());
        Ok(result)
    }

    /// Evaluate once without keeping the top-level result in the DAG cache.
    pub(super) fn closed_root(&mut self, e: Expr) -> Result<Evaluation, Error> {
        self.ctx.check()?;
        self.closed_root = true;
        self.compute_view(e, self.ctx.view(e)?, true)
    }

    /// A binary root with one numeric leaf has only one subtree worth
    /// evaluating. Skip memoizing that subtree's final value: no other
    /// nonleaf argument can ask for it again. Its descendants can still
    /// share values through the ordinary evaluator.
    #[inline(never)]
    fn call_closed_pair(
        &mut self,
        function: FunctionId,
        a: Expr,
        b: Expr,
    ) -> Result<Evaluation, Error> {
        let a_node = self.ctx.view(a)?;
        let b_node = self.ctx.view(b)?;
        let literal = |node| matches!(node, NodeView::Integer(_) | NodeView::Rational(_));
        if !literal(a_node) && !literal(b_node) {
            return self.call(function, &[a, b]);
        }
        self.ctx.check()?;
        let left = self.compute_view(a, a_node, false)?;
        if matches!(left, Evaluation::Undefined) {
            return Ok(Evaluation::Undefined);
        }
        self.ctx.check()?;
        let right = self.compute_view(b, b_node, false)?;
        self.apply(function, &[left, right])
    }

    /// The value of `function(arguments)` without building the call. An
    /// undefined argument makes the call undefined.
    pub(crate) fn call(
        &mut self,
        function: FunctionId,
        arguments: &[Expr],
    ) -> Result<Evaluation, Error> {
        if function == BuiltinFunction::Piecewise.id() {
            return self.piecewise(arguments);
        }
        if arguments.len() >= 3
            && let Some(hook) = self.enclosures.grouped_hook(function)
        {
            return self.call_grouped(hook, arguments);
        }
        match arguments {
            [] => return self.apply(function, &[]),
            [argument] => {
                let value = self.value(*argument)?;
                return self.apply(function, &[value]);
            }
            [a, b] => {
                let a = self.value(*a)?;
                if matches!(a, Evaluation::Undefined) {
                    return Ok(Evaluation::Undefined);
                }
                let b = self.value(*b)?;
                return self.apply(function, &[a, b]);
            }
            _ => {}
        }
        let mut values = Vec::with_capacity(arguments.len());
        let mut blocked = None;
        for &argument in arguments {
            match self.value(argument)? {
                Evaluation::Undefined => return Ok(Evaluation::Undefined),
                Evaluation::Unknown => blocked = Some(Evaluation::Unknown),
                Evaluation::Undecided => {
                    blocked.get_or_insert(Evaluation::Undecided);
                }
                value => values.push(value),
            }
        }
        if let Some(blocked) = blocked {
            return Ok(blocked);
        }
        self.apply(function, &values)
    }

    /// The value of `function` at these argument values (each `Value` or
    /// `Approximate`; anything else decides the result: an undefined
    /// argument makes it undefined).
    pub(crate) fn apply(
        &mut self,
        function: FunctionId,
        values: &[Evaluation],
    ) -> Result<Evaluation, Error> {
        let mut blocked = None;
        let mut approximate = false;
        for value in values {
            match value {
                Evaluation::Undefined => return Ok(Evaluation::Undefined),
                Evaluation::Unknown => blocked = Some(Evaluation::Unknown),
                Evaluation::Undecided => {
                    blocked.get_or_insert(Evaluation::Undecided);
                }
                Evaluation::Approximate(_) => approximate = true,
                Evaluation::Value(_) => {}
            }
        }
        if let Some(blocked) = blocked {
            return Ok(blocked);
        }
        let builtin = |b: BuiltinFunction| function == b.id();
        if builtin(BuiltinFunction::Power) && values.len() == 2 {
            return self.power(&values[0], &values[1]);
        }
        let is_sum = builtin(BuiltinFunction::Add);
        if is_sum || builtin(BuiltinFunction::Multiply) {
            return if approximate {
                self.box_fold(is_sum, values)
            } else {
                self.exact_fold(is_sum, values)
            };
        }
        if values.len() == 2 && super::has_name(self.ctx, function, "kronecker_delta") {
            return Ok(match values {
                [Evaluation::Value(a), Evaluation::Value(b)] => Evaluation::Value(if a == b {
                    Gaussian::ONE
                } else {
                    Gaussian::ZERO
                }),
                _ => Evaluation::Undecided,
            });
        }
        let Some(precision) = self.box_precision() else {
            return Ok(Evaluation::Unknown);
        };
        if let [Evaluation::Value(value)] = values
            && let Some(result) = self.enclosures.point(function, value, precision)
        {
            return classify(result);
        }
        let Some(hook) = self.enclosures.hook(function) else {
            return Ok(Evaluation::Unknown);
        };
        let result = match values {
            [] => self.enclosures.call(hook, &[], precision),
            [x] => self.enclosures.call(hook, &[self.box_of(x)?], precision),
            [x, y] => self
                .enclosures
                .call(hook, &[self.box_of(x)?, self.box_of(y)?], precision),
            _ => self.enclosures.call(hook, &self.boxes(values)?, precision),
        };
        classify(result)
    }

    /// Called only on values already known to hold a number.
    fn box_of(&self, value: &Evaluation) -> Result<ComplexBox, Error> {
        Ok(boxed(value, self.precision(), self.ctx.run())?.expect("a numeric value has a box"))
    }

    /// Values as boxes at the working precision.
    fn boxes(&self, values: &[Evaluation]) -> Result<Vec<ComplexBox>, Error> {
        let mut boxes = Vec::with_capacity(values.len());
        for value in values {
            if let Some(value) = boxed(value, self.precision(), self.ctx.run())? {
                boxes.push(value);
            }
        }
        Ok(boxes)
    }

    fn exact_fold(&self, is_sum: bool, values: &[Evaluation]) -> Result<Evaluation, Error> {
        let run = self.ctx.run();
        let mut values = values.iter().map(|value| match value {
            Evaluation::Value(exact) => exact,
            _ => unreachable!("exact fold checked every operand"),
        });
        let Some(first) = values.next() else {
            return Ok(Evaluation::Value(Gaussian::from_i64(if is_sum {
                0
            } else {
                1
            })));
        };
        let mut total = first.clone();
        for value in values {
            total = if is_sum {
                total.add(value, run)?
            } else {
                total.multiply(value, run)?
            };
        }
        Ok(Evaluation::Value(total))
    }

    // Keep approximate n-ary arithmetic out of the scalar hook dispatch.
    #[inline(never)]
    fn box_fold(&self, is_sum: bool, values: &[Evaluation]) -> Result<Evaluation, Error> {
        let run = self.ctx.run();
        let precision = self.precision();
        let [first, rest @ ..] = values else {
            unreachable!("a boxed fold has at least one enclosed factor or term");
        };
        if self.closed_root
            && !is_sum
            && let Some(scaled) = exact_axis_product(values)
        {
            return Ok(Evaluation::Approximate(scaled));
        }
        let mut total = self.box_of(first)?;
        for value in rest {
            let value = self.box_of(value)?;
            total = if is_sum {
                total.add(&value, precision)?
            } else {
                total.multiply(&value, precision, run)?
            };
        }
        Ok(Evaluation::Approximate(total))
    }

    /// Exactly when both are exact and the power is a complex rational;
    /// otherwise on boxes.
    fn power(&mut self, base: &Evaluation, exponent: &Evaluation) -> Result<Evaluation, Error> {
        if let (Evaluation::Value(base), Evaluation::Value(exponent)) = (base, exponent) {
            match base.power(exponent, self.ctx.run())? {
                PowerResult::Value(value) => return Ok(Evaluation::Value(value)),
                PowerResult::Undefined => return Ok(Evaluation::Undefined),
                PowerResult::NotExact => {}
            }
        }
        let integer = match exponent {
            Evaluation::Value(exponent) if exponent.is_real() && exponent.real.is_integer() => {
                match exponent.real.numerator().to_i64() {
                    Some(integer) => Some(integer),
                    None => return Ok(Evaluation::Unknown),
                }
            }
            _ => None,
        };
        let Some(precision) = self.box_precision() else {
            return Ok(Evaluation::Unknown);
        };
        if let Evaluation::Value(value) = exponent
            && value.is_real()
            && value.real.numerator() == &Integer::ONE
            && value.real.denominator().to_i64() == Some(2)
        {
            let sqrt = BuiltinFunction::Sqrt.id();
            if let Evaluation::Value(value) = base
                && let Some(result) = self.enclosures.point(sqrt, value, precision)
            {
                return classify(result);
            }
            if let Some(root) = self.enclosures.hook(sqrt) {
                return classify(self.enclosures.call(root, &[self.box_of(base)?], precision));
            }
        }
        if precision >= 512
            && let (Evaluation::Value(base), Evaluation::Value(exponent)) = (base, exponent)
            && base.is_real()
            && base.real.signum() > 0
            && exponent.is_real()
            && (matches!(exponent.real.denominator().to_i64(), Some(3 | 5 | 7))
                || (precision <= 1_024
                    && matches!(exponent.real.denominator().to_i64(), Some(4 | 8 | 16))))
            && let Some(result) =
                self.enclosures
                    .rational_power(&base.real, &exponent.real, precision)
            && let result @ Evaluation::Approximate(_) = classify(result)?
        {
            return Ok(result);
        }
        let base = self.box_of(base)?;
        if let Some(result) = self.positive_binary_power(&base, exponent, precision)? {
            return Ok(result);
        }
        self.enclosures
            .power(&base, &self.box_of(exponent)?, integer, precision)
    }

    /// On positive real bases, successive principal roots stay positive;
    /// there is no branch choice when raising the last root to a small
    /// integer power. Other inputs fall back to the general evaluator.
    fn positive_binary_power(
        &self,
        base: &ComplexBox,
        exponent: &Evaluation,
        precision: u64,
    ) -> Result<Option<Evaluation>, Error> {
        if precision < 512 || !base.is_real() || base.real.midpoint() <= base.real.radius() {
            return Ok(None);
        }
        let Evaluation::Value(exponent) = exponent else {
            return Ok(None);
        };
        let (Some(p), Some(q)) = (
            exponent.real.numerator().to_i64(),
            exponent.real.denominator().to_i64(),
        ) else {
            return Ok(None);
        };
        if !exponent.is_real() || p.unsigned_abs() > 15 || !matches!(q, 4 | 8 | 16) {
            return Ok(None);
        }
        let Some(root) = self.enclosures.hook(BuiltinFunction::Sqrt.id()) else {
            return Ok(None);
        };
        // Compute the roots before powering to keep intermediate
        // magnitudes near the scale of the result. Both operations
        // propagate the full input enclosures with outward rounding.
        let work = precision + 16;
        let mut value = base.clone();
        for _ in 0..q.trailing_zeros() {
            let next = self
                .enclosures
                .call(root, std::slice::from_ref(&value), work);
            let Evaluation::Approximate(next) = classify(next)? else {
                return Ok(None);
            };
            value = next;
        }
        match value.integer_power(p, work, self.ctx.run()) {
            Ok(value) => Ok(value.map(Evaluation::Approximate)),
            Err(error) => match classify(Err(error))? {
                Evaluation::Approximate(value) => Ok(Some(Evaluation::Approximate(value))),
                _ => Ok(None),
            },
        }
    }

    /// Positive exact radicals can share one principal root. Combine
    /// their small exact radicands before rounding or taking roots at
    /// full precision. Bound the common degree and size of the inputs.
    fn combine_radicals(&self, factors: &[Expr]) -> Result<Option<Evaluation>, Error> {
        if !(2..=8).contains(&factors.len()) {
            return Ok(None);
        }
        let literal = |value| -> Result<Option<Rational>, Error> {
            Ok(match self.ctx.view(value)? {
                NodeView::Integer(n) => Some(Rational::from_integer(n.clone())),
                NodeView::Rational(q) => Some(q.clone()),
                _ => None,
            }
            .filter(|v| {
                v.signum() > 0 && v.numerator().bit_length().max(v.denominator().bit_length()) <= 32
            }))
        };
        let mut coefficient = Rational::ONE;
        let mut degree = 1;
        let mut powers = Vec::new();
        let run = self.ctx.run();
        for &factor in factors {
            if let Some(value) = literal(factor)? {
                coefficient = coefficient.multiply(&value, run)?;
                continue;
            }
            let NodeView::Call {
                function,
                arguments: [base, exponent],
            } = self.ctx.view(factor)?
            else {
                return Ok(None);
            };
            if function != BuiltinFunction::Power.id() {
                return Ok(None);
            }
            let (Some(base), Some(exponent)) = (literal(*base)?, literal(*exponent)?) else {
                return Ok(None);
            };
            let (Some(p @ 1..=15), Some(q @ (2 | 3 | 4 | 5 | 7 | 8 | 16))) = (
                exponent.numerator().to_i64(),
                exponent.denominator().to_i64(),
            ) else {
                return Ok(None);
            };
            if p >= q
                || (degree != 1
                    && degree != q
                    && !(matches!(q, 2 | 4 | 8 | 16) && matches!(degree, 2 | 4 | 8 | 16)))
            {
                return Ok(None);
            }
            degree = degree.max(q);
            powers.push((base, p, q));
        }
        if powers.len() < 2 {
            return Ok(None);
        }
        let mut base = Rational::ONE;
        for (value, p, q) in powers {
            base = base.multiply(&value.power(p * (degree / q), run)?, run)?;
        }
        let exponent = Rational::new(Integer::ONE, Integer::from_i64(degree), run)?;
        let precision = self.precision();
        let value = if matches!(degree, 3 | 5 | 7) {
            let Some(result) = self.enclosures.rational_power(&base, &exponent, precision) else {
                return Ok(None);
            };
            match classify(result)? {
                value @ Evaluation::Approximate(_) => value,
                _ => return Ok(None),
            }
        } else {
            let base = self.box_of(&Evaluation::Value(Gaussian::real(base)))?;
            let exponent = Evaluation::Value(Gaussian::real(exponent));
            if degree == 2 {
                let Some(root) = self.enclosures.hook(BuiltinFunction::Sqrt.id()) else {
                    return Ok(None);
                };
                let result = classify(self.enclosures.call(root, &[base], precision))?;
                if !matches!(result, Evaluation::Approximate(_)) {
                    return Ok(None);
                }
                result
            } else if let Some(value) = self.positive_binary_power(&base, &exponent, precision)? {
                value
            } else {
                return Ok(None);
            }
        };
        if coefficient == Rational::ONE {
            return Ok(Some(value));
        }
        self.box_fold(
            false,
            &[value, Evaluation::Value(Gaussian::real(coefficient))],
        )
        .map(Some)
    }

    fn compute_view(
        &mut self,
        e: Expr,
        node: NodeView<'w>,
        root: bool,
    ) -> Result<Evaluation, Error> {
        Ok(match node {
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
            } if function == BuiltinFunction::Piecewise.id() => self.piecewise(arguments)?,
            NodeView::Call {
                function,
                arguments,
            } => match self.enclosures.constant_hook(function) {
                Some(hook) => match self.box_precision() {
                    Some(precision) => classify(self.enclosures.call_constant(hook, e, precision))?,
                    None => Evaluation::Unknown,
                },
                None => {
                    let definition = self
                        .definition_key
                        .and_then(|key| self.ctx.property(function, key));
                    if let Some(verin_kernel::PropertyValue::Native(define)) = definition {
                        let args: Vec<_> = arguments
                            .iter()
                            .copied()
                            .map(verin_kernel::Value::Expr)
                            .collect();
                        match define(self.ctx, &args) {
                            Ok(verin_kernel::Value::Expr(value)) => self.value(value)?,
                            Err(error)
                                if matches!(
                                    error.kind,
                                    verin_kernel::ErrorKind::Undefined { .. }
                                ) =>
                            {
                                Evaluation::Undefined
                            }
                            Err(error) => return Err(error),
                            _ => Evaluation::Unknown,
                        }
                    } else if function == BuiltinFunction::Multiply.id()
                        && self.precision() >= 8_192
                        && let Some(result) = self.combine_radicals(arguments)?
                    {
                        result
                    } else if root && let [a, b] = arguments {
                        self.call_closed_pair(function, *a, *b)?
                    } else {
                        self.call(function, arguments)?
                    }
                }
            },
            NodeView::Guarded { value, conditions } => {
                let outer = std::mem::take(&mut self.guard_needs_bits);
                let truth = self.all(conditions)?;
                let retry = self.guard_needs_bits;
                self.guard_needs_bits |= outer;
                match truth {
                    Truth::True => self.value(value)?,
                    Truth::False => Evaluation::Undefined,
                    Truth::Unknown | Truth::UnknownWith(_) if self.closed_root && retry => {
                        Evaluation::Undecided
                    }
                    Truth::Unknown | Truth::UnknownWith(_) => Evaluation::Unknown,
                }
            }
            NodeView::Apply { head, arguments } => self.application(head, arguments)?,
            _ => Evaluation::Unknown,
        })
    }

    /// Evaluate a registered first partial when available, or sample an
    /// undefined function at the arguments' values.
    fn application(&mut self, head: Expr, arguments: &[Expr]) -> Result<Evaluation, Error> {
        if let Some(value) = self.known_partial(head, arguments)? {
            return Ok(value);
        }
        if !self.sample_functions {
            return Ok(Evaluation::Unknown);
        }
        let Some(sampled) = self.sampled(head, arguments.len())? else {
            return Ok(Evaluation::Unknown);
        };
        let mut values = Vec::with_capacity(arguments.len());
        let mut blocked = None;
        for &argument in arguments {
            match self.value(argument)? {
                Evaluation::Undefined => return Ok(Evaluation::Undefined),
                Evaluation::Unknown => blocked = Some(Evaluation::Unknown),
                Evaluation::Undecided => {
                    blocked.get_or_insert(Evaluation::Undecided);
                }
                value => values.push(value),
            }
        }
        if let Some(blocked) = blocked {
            return Ok(blocked);
        }
        if sampled.real
            && !values
                .iter()
                .all(|value| matches!(value, Evaluation::Value(exact) if exact.is_real()))
        {
            return Ok(Evaluation::Unknown);
        }
        let value = self.polynomial(&sampled.terms, &values)?;
        // Not a value of the function: the point says nothing.
        if let Some(interval) = sampled.interval
            && self.within(&value, interval)? != Truth::True
        {
            return Ok(Evaluation::Unknown);
        }
        Ok(match &value {
            Evaluation::Value(exact) if sampled.admits(exact) == Some(false) => Evaluation::Unknown,
            Evaluation::Approximate(_) if sampled.signed() => Evaluation::Unknown,
            _ => value,
        })
    }

    /// `Σ c · Π vⱼ^eⱼ` at the values `values`.
    pub(crate) fn polynomial(
        &mut self,
        terms: &[Term],
        values: &[Evaluation],
    ) -> Result<Evaluation, Error> {
        let mut sum = Vec::with_capacity(terms.len());
        for (exponents, coefficient) in terms {
            let mut factors = vec![Evaluation::Value(coefficient.clone())];
            for (value, &power) in values.iter().zip(exponents) {
                for _ in 0..power {
                    factors.push(value.clone());
                }
            }
            sum.push(self.apply(BuiltinFunction::Multiply.id(), &factors)?);
        }
        if sum.is_empty() {
            return Ok(Evaluation::Value(Gaussian::ZERO));
        }
        self.apply(BuiltinFunction::Add.id(), &sum)
    }
}
