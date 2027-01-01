//! Piecewise values at a point: the conditions are decided in order, and
//! the first that holds chooses its branch. A condition that cannot be
//! decided gives no value (never a guess); a condition with an undefined
//! side, or no condition holding, leaves the value undefined.

use verin_kernel::{
    BuiltinFunction, Ctx, Error, ErrorKind, Expr, FactBits, FunctionId, NodeView, Truth,
};

use super::evaluate::{Evaluation, Evaluator};

/// What deciding the branches found.
pub(crate) enum Choice {
    /// The branch value at this position was chosen.
    Branch(usize),
    Undefined,
    /// A condition could not be decided (`Undecided` with boxes, which more
    /// precision may decide; `Unknown` exactly).
    Blocked(Evaluation),
}

/// What reading a condition left to right found.
pub(super) enum Reading {
    /// Defined, with this truth value (perhaps unknown).
    Defined(Truth),
    Undefined,
    /// Whether the condition is defined could not be decided.
    Undecided,
}

impl<'w> Evaluator<'_, 'w> {
    /// The branch chosen at this point.
    pub(crate) fn choose(&mut self, arguments: &[Expr]) -> Result<Choice, Error> {
        for (index, pair) in arguments.as_chunks::<2>().0.iter().enumerate() {
            match self.read_condition(pair[1])? {
                Reading::Defined(Truth::True) => return Ok(Choice::Branch(2 * index)),
                Reading::Defined(Truth::False) => {}
                Reading::Undefined => return Ok(Choice::Undefined),
                Reading::Defined(_) | Reading::Undecided => {
                    return Ok(Choice::Blocked(match self.boxes_on() {
                        true => Evaluation::Undecided,
                        false => Evaluation::Unknown,
                    }));
                }
            }
        }
        Ok(Choice::Undefined)
    }

    /// The value of a piecewise value with these arguments.
    pub(crate) fn piecewise(&mut self, arguments: &[Expr]) -> Result<Evaluation, Error> {
        Ok(match self.choose(arguments)? {
            Choice::Branch(position) => self.value(arguments[position])?,
            Choice::Undefined => Evaluation::Undefined,
            Choice::Blocked(blocked) => blocked,
        })
    }

    /// Reads `condition` through the connectives left to right: `c ∧ d`
    /// where `c` is false does not ask `d`; `c ∨ d` where `c` is true
    /// neither; nor `c ⇒ d` where `c` is false. A relation with an undefined
    /// side is undefined, and so is a condition whose own guard fails.
    pub(super) fn read_condition(&mut self, condition: Expr) -> Result<Reading, Error> {
        let (function, arguments) = match self.ctx.view(condition)? {
            NodeView::Call {
                function,
                arguments,
            } => (function, arguments),
            NodeView::Guarded { value, conditions } => {
                return Ok(match self.all(conditions)? {
                    Truth::True => self.read_condition(value)?,
                    Truth::False => Reading::Undefined,
                    Truth::Unknown | Truth::UnknownWith(_) => Reading::Undecided,
                });
            }
            _ => return Ok(Reading::Undecided),
        };
        let is = |b: BuiltinFunction| function == b.id();
        if is(BuiltinFunction::And) || is(BuiltinFunction::Or) {
            let (stop, mut result) = match is(BuiltinFunction::And) {
                true => (Truth::False, Truth::True),
                false => (Truth::True, Truth::False),
            };
            for &part in arguments {
                match self.read_condition(part)? {
                    Reading::Defined(Truth::Unknown | Truth::UnknownWith(_)) => {
                        result = Truth::Unknown;
                    }
                    Reading::Defined(truth) if truth == stop => {
                        return Ok(Reading::Defined(stop));
                    }
                    Reading::Defined(_) => {}
                    // An earlier part may still decide before this one.
                    Reading::Undefined if result == Truth::Unknown => {
                        return Ok(Reading::Undecided);
                    }
                    other => return Ok(other),
                }
            }
            return Ok(Reading::Defined(result));
        }
        match *arguments {
            [part] if is(BuiltinFunction::Not) => Ok(match self.read_condition(part)? {
                Reading::Defined(Truth::True) => Reading::Defined(Truth::False),
                Reading::Defined(Truth::False) => Reading::Defined(Truth::True),
                other => other,
            }),
            [left, right] if is(BuiltinFunction::Implies) => {
                Ok(match self.read_condition(left)? {
                    Reading::Defined(Truth::False) => Reading::Defined(Truth::True),
                    Reading::Defined(Truth::True) => self.read_condition(right)?,
                    Reading::Defined(_) => match self.read_condition(right)? {
                        Reading::Defined(Truth::True) => Reading::Defined(Truth::True),
                        Reading::Defined(_) => Reading::Defined(Truth::Unknown),
                        Reading::Undefined | Reading::Undecided => Reading::Undecided,
                    },
                    other => other,
                })
            }
            _ => self.read_relation(condition, function, arguments),
        }
    }

    /// Reads a relation (or other condition call).
    fn read_relation(
        &mut self,
        condition: Expr,
        function: FunctionId,
        arguments: &[Expr],
    ) -> Result<Reading, Error> {
        // The set of a membership is not a value, but the ends of an
        // interval are.
        let (sides, ends) = match *arguments {
            [_, set] if function == BuiltinFunction::Element.id() => {
                (&arguments[..1], self.interval_ends(set)?)
            }
            _ => (arguments, &[][..]),
        };
        let mut may_be_undefined = false;
        for &side in sides.iter().chain(ends) {
            match self.value(side)? {
                Evaluation::Undefined => return Ok(Reading::Undefined),
                Evaluation::Undecided | Evaluation::Unknown => {
                    may_be_undefined |= self
                        .ctx
                        .stored_facts(side)?
                        .bits
                        .contains(FactBits::HAS_PARTIAL | FactBits::HAS_PENDING);
                }
                Evaluation::Value(_) | Evaluation::Approximate(_) => {}
            }
        }
        // Asked in any case: it notes what more precision could decide.
        let truth = self.truth(condition)?;
        // Without an answer, nothing says that the parts not read as values
        // (the members of a finite set, an unknown predicate) are defined.
        may_be_undefined |= matches!(truth, Truth::Unknown | Truth::UnknownWith(_))
            && self.has_unread_part(function, arguments, ends)?;
        Ok(match may_be_undefined {
            true => Reading::Undecided,
            false => Reading::Defined(truth),
        })
    }

    /// Whether a condition has parts that `read_relation` can't read and that
    /// may be undefined: the parts of a set other than an interval, and
    /// anything in a condition that is neither a membership nor a comparison.
    fn has_unread_part(
        &self,
        function: FunctionId,
        arguments: &[Expr],
        ends: &[Expr],
    ) -> Result<bool, Error> {
        use BuiltinFunction as F;
        if let [_, set] = *arguments
            && function == F::Element.id()
        {
            let bits = self.ctx.stored_facts(set)?.bits;
            return Ok(
                ends.is_empty() && bits.contains(FactBits::HAS_PARTIAL | FactBits::HAS_PENDING)
            );
        }
        let compares = [
            F::Equal,
            F::NotEqual,
            F::Less,
            F::LessOrEqual,
            F::Greater,
            F::GreaterOrEqual,
        ]
        .iter()
        .any(|builtin| function == builtin.id());
        Ok(!compares)
    }

    /// The two ends of an interval; none for another set.
    fn interval_ends(&self, set: Expr) -> Result<&'w [Expr], Error> {
        Ok(match self.ctx.view(set)? {
            NodeView::Call {
                function,
                arguments,
            } if arguments.len() == 4
                && Some(function) == self.ctx.registry().function("Interval") =>
            {
                &arguments[..2]
            }
            _ => &[],
        })
    }
}

/// Instantiate the strict zip theorem without calling the proposing rule.
/// All tests must match, and the branch arithmetic is checked in the
/// exact rational-function reader (including each branch's domain).
pub(super) fn zipped_identity(ctx: &Ctx<'_>, input: Expr, result: &[Expr]) -> Result<bool, Error> {
    let NodeView::Call {
        function: op,
        arguments: [a, b],
    } = ctx.view(input)?
    else {
        return Ok(false);
    };
    if op != BuiltinFunction::Add.id() && op != BuiltinFunction::Multiply.id() {
        return Ok(false);
    }
    let NodeView::Call {
        function: a,
        arguments: left,
    } = ctx.view(*a)?
    else {
        return Ok(false);
    };
    let NodeView::Call {
        function: b,
        arguments: right,
    } = ctx.view(*b)?
    else {
        return Ok(false);
    };
    if [a, b] != [BuiltinFunction::Piecewise.id(); 2]
        || left.len() != result.len()
        || right.len() != result.len()
    {
        return Ok(false);
    }
    for ((out, a), b) in result
        .as_chunks::<2>()
        .0
        .iter()
        .zip(left.as_chunks::<2>().0)
        .zip(right.as_chunks::<2>().0)
    {
        ctx.check()?;
        if out[1] != a[1]
            || out[1] != b[1]
            || !ctx.facts(a[0])?.is_finite_scalar()
            || !ctx.facts(b[0])?.is_finite_scalar()
        {
            return Ok(false);
        }
        // Arithmetic construction is independently justified: here we
        // construct only the two-argument operation, not another piecewise
        // value, and independently compare against the supplied branch.
        let expected = match ctx.construct(op, &[a[0], b[0]]) {
            Ok(value) => value,
            Err(error) if matches!(error.kind, ErrorKind::Undefined { .. }) => return Ok(false),
            Err(error) => return Err(error),
        };
        if expected != out[0] && !super::polynomial::exact_identity(ctx, expected, out[0])? {
            return Ok(false);
        }
    }
    Ok(true)
}
/// Identical ordered conditions select identical branch positions, including
/// failure to decide a test. Certify each branch on its own domain, never by
/// inheriting a guard from a branch that would not be evaluated there.
pub(super) fn branch_identity(
    ctx: &Ctx<'_>,
    input: Expr,
    right: &[Expr],
    depth: u8,
) -> Result<bool, Error> {
    let NodeView::Call {
        function,
        arguments: left,
    } = ctx.view(input)?
    else {
        return Ok(false);
    };
    if function != BuiltinFunction::Piecewise.id()
        || depth == 0
        || left.len() != right.len()
        || !left.len().is_multiple_of(2)
    {
        return Ok(false);
    }
    for (a, b) in left.as_chunks::<2>().0.iter().zip(right.as_chunks::<2>().0) {
        ctx.check()?;
        if a[1] != b[1] || !super::exact_simplification_at(ctx, a[0], b[0], depth - 1)? {
            return Ok(false);
        }
    }
    Ok(true)
}

pub(super) fn same_order_identity(ctx: &Ctx<'_>, input: Expr, output: Expr) -> Result<bool, Error> {
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(output)?
    else {
        return Ok(false);
    };
    Ok(function == BuiltinFunction::Piecewise.id()
        && branch_identity(ctx, input, arguments, super::MAX_BRANCH_DEPTH)?)
}
/// Check pointwise commutation of one strict finite-scalar operation with
/// a single piecewise selector. Both expressions decide the identical tests
/// in the identical order; no branch is checked using another branch's pole.
pub(super) fn scalar_lift_identity(
    ctx: &Ctx<'_>,
    input: Expr,
    output: Expr,
    depth: u8,
) -> Result<bool, Error> {
    use verin_kernel::BuiltinFunction as B;
    if depth == 0 {
        return Ok(false);
    }
    let NodeView::Call {
        function: op,
        arguments: [a, b],
    } = ctx.view(input)?
    else {
        return Ok(false);
    };
    if op != B::Add.id() && op != B::Multiply.id() {
        return Ok(false);
    }
    let (value, guards) = match ctx.view(output)? {
        NodeView::Guarded { value, conditions } => (value, conditions),
        _ => (output, &[][..]),
    };
    let NodeView::Call {
        function,
        arguments: to,
    } = ctx.view(value)?
    else {
        return Ok(false);
    };
    if function != B::Piecewise.id() {
        return Ok(false);
    }
    let branch = |e| -> Result<Option<&[Expr]>, Error> {
        Ok(match ctx.view(e)? {
            NodeView::Call {
                function,
                arguments,
            } if function == B::Piecewise.id() => Some(arguments),
            _ => None,
        })
    };
    let (from, scalar) = match (branch(*a)?, branch(*b)?) {
        (Some(from), None) => (from, *b),
        (None, Some(from)) => (from, *a),
        _ => return Ok(false),
    };
    if from.len() != to.len()
        || !from.len().is_multiple_of(2)
        || !ctx.facts(scalar)?.is_finite_scalar()
    {
        return Ok(false);
    }
    for (&[original, test], &[new, condition]) in
        from.as_chunks::<2>().0.iter().zip(to.as_chunks::<2>().0)
    {
        ctx.check()?;
        if test != condition || !ctx.facts(original)?.is_finite_scalar() {
            return Ok(false);
        }
        let calculated = match ctx.construct(op, &[original, scalar]) {
            Ok(value) => value,
            Err(error) if matches!(error.kind, verin_kernel::ErrorKind::Undefined { .. }) => {
                return Ok(false);
            }
            Err(error) => return Err(error),
        };
        let guarded = match ctx.guarded(new, guards) {
            Ok(value) => value,
            Err(error) if matches!(error.kind, verin_kernel::ErrorKind::Undefined { .. }) => {
                return Ok(false);
            }
            Err(error) => return Err(error),
        };
        if !super::exact_simplification_at(ctx, calculated, guarded, depth - 1)? {
            return Ok(false);
        }
    }
    Ok(true)
}
