//! Piecewise values at a point: the conditions are decided in order, and
//! the first that holds chooses its branch. A condition that cannot be
//! decided gives no value (never a guess); a condition with an undefined
//! side, or no condition holding, leaves the value undefined.

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, NodeView, Truth};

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

impl Evaluator<'_, '_> {
    /// The branch chosen at this point.
    pub(crate) fn choose(&mut self, arguments: &[Expr]) -> Result<Choice, Error> {
        for (index, pair) in arguments.as_chunks::<2>().0.iter().enumerate() {
            let chosen = match self.has_undefined_side(pair[1])? {
                Truth::True => return Ok(Choice::Undefined),
                Truth::False => self.truth(pair[1])?,
                unknown => unknown,
            };
            match chosen {
                Truth::True => return Ok(Choice::Branch(2 * index)),
                Truth::False => {}
                Truth::Unknown | Truth::UnknownWith(_) => {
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

    /// Whether `condition` is undefined here: a relation with an undefined
    /// side, read through the connectives left to right (`c ∧ d` where `c`
    /// is false does not ask `d`; `c ∨ d` where `c` is true neither; nor
    /// `c ⇒ d` where `c` is false). Where `c` is undecided and `d` is
    /// undefined, so is the answer: `c` may end the reading.
    fn has_undefined_side(&mut self, condition: Expr) -> Result<Truth, Error> {
        let NodeView::Call {
            function,
            arguments,
        } = self.ctx.view(condition)?
        else {
            return Ok(Truth::False);
        };
        // The truth value of a part that ends the reading.
        let stops_at =
            if function == BuiltinFunction::And.id() || function == BuiltinFunction::Implies.id() {
                Some(Truth::False)
            } else if function == BuiltinFunction::Or.id() {
                Some(Truth::True)
            } else if function == BuiltinFunction::Not.id() {
                None
            } else {
                return self.relation_has_undefined_side(function, arguments);
            };
        let last = arguments.len().saturating_sub(1);
        // Whether an earlier part may have ended the reading.
        let mut may_have_stopped = false;
        for (index, &part) in arguments.iter().enumerate() {
            match self.has_undefined_side(part)? {
                Truth::True if may_have_stopped => return Ok(Truth::Unknown),
                Truth::False => {}
                found => return Ok(found),
            }
            let Some(stop) = stops_at else { continue };
            // `c ⇒ d` stops where `c` is false; only `c` is read for that.
            if index < last && (function != BuiltinFunction::Implies.id() || index == 0) {
                match self.truth(part)? {
                    Truth::Unknown | Truth::UnknownWith(_) => may_have_stopped = true,
                    found if found == stop => return Ok(Truth::False),
                    _ => {}
                }
            }
        }
        Ok(Truth::False)
    }

    /// Whether a side of a relation (or other condition call) is undefined.
    fn relation_has_undefined_side(
        &mut self,
        function: verin_kernel::FunctionId,
        arguments: &[Expr],
    ) -> Result<Truth, Error> {
        for &argument in arguments {
            if self.value(argument)? == Evaluation::Undefined {
                return Ok(Truth::True);
            }
            if function == BuiltinFunction::Element.id() {
                // The set is not a value.
                break;
            }
        }
        Ok(Truth::False)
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
        let expected = ctx.construct(op, &[a[0], b[0]])?;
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
