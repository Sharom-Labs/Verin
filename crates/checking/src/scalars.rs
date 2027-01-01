//! The finite scalar interpretation shared by the algebraic checker and
//! the Lean adapter. A domain that merely contains finite numbers (such
//! as ExtendedReals) is not evidence that every member is finite.

use verin_kernel::{
    BuiltinFunction, Ctx, Error, Expr, FactBits, FunctionId, IdMap, IdSet, NodeView, StandardDomain,
};

pub(crate) fn finite_symbol(ctx: &Ctx<'_>, symbol: Expr) -> Result<bool, Error> {
    let facts = ctx.stored_facts(symbol)?;
    Ok(facts.domain.standard.contains(StandardDomain::COMPLEXES)
        && facts.domain.shape.is_none()
        && facts.bits.contains(FactBits::SCALAR))
}

/// Registry properties that only functions with complex values have: the
/// hooks that enclose their values, and the mark of the factorial, whose
/// facts say nothing of a symbolic argument. The crates that own the
/// functions register them.
const NUMBER_VALUED: [&str; 5] = [
    "enclosure",
    "point_enclosure",
    "grouped_enclosure",
    "constant_enclosure",
    "verin.exact_factorial",
];
/// Functions with complex values and neither an enclosure nor facts.
const POLYNOMIAL_FAMILIES: [&str; 11] = [
    "associated_legendre",
    "bernoulli_polynomial",
    "chebyshev_first_kind",
    "chebyshev_second_kind",
    "gegenbauer",
    "hermite_physicists",
    "hermite_probabilists",
    "jacobi_polynomial",
    "laguerre",
    "legendre",
    "spherical_harmonic",
];

/// Whether `function` has a finite complex value at finite arguments
/// wherever it is defined. An unevaluated limit, sum, or integral does not
/// (its value may be infinite), nor does a set or a truncated series.
fn number_valued(ctx: &Ctx<'_>, function: FunctionId) -> bool {
    let registry = ctx.registry();
    NUMBER_VALUED.iter().any(|name| {
        registry
            .property_key(name)
            .is_some_and(|key| registry.property(function, key).is_some())
    }) || registry
        .function_descriptor(function)
        .is_some_and(|descriptor| {
            descriptor.decorations.is_empty()
                && POLYNOMIAL_FAMILIES.contains(&descriptor.name.as_str())
        })
}

/// Whether `roots` can be read as commutative algebra over ℂ: every symbol
/// is a finite scalar, and the parts that sums, products, and powers combine
/// stand for commuting finite numbers wherever they are defined. That must
/// be shown, by a part's facts or by its function: an infinity, an
/// unevaluated limit (which may be one), a matrix, and an operator are not
/// such numbers. `(x + 1)·∞` is not `x·∞ + ∞`, nor `A·B` `B·A`.
pub(crate) fn finite_symbols(ctx: &Ctx<'_>, roots: &[Expr]) -> Result<bool, Error> {
    let mut pending = roots.to_vec();
    let mut seen = IdSet::default();
    // Parts that are not combined, or are known as numbers without looking
    // inside: only their symbols are left to check.
    let mut inside = Vec::new();
    while let Some(e) = pending.pop() {
        ctx.check()?;
        match ctx.view(e)? {
            NodeView::Integer(_) | NodeView::Rational(_) => {}
            NodeView::Symbol(_) => {
                if !finite_symbol(ctx, e)? {
                    return Ok(false);
                }
            }
            _ if !seen.insert(e) => {}
            NodeView::Call {
                function,
                arguments,
            } if function == BuiltinFunction::Add.id()
                || function == BuiltinFunction::Multiply.id()
                || function == BuiltinFunction::Power.id() =>
            {
                pending.extend_from_slice(arguments);
            }
            NodeView::Guarded { value, conditions } => {
                pending.push(value);
                inside.extend_from_slice(conditions);
            }
            _ if ctx.stored_facts(e)?.is_finite_scalar() => inside.push(e),
            NodeView::Call {
                function,
                arguments,
            } if function == BuiltinFunction::Piecewise.id() => {
                pending.extend(arguments.iter().step_by(2));
                inside.extend(arguments.iter().skip(1).step_by(2));
            }
            NodeView::Call {
                function,
                arguments,
            } if number_valued(ctx, function) => {
                for &argument in arguments {
                    // A hypergeometric function takes lists of numbers.
                    match ctx.view(argument)? {
                        NodeView::Call {
                            function,
                            arguments,
                        } if function == BuiltinFunction::Tuple.id() => {
                            pending.extend_from_slice(arguments);
                        }
                        _ => pending.push(argument),
                    }
                }
            }
            _ => return Ok(false),
        }
    }
    has_finite_symbols(ctx, inside)
}

/// Whether every symbol in `pending` is a finite scalar.
fn has_finite_symbols(ctx: &Ctx<'_>, mut pending: Vec<Expr>) -> Result<bool, Error> {
    let mut seen = IdSet::default();
    while let Some(e) = pending.pop() {
        ctx.check()?;
        match ctx.view(e)? {
            NodeView::Symbol(_) => {
                if !finite_symbol(ctx, e)? {
                    return Ok(false);
                }
            }
            NodeView::Integer(_) | NodeView::Rational(_) => {}
            _ if !seen.insert(e) => {}
            NodeView::Call { arguments, .. } => pending.extend_from_slice(arguments),
            NodeView::Apply { head, arguments } => {
                pending.push(head);
                pending.extend_from_slice(arguments);
            }
            NodeView::Guarded { value, conditions } => {
                pending.push(value);
                pending.extend_from_slice(conditions);
            }
            NodeView::Lambda { body, .. } => pending.push(body),
            _ => {}
        }
    }
    Ok(true)
}

/// Handle interning shared by the Lean and exact-checker tree adapters.
/// IDs are local to a single translation, not hashes of expression content.
#[derive(Default)]
pub(crate) struct AtomTable {
    ids: IdMap<Expr, usize>,
    handles: Vec<Expr>,
}

impl AtomTable {
    pub(crate) fn len(&self) -> usize {
        self.handles.len()
    }
    pub(crate) fn intern(&mut self, e: Expr) -> usize {
        *self.ids.entry(e).or_insert_with(|| {
            let id = self.handles.len();
            self.handles.push(e);
            id
        })
    }

    pub(crate) fn handle(&self, id: usize) -> Expr {
        self.handles[id]
    }
}
