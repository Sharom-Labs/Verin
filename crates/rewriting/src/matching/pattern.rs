//! Patterns compiled for matching.

use verin_kernel::{
    Commutativity, Ctx, Error, ErrorKind, Expr, FactBits, FunctionId, NodeView, StandardDomain,
};

use crate::functions::Functions;
use crate::variable;

/// A pattern, compiled from a rule's pattern side.
#[derive(Clone, Debug)]
pub(crate) enum Pattern {
    /// A part without placeholders: matches only itself (one handle
    /// comparison, since nodes are interned).
    Literal(Expr),
    /// Placeholder number `n` of its rule.
    Variable(u32),
    Call {
        function: FunctionId,
        arguments: Box<[Pattern]>,
        kind: CallKind,
    },
    Apply {
        head: Box<Pattern>,
        arguments: Box<[Pattern]>,
    },
}

impl Pattern {
    /// Whether some call in the pattern binds symbols around placeholders.
    pub(crate) fn binds_symbols(&self, ctx: &Ctx<'_>) -> bool {
        match self {
            Pattern::Literal(_) | Pattern::Variable(_) => false,
            Pattern::Call {
                function,
                arguments,
                ..
            } => {
                ctx.symbol_binding(*function).is_some()
                    || arguments.iter().any(|part| part.binds_symbols(ctx))
            }
            Pattern::Apply { head, arguments } => {
                head.binds_symbols(ctx) || arguments.iter().any(|part| part.binds_symbols(ctx))
            }
        }
    }
}

/// How a call's arguments are matched.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CallKind {
    /// Argument by argument.
    Ordered,
    /// The stored argument order, with runs bound as tuples.
    SequenceOrdered,
    /// Associative but not commutative: bind consecutive arguments in order.
    AssociativeOrdered,
    /// Commutative: any pairing of pattern and subject arguments.
    Commutative,
    /// Associative and commutative (`add`, `multiply`): a placeholder may
    /// take several arguments, combined with the function.
    AssociativeCommutative,
}

/// A placeholder's constraints, prepared for matching.
#[derive(Clone, Debug)]
pub(crate) struct Variable {
    pub(crate) domain: DomainTest,
    pub(crate) restrict: Option<Restriction>,
    pub(crate) default: Option<Expr>,
    pub(crate) minimum: Option<u8>,
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum Restriction {
    Head(FunctionId),
    Matrix,
}

/// How a piece is proved to lie in a placeholder's domain.
#[derive(Clone, Copy, Debug)]
pub(crate) enum DomainTest {
    Any,
    /// A standard set, which the stored facts characterize exactly: the
    /// piece must have one of the `standard` flags and, when `sign` is
    /// nonzero, one of the `sign` bits.
    Standard {
        standard: u16,
        sign: u32,
    },
    /// Any other set: only pieces declared in exactly that set are proved
    /// members.
    Custom(Expr),
}

const NATURAL: u16 = StandardDomain::NATURALS;
const INTEGER: u16 = NATURAL | StandardDomain::INTEGERS;
const RATIONAL: u16 = INTEGER | StandardDomain::RATIONALS;
const REAL: u16 = RATIONAL | StandardDomain::REALS;
const COMPLEX: u16 = REAL | StandardDomain::COMPLEXES;
const EXTENDED_REAL: u16 = REAL | StandardDomain::EXTENDED_REALS;
// ExtendedComplexes adds complex infinity to ℂ, not the signed infinities.
const EXTENDED_COMPLEX: u16 = COMPLEX | StandardDomain::EXTENDED_COMPLEXES;
const POSITIVE: u32 = FactBits::POSITIVE;
const NONNEGATIVE: u32 = FactBits::POSITIVE | FactBits::NONNEGATIVE | FactBits::ZERO;
const NEGATIVE: u32 = FactBits::NEGATIVE;
const NONPOSITIVE: u32 = FactBits::NEGATIVE | FactBits::NONPOSITIVE | FactBits::ZERO;

/// The standard sets: exact name, number-set flags (any one proves
/// membership), sign bits (any one proves the sign; 0 means no sign).
const STANDARD_SETS: &[(&str, u16, u32)] = &[
    ("Naturals", NATURAL, 0),
    ("Integers", INTEGER, 0),
    ("Rationals", RATIONAL, 0),
    ("Reals", REAL, 0),
    ("Complexes", COMPLEX, 0),
    ("ExtendedReals", EXTENDED_REAL, 0),
    ("ExtendedComplexes", EXTENDED_COMPLEX, 0),
    ("PositiveReals", REAL, POSITIVE),
    ("NonnegativeReals", REAL, NONNEGATIVE),
    ("NegativeReals", REAL, NEGATIVE),
    ("NonpositiveReals", REAL, NONPOSITIVE),
];

/// How `set` is tested, for a placeholder domain or an `element` condition.
pub(crate) fn domain_test(ctx: &Ctx<'_>, set: Expr) -> Result<DomainTest, Error> {
    if let NodeView::Call {
        function,
        arguments: [],
    } = ctx.view(set)?
        && let Some(descriptor) = ctx.registry().function_descriptor(function)
        && descriptor.decorations.is_empty()
        && let Some(&(_, standard, sign)) = STANDARD_SETS
            .iter()
            .find(|(name, _, _)| *name == descriptor.name)
    {
        return Ok(DomainTest::Standard { standard, sign });
    }
    Ok(DomainTest::Custom(set))
}

impl DomainTest {
    /// Whether `e` is provably in the set. Never `true` without proof.
    pub(crate) fn admits(self, ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
        Ok(match self {
            DomainTest::Any => true,
            DomainTest::Standard { standard, sign } => {
                let facts = ctx.facts(e)?;
                facts.domain.shape.is_none()
                    && facts.domain.standard.0 & standard != 0
                    && (sign == 0 || facts.bits.0 & sign != 0)
            }
            DomainTest::Custom(set) => ctx.facts(e)?.domain.custom == Some(set),
        })
    }
}

/// Compiles a rule's pattern side; `variables` gets one entry per
/// placeholder number.
pub(crate) fn compile(
    ctx: &Ctx<'_>,
    functions: Functions,
    e: Expr,
    variables: &mut [Option<Variable>],
) -> Result<Pattern, Error> {
    // Count occurrences, not handles: compiling a shared pattern expands
    // each occurrence. Bound allocation and the separate commutative search.
    let mut remaining = 32_768;
    compile_part(ctx, functions, e, variables, &mut remaining)
}

fn compile_part(
    ctx: &Ctx<'_>,
    functions: Functions,
    e: Expr,
    variables: &mut [Option<Variable>],
    remaining: &mut usize,
) -> Result<Pattern, Error> {
    *remaining = remaining.checked_sub(1).ok_or_else(|| {
        Error::new(
            ErrorKind::InvalidArgument {
                parameter: "pattern".into(),
            },
            "pattern exceeds 32768 parts",
        )
    })?;
    if (*remaining).is_multiple_of(256) {
        ctx.check()?;
    }
    if !ctx.facts(e)?.bits.contains(FactBits::HAS_PATTERN_VARIABLE) {
        return Ok(Pattern::Literal(e));
    }
    if let Some(placeholder) = variable::read(ctx, functions, e) {
        let index = placeholder.slot(ctx).ok_or_else(unsupported)?;
        let entry = variables.get_mut(index as usize).ok_or_else(unsupported)?;
        if entry.is_none() {
            let domain = match placeholder.domain {
                Some(set) => domain_test(ctx, set)?,
                None => DomainTest::Any,
            };
            let restrict = match placeholder.matches {
                Some(matches) => match ctx.view(matches)? {
                    NodeView::Function(function) => {
                        Some(if Some(function) == ctx.registry().function("matrix") {
                            Restriction::Matrix
                        } else {
                            Restriction::Head(function)
                        })
                    }
                    _ => return Err(unsupported()),
                },
                None => None,
            };
            *entry = Some(Variable {
                domain,
                restrict,
                default: placeholder.default,
                minimum: placeholder.minimum,
            });
        }
        return Ok(Pattern::Variable(index));
    }
    match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } => {
            let properties = ctx
                .registry()
                .function_descriptor(function)
                .map(|d| d.properties)
                .unwrap_or_default();
            let kind = match (properties.commutativity, properties.associative) {
                (Commutativity::Never, true) => CallKind::AssociativeOrdered,
                (Commutativity::Never, false) => CallKind::Ordered,
                (_, true) => CallKind::AssociativeCommutative,
                (_, false) => CallKind::Commutative,
            };
            let mut compiled = Vec::with_capacity(arguments.len());
            for &argument in arguments {
                compiled.push(compile_part(
                    ctx, functions, argument, variables, remaining,
                )?);
            }
            Ok(Pattern::Call {
                function,
                kind: if compiled.iter().any(|p| minimum(p, variables).is_some()) {
                    CallKind::SequenceOrdered
                } else {
                    kind
                },
                arguments: compiled.into_boxed_slice(),
            })
        }
        NodeView::Apply { head, arguments } => {
            let head = Box::new(compile_part(ctx, functions, head, variables, remaining)?);
            let mut compiled = Vec::with_capacity(arguments.len());
            for &argument in arguments {
                compiled.push(compile_part(
                    ctx, functions, argument, variables, remaining,
                )?);
            }
            Ok(Pattern::Apply {
                head,
                arguments: compiled.into_boxed_slice(),
            })
        }
        _ => Err(unsupported()),
    }
}

fn unsupported() -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: "pattern".into(),
        },
        "placeholders inside guards or lambdas are not supported in patterns yet",
    )
}

/// The sequence zero/one bound for a call argument, if it is a sequence.
pub(super) fn minimum(p: &Pattern, variables: &[Option<Variable>]) -> Option<u8> {
    match p {
        Pattern::Variable(index) => variables[*index as usize].as_ref()?.minimum,
        _ => None,
    }
}

/// Whether pattern argument `p` may be absent (a placeholder with a default).
pub(crate) fn optional(p: &Pattern, variables: &[Variable]) -> bool {
    matches!(p, Pattern::Variable(index) if variables[*index as usize].default.is_some())
}

/// The number of arguments that cannot be absent.
pub(crate) fn mandatory(arguments: &[Pattern], variables: &[Variable]) -> usize {
    arguments
        .iter()
        .filter(|argument| !optional(argument, variables))
        .count()
}

/// Whether a call pattern can match a subject that is not a call of its
/// function: an ordered call with defaults collapses onto its one other
/// argument, and an associative call with fewer than two arguments that
/// must be present matches a single term.
pub(crate) fn skippable(arguments: &[Pattern], kind: CallKind, variables: &[Variable]) -> bool {
    let mandatory = mandatory(arguments, variables);
    match kind {
        CallKind::SequenceOrdered => false,
        CallKind::Ordered | CallKind::AssociativeOrdered => mandatory == 1 && arguments.len() > 1,
        CallKind::Commutative => false,
        CallKind::AssociativeCommutative => mandatory < 2,
    }
}
