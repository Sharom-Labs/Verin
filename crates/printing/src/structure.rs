//! Structure shared by every form: looking through holds and pending
//! values, splitting a product into sign, numerator, and denominator, and
//! the printing order of a sum's terms.

use std::ops::Range;

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, Integer, NodeView};

use crate::numbers::{is_negative, is_one, small};

/// Reusable buffers, used as stacks so nested sums and products share them
/// without allocating per node.
#[derive(Default)]
pub(crate) struct Scratch {
    pub(crate) factors: Vec<Expr>,
    pub(crate) terms: Vec<(i64, Expr)>,
}

/// The node behind `e`: pending values are forced, and holds are looked
/// through when `transparent`.
pub(crate) fn resolve<'w>(
    ctx: &Ctx<'w>,
    mut e: Expr,
    transparent: bool,
) -> Result<(Expr, NodeView<'w>), Error> {
    loop {
        match ctx.view(e)? {
            NodeView::Pending(_) => e = ctx.force(e)?,
            NodeView::Call {
                function,
                arguments: [inner],
            } if transparent && function == BuiltinFunction::Hold.id() => e = *inner,
            view => return Ok((e, view)),
        }
    }
}

/// `Some(true)` for a negative number, `Some(false)` for another number.
pub(crate) fn number_sign(view: &NodeView<'_>) -> Option<bool> {
    match view {
        NodeView::Integer(value) => Some(is_negative(value)),
        NodeView::Rational(value) => Some(is_negative(value.numerator())),
        _ => None,
    }
}

/// True for a power whose exponent is a negative number: it prints in a
/// denominator, `x^-2` as `1/x²`.
pub(crate) fn is_reciprocal(
    ctx: &Ctx<'_>,
    view: &NodeView<'_>,
    transparent: bool,
) -> Result<bool, Error> {
    if let NodeView::Call {
        function,
        arguments: [_, exponent],
    } = view
        && *function == BuiltinFunction::Power.id()
    {
        let (_, exponent) = resolve(ctx, *exponent, transparent)?;
        return Ok(number_sign(&exponent) == Some(true));
    }
    Ok(false)
}

/// A product as printed: `-` sign, numerator, `/`, denominator.
pub(crate) struct Product<'w> {
    pub(crate) negative: bool,
    /// The coefficient's numerator magnitude, unless it is one.
    pub(crate) numerator_coefficient: Option<&'w Integer>,
    /// The coefficient's denominator, unless it is one.
    pub(crate) denominator_coefficient: Option<&'w Integer>,
    /// Factors printed as they are, in `Scratch::factors`.
    pub(crate) numerator: Range<usize>,
    /// Powers with negative exponents, printed with the exponent negated.
    pub(crate) denominator: Range<usize>,
}

impl Product<'_> {
    pub(crate) fn has_denominator(&self) -> bool {
        self.denominator_coefficient.is_some() || !self.denominator.is_empty()
    }

    pub(crate) fn numerator_count(&self) -> usize {
        self.numerator.len() + usize::from(self.numerator_coefficient.is_some())
    }

    pub(crate) fn denominator_count(&self) -> usize {
        self.denominator.len() + usize::from(self.denominator_coefficient.is_some())
    }
}

/// Splits `factors` (a product's arguments, or a single reciprocal power).
/// Only a leading number is a coefficient; the caller truncates
/// `scratch.factors` back to `numerator.start` when done.
pub(crate) fn split_product<'w>(
    ctx: &Ctx<'w>,
    factors: &[Expr],
    transparent: bool,
    scratch: &mut Scratch,
) -> Result<Product<'w>, Error> {
    let mut product = Product {
        negative: false,
        numerator_coefficient: None,
        denominator_coefficient: None,
        numerator: 0..0,
        denominator: 0..0,
    };
    let mut rest = factors;
    if let Some((&first, tail)) = factors.split_first() {
        let (_, view) = resolve(ctx, first, transparent)?;
        let coefficient = match view {
            NodeView::Integer(value) => Some((value, None)),
            NodeView::Rational(value) => Some((value.numerator(), Some(value.denominator()))),
            _ => None,
        };
        if let Some((numerator, denominator)) = coefficient {
            product.negative = is_negative(numerator);
            product.numerator_coefficient = (!is_one(numerator)).then_some(numerator);
            product.denominator_coefficient = denominator;
            rest = tail;
        }
    }
    let start = scratch.factors.len();
    let mut reciprocals = 0;
    for &factor in rest {
        let (_, view) = resolve(ctx, factor, transparent)?;
        if is_reciprocal(ctx, &view, transparent)? {
            reciprocals += 1;
        } else {
            scratch.factors.push(factor);
        }
    }
    let middle = scratch.factors.len();
    // A second pass only when there is a denominator.
    if reciprocals > 0 {
        for &factor in rest {
            let (_, view) = resolve(ctx, factor, transparent)?;
            if is_reciprocal(ctx, &view, transparent)? {
                scratch.factors.push(factor);
            }
        }
    }
    product.numerator = start..middle;
    product.denominator = middle..scratch.factors.len();
    Ok(product)
}

/// True for a term a sum prints after ` - `: a negative number, `-∞`, or a
/// product with a negative leading coefficient.
pub(crate) fn is_negative_term(
    ctx: &Ctx<'_>,
    term: Expr,
    transparent: bool,
) -> Result<bool, Error> {
    let (_, view) = resolve(ctx, term, transparent)?;
    if let Some(sign) = number_sign(&view) {
        return Ok(sign);
    }
    if let NodeView::Call { function, .. } = view
        && function == BuiltinFunction::NegativeInfinity.id()
    {
        return Ok(true);
    }
    if let NodeView::Call {
        function,
        arguments: [first, ..],
    } = view
        && function == BuiltinFunction::Multiply.id()
    {
        let (_, first) = resolve(ctx, *first, transparent)?;
        return Ok(number_sign(&first) == Some(true));
    }
    Ok(false)
}

/// Pushes a sum's terms in printing order onto `scratch.terms`: higher total
/// degree in symbols first, numbers last, otherwise canonical order. So
/// `1 + x + x²` prints as `x² + x + 1`. The caller truncates back to
/// `range.start` when done.
pub(crate) fn order_terms(
    ctx: &Ctx<'_>,
    terms: &[Expr],
    transparent: bool,
    scratch: &mut Scratch,
) -> Result<Range<usize>, Error> {
    let start = scratch.terms.len();
    for &term in terms {
        let key = sort_key(ctx, term, transparent)?;
        scratch.terms.push((key, term));
    }
    // Stable, so equal keys keep canonical order.
    scratch.terms[start..].sort_by_key(|(key, _)| *key);
    Ok(start..scratch.terms.len())
}

/// Order a binary sum without reserving scratch space. As with the
/// stable sort, equal keys keep canonical order.
pub(crate) fn order_pair(
    ctx: &Ctx<'_>,
    a: Expr,
    b: Expr,
    transparent: bool,
) -> Result<[Expr; 2], Error> {
    if sort_key(ctx, a, transparent)? <= sort_key(ctx, b, transparent)? {
        Ok([a, b])
    } else {
        Ok([b, a])
    }
}

/// Smaller prints first.
fn sort_key(ctx: &Ctx<'_>, term: Expr, transparent: bool) -> Result<i64, Error> {
    let (_, view) = resolve(ctx, term, transparent)?;
    if number_sign(&view).is_some() {
        return Ok(i64::MAX);
    }
    let degree = match view {
        NodeView::Call {
            function,
            arguments,
        } if function == BuiltinFunction::Multiply.id() => {
            let mut total: i64 = 0;
            for &factor in arguments {
                total = total.saturating_add(factor_degree(ctx, factor, transparent)?);
            }
            total
        }
        _ => factor_degree_from_view(ctx, view, transparent)?,
    };
    Ok(degree.saturating_neg())
}

/// A symbol counts one, a symbol to an integer power counts the power,
/// anything else zero. Shallow on purpose: printing stays linear.
fn factor_degree(ctx: &Ctx<'_>, factor: Expr, transparent: bool) -> Result<i64, Error> {
    let (_, view) = resolve(ctx, factor, transparent)?;
    factor_degree_from_view(ctx, view, transparent)
}

fn factor_degree_from_view(
    ctx: &Ctx<'_>,
    view: NodeView<'_>,
    transparent: bool,
) -> Result<i64, Error> {
    Ok(match view {
        NodeView::Symbol(_) => 1,
        NodeView::Call {
            function,
            arguments: [base, exponent],
        } if function == BuiltinFunction::Power.id() => {
            let (_, base) = resolve(ctx, *base, transparent)?;
            let (_, exponent) = resolve(ctx, *exponent, transparent)?;
            match (base, exponent) {
                (NodeView::Symbol(_), NodeView::Integer(n)) => small(n).unwrap_or(0),
                _ => 0,
            }
        }
        _ => 0,
    })
}

/// Matrix rows, all of the same nonzero length. Empty matrices use the
/// explicit constructor notation so their shape is not hidden.
pub(crate) fn matrix_rows<'w>(
    ctx: &Ctx<'w>,
    arguments: &'w [Expr],
) -> Result<Option<Vec<&'w [Expr]>>, Error> {
    let mut rows = Vec::with_capacity(arguments.len());
    for &row in arguments {
        match ctx.view(row)? {
            NodeView::Call {
                function,
                arguments: entries,
            } if function == BuiltinFunction::Tuple.id()
                && !entries.is_empty()
                && rows
                    .first()
                    .is_none_or(|first: &&[Expr]| first.len() == entries.len()) =>
            {
                rows.push(entries)
            }
            _ => return Ok(None),
        }
    }
    Ok((!rows.is_empty()).then_some(rows))
}

/// Logical rows of a symmetric matrix stored as a lower triangle.
pub(crate) fn packed_matrix_rows(
    ctx: &Ctx<'_>,
    arguments: &[Expr],
) -> Result<Option<Vec<Vec<Expr>>>, Error> {
    let rows = arguments;
    let mut lower = Vec::with_capacity(rows.len());
    for (i, &row) in rows.iter().enumerate() {
        let NodeView::Call {
            function,
            arguments,
        } = ctx.view(row)?
        else {
            return Ok(None);
        };
        if function != BuiltinFunction::Tuple.id() || arguments.len() != i + 1 {
            return Ok(None);
        }
        lower.push(arguments);
    }
    let n = lower.len();
    (0..n)
        .map(|i| {
            ctx.check()?;
            Ok((0..n).map(|j| lower[i.max(j)][i.min(j)]).collect())
        })
        .collect::<Result<_, Error>>()
        .map(Some)
}

/// The direction code on an unevaluated one-sided limit.
pub(crate) fn approach_side(ctx: &Ctx<'_>, side: Expr) -> Result<Option<&'static str>, Error> {
    Ok(match resolve(ctx, side, true)?.1 {
        NodeView::Integer(n) if small(n) == Some(1) => Some("⁺"),
        NodeView::Integer(n) if small(n) == Some(-1) => Some("⁻"),
        _ => None,
    })
}
