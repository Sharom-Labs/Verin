//! `rational`: rational normalization of a whole arithmetic tree, through
//! the algebra's operations: `cancel` (lowest terms, every cancelled zero
//! kept as a guard) where the tree divides, `factor` where it is a sum
//! without division. The smaller result is proposed.

mod angle_quotient;
mod homogeneous;
mod monic_quotient;
mod residual_zero;
mod separate;
mod trig_quotient;

use verin_kernel::{BuiltinFunction as B, Ctx, Error, ErrorKind, Expr, NodeView, Value};

use super::Tools;
use crate::rewrite::{
    Rewrite, argument_of, arguments_of, factor_slice, integer, is_number, power_parts, product,
    small_integer,
};

pub(crate) fn rational(
    tools: &mut Tools<'_, '_>,
    node: Expr,
    root: bool,
) -> Result<Option<Rewrite>, Error> {
    let ctx = tools.ctx;
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(node)?
    else {
        return Ok(None);
    };
    if function == B::Exp.id() {
        if tools.exploring || !matches!(arguments, [_]) {
            return Ok(None);
        }
        let phase = arguments[0];
        if arguments_of(ctx, phase, B::Multiply.id())?.is_none()
            || crate::size(ctx, phase)? > 40
            || !divides(ctx, phase, &mut 0)?
        {
            return Ok(None);
        }
        // Let ordinary rational cancellation and exponential construction
        // suggest a constant; the independent phase proof checks the pole.
        let propose = || -> Result<Option<Expr>, Error> {
            let normalized = operation(tools, "cancel", phase)?;
            if normalized == phase {
                return Ok(None);
            }
            let expanded = operation(tools, "expand", normalized)?;
            ctx.construct_builtin(B::Exp, &[expanded]).map(Some)
        };
        let output = match propose() {
            Ok(Some(value)) => value,
            Ok(None) => return Ok(None),
            Err(error) if matches!(error.kind, ErrorKind::Undefined { .. }) => return Ok(None),
            Err(error) => return Err(error),
        };
        let value = match ctx.view(output)? {
            NodeView::Guarded { value, .. } => value,
            _ => output,
        };
        if small_integer(ctx, value)? == Some(1)
            && verin_checking::exact_simplification(ctx, node, output)?
        {
            return tools.best(node, vec![Rewrite::new(output, &[])]);
        }
        return Ok(None);
    }
    // A power's exponent is an arithmetic subproblem even when the
    // enclosing power is itself a factor of a larger expression.
    if function == B::Power.id()
        && !tools.exploring
        && let [base, exponent] = arguments
        && let Some(rewrite) = rational_exponent(tools, node, *base, *exponent)?
    {
        return Ok(Some(rewrite));
    }
    if !root {
        return Ok(None);
    }
    let is_sum = function == B::Add.id();
    if !is_sum && function != B::Multiply.id() && function != B::Power.id() {
        return Ok(None);
    }
    if (is_sum || function == B::Multiply.id())
        && !tools.exploring
        && let Some(rewrite) = super::radicals::closed(tools, node)?
    {
        return Ok(Some(rewrite));
    }
    let mut candidates = Vec::new();
    if function == B::Multiply.id()
        && !tools.exploring
        && let Some(shifted) = scaled_shifted_power(ctx, arguments)?
        && let Some(rewrite) = tools.best(node, vec![Rewrite::new(shifted, &[])])?
        && verin_checking::exact_simplification(ctx, node, shifted)?
    {
        return Ok(Some(rewrite));
    }
    if function == B::Multiply.id()
        && arguments.len() == 2
        && !tools.exploring
        && let Some(output) = factor_affine_content(tools, arguments)?
    {
        candidates.push(Rewrite::new(output, &[]));
    }
    if function == B::Multiply.id()
        && !tools.exploring
        && let Some(output) = absorb_scalar(tools, arguments)?
    {
        candidates.push(Rewrite::new(
            output,
            &["Verin.Rules.simplifyScalarDistribute"],
        ));
    }
    if is_sum
        && !tools.exploring
        && let Some(output) = homogeneous::factor(ctx, arguments)?
        && let Some(rewrite) = tools.best(node, vec![Rewrite::new(output, &[])])?
    {
        return Ok(Some(rewrite));
    }
    if (is_sum || function == B::Multiply.id())
        && !tools.exploring
        && let Some(rewrite) = exponential_residual(tools, node)?
    {
        return Ok(Some(rewrite));
    }
    let division = divides(ctx, node, &mut 0)?;
    if is_sum
        && !tools.exploring
        && let Some(rewrite) = residual_zero::prove(tools, node)?
    {
        return Ok(Some(rewrite));
    }
    if (division || is_sum)
        && let Some(rewrite) = circular(tools, node, division)?
    {
        return Ok(Some(rewrite));
    }
    if division {
        if function == B::Multiply.id() {
            if !tools.exploring
                && let Some(rewrite) = monic_quotient::separate(tools, node, arguments)?
            {
                return Ok(Some(rewrite));
            }
            if !tools.exploring
                && let Some(rewrite) = separate::separate(tools, node, arguments)?
            {
                return Ok(Some(rewrite));
            }
            if let Some(output) = cancel_magnitudes(tools, arguments)? {
                candidates.push(Rewrite::new(
                    output,
                    &["Verin.Rules.absMultiply", "Verin.Rules.absRealPower"],
                ));
            }
        }
        candidates.push(Rewrite::new(operation(tools, "cancel", node)?, &[]));
    } else if is_sum && !(tools.measure.is_default() && primitive_affine_sum(ctx, arguments)?) {
        candidates.push(Rewrite::new(operation(tools, "factor", node)?, &[]));
    }
    tools.best(node, candidates)
}

/// A short product containing a fractional sum can cancel in the
/// exponent without any laws for changing a principal power's branch.
fn rational_exponent(
    tools: &mut Tools<'_, '_>,
    input: Expr,
    base: Expr,
    exponent: Expr,
) -> Result<Option<Rewrite>, Error> {
    let ctx = tools.ctx;
    let Some(factors) = arguments_of(ctx, exponent, B::Multiply.id())? else {
        return Ok(None);
    };
    if factors.len() > 6 {
        return Ok(None);
    }
    let mut coupled = false;
    for &factor in factors {
        if let Some(terms) = arguments_of(ctx, factor, B::Add.id())?
            && terms.len() <= 6
            && crate::size(ctx, factor)? <= 24
            && divides(ctx, factor, &mut 0)?
        {
            coupled = true;
            break;
        }
    }
    if !coupled || crate::size(ctx, exponent)? > 32 {
        return Ok(None);
    }
    let normalized = operation(tools, "cancel", exponent)?;
    if normalized == exponent {
        return Ok(None);
    }
    let output = ctx.power(base, normalized)?;
    if tools.size(output)? < tools.size(input)?
        && verin_checking::exact_simplification(ctx, exponent, normalized)?
    {
        return Ok(Some(Rewrite::new(output, &[])));
    }
    Ok(None)
}

fn exponential_residual(tools: &mut Tools<'_, '_>, node: Expr) -> Result<Option<Rewrite>, Error> {
    let Some(output) = verin_checking::checkers::exponential_residual_candidate(tools.ctx, node)?
    else {
        return Ok(None);
    };
    tools.best(node, vec![Rewrite::new(output, &[])])
}

/// Try normalizing a residual before traversing its children. Reading the
/// original exponential phases also avoids rearranging one of them in
/// isolation and hiding the cancellation.
pub(crate) fn root_preflight(
    tools: &mut Tools<'_, '_>,
    node: Expr,
) -> Result<Option<Rewrite>, Error> {
    let ctx = tools.ctx;
    if arguments_of(ctx, node, B::Exp.id())?.is_some() {
        return rational(tools, node, false);
    }
    if let Some(rewrite) = exponential_residual(tools, node)? {
        return Ok(Some(rewrite));
    }
    let size = tools.size(node)?;
    if arguments_of(ctx, node, B::Add.id())?.is_some()
        && let Some(rewrite) = residual_zero::prove(tools, node)?
    {
        return Ok(Some(rewrite));
    }
    if size >= 128
        && let Some(result) = circular(tools, node, divides(ctx, node, &mut 0)?)?
    {
        return Ok(Some(result));
    }
    if size >= 8 && divides(ctx, node, &mut 0)? {
        let candidates =
            verin_checking::checkers::quadratic_quotient_candidates(ctx, node, |quotient| {
                operation(tools, "cancel", quotient)
            })?;
        if let Some(rewrite) = tools.best(
            node,
            candidates
                .into_iter()
                .map(|out| Rewrite::new(out, &[]))
                .collect(),
        )? {
            return Ok(Some(rewrite));
        }
    }
    let Some([first, rest @ ..]) = arguments_of(ctx, node, B::Add.id())? else {
        return Ok(None);
    };
    if !(1..=8).contains(&rest.len()) {
        return Ok(None);
    }
    // A substantial cancellation can otherwise be obscured when child
    // methods choose different spellings of a shared coefficient.
    for &factor in factor_slice(ctx, first)?.iter().take(8) {
        let (_, exponent) = power_parts(ctx, factor)?;
        if let Some(n) = exponent
            && small_integer(ctx, n)? == Some(-1)
        {
            let mut shared = true;
            for term in rest {
                if !factor_slice(ctx, term)?.contains(&factor) {
                    shared = false;
                    break;
                }
            }
            if shared {
                let output = operation(tools, "cancel", node)?;
                return tools.best(node, vec![Rewrite::new(output, &[])]);
            }
        }
    }
    Ok(None)
}

fn circular(
    tools: &mut Tools<'_, '_>,
    node: Expr,
    division: bool,
) -> Result<Option<Rewrite>, Error> {
    if !tools.matching_selected || tools.exploring {
        return Ok(None);
    }
    let result = (|| {
        if division {
            if let Some(rewrite) = angle_quotient::recover(tools, node)? {
                return Ok(Some(rewrite));
            }
            if let Some(rewrite) = trig_quotient::harmonics(tools, node)? {
                return Ok(Some(rewrite));
            }
        }
        trig_quotient::normalize(tools, node, division)
    })();
    match result {
        Ok(Some(rewrite)) if tools.size(rewrite.output)? < tools.size(node)? => Ok(Some(rewrite)),
        Ok(_) => Ok(None),
        Err(error)
            if matches!(
                error.kind,
                ErrorKind::NotPolynomial | ErrorKind::Undefined { .. }
            ) =>
        {
            Ok(None)
        }
        Err(error) => Err(error),
    }
}

/// Move a repeated coefficient to the enclosing product without expanding
/// either factor or invoking the polynomial reader on the whole product.
fn factor_affine_content(tools: &Tools<'_, '_>, factors: &[Expr]) -> Result<Option<Expr>, Error> {
    let ctx = tools.ctx;
    for (i, &factor) in factors.iter().enumerate() {
        super::checkpoint(ctx, i)?;
        if let Some(terms) = arguments_of(ctx, factor, B::Add.id())?
            && let Some((coefficient, x)) = crate::measure::repeated_affine_coefficient(ctx, terms)?
            && ctx.facts(x)?.is_finite_scalar()
        {
            let mut output = factors.to_vec();
            output[i] = ctx.add(x, integer(ctx, 1)?)?;
            output.push(coefficient);
            return Ok(Some(product(ctx, &output)?));
        }
    }
    Ok(None)
}

/// Push an exact scalar into a binomial when both terms already have
/// explicit coefficients. This removes a multiply without duplicating
/// a symbolic factor or expanding the rest of the arithmetic tree.
fn absorb_scalar(tools: &Tools<'_, '_>, factors: &[Expr]) -> Result<Option<Expr>, Error> {
    let ctx = tools.ctx;
    let Some((&scalar, factors)) = factors.split_first() else {
        return Ok(None);
    };
    if !is_number(ctx, scalar)? {
        return Ok(None);
    }
    for (i, &factor) in factors.iter().enumerate() {
        super::checkpoint(ctx, i)?;
        if let Some(&[a, b]) = arguments_of(ctx, factor, B::Add.id())?
            && is_number(ctx, factor_slice(ctx, &a)?[0])?
            && is_number(ctx, factor_slice(ctx, &b)?[0])?
        {
            let scaled = ctx.add(ctx.multiply(scalar, a)?, ctx.multiply(scalar, b)?)?;
            let mut output = factors.to_vec();
            output[i] = scaled;
            return Ok(Some(product(ctx, &output)?));
        }
    }
    Ok(None)
}

/// Rejoin a magnitude quotient for cancellation: Abs(u)/Abs(v) is
/// Abs(u/v), with the same zero-denominator obstruction. Neither the
/// uncombined nor the rejoined form is preferred without actual reduction.
fn cancel_magnitudes(tools: &Tools<'_, '_>, factors: &[Expr]) -> Result<Option<Expr>, Error> {
    let ctx = tools.ctx;
    let mut numerator = None;
    let mut denominator = None;
    for (i, &factor) in factors.iter().enumerate() {
        super::checkpoint(ctx, i)?;
        let (base, exponent) = power_parts(ctx, factor)?;
        let Some(arg) = argument_of(ctx, base, B::Magnitude.id())? else {
            continue;
        };
        match exponent.map(|e| small_integer(ctx, e)).transpose()? {
            None => {
                numerator.get_or_insert((i, arg));
            }
            Some(Some(-1)) => {
                denominator.get_or_insert((i, arg));
            }
            _ => (),
        }
        if numerator.is_some() && denominator.is_some() {
            break;
        }
    }
    let (Some((i, u)), Some((j, v))) = (numerator, denominator) else {
        return Ok(None);
    };
    let quotient = ctx.multiply(u, ctx.power(v, integer(ctx, -1)?)?)?;
    let reduced = operation(tools, "cancel", quotient)?;
    if quotient == reduced {
        return Ok(None);
    }
    let mut out: Vec<_> = factors
        .iter()
        .enumerate()
        .filter_map(|(k, &f)| (k != i && k != j).then_some(f))
        .collect();
    out.push(ctx.construct_builtin(B::Magnitude, &[reduced])?);
    Ok(Some(product(ctx, &out)?))
}

/// A sum of distinct bare generators and integer constants has degree
/// one and content one in the rational factorizer's reading. Factoring
/// reconstructs the same sum: there is no common factor or cancellation.
/// Proof is about the formal reading, not independence of generator values.
fn primitive_affine_sum(ctx: &Ctx<'_>, terms: &[Expr]) -> Result<bool, Error> {
    // Short canonical sums are common. Decline on a longer sum rather than
    // allocating another table or repeating a large part of the reading.
    if terms.len() > 4 {
        return Ok(false);
    }
    let mut keys = [None; 4];
    let mut count = 0;
    for &term in terms {
        let key = match ctx.view(term)? {
            NodeView::Integer(_) => continue,
            NodeView::Symbol(_) => term,
            NodeView::Call { function, .. }
                if function == B::Add.id() || function == B::Multiply.id() =>
            {
                return Ok(false);
            }
            NodeView::Call {
                function,
                arguments: [base, power],
            } if function == B::Power.id() => {
                // In fraction mode the algebra reads an exact root as a
                // generator keyed by its base. Decline other exponents.
                if !matches!(ctx.view(*power)?, NodeView::Rational(q)
                    if q.numerator().to_i64() == Some(1)
                        && q.denominator().to_i64().is_some_and(|n| n > 1 && n <= i64::from(u32::MAX)))
                {
                    return Ok(false);
                }
                *base
            }
            NodeView::Call { function, .. } if function != B::Power.id() => term,
            _ => return Ok(false),
        };
        if keys[..count].contains(&Some(key)) || !ctx.facts(key)?.is_finite_scalar() {
            return Ok(false);
        }
        keys[count] = Some(key);
        count += 1;
    }
    Ok(count != 0)
}

pub(super) fn operation(tools: &Tools<'_, '_>, name: &str, e: Expr) -> Result<Expr, Error> {
    let ctx = tools.ctx;
    let result = ctx
        .call_named(name, &[Value::Expr(e)])
        .and_then(|value| match value {
            Value::Expr(result) => ctx.force(result),
            _ => Ok(e),
        });
    match result {
        // An arithmetic tree can contain atoms the polynomial reader does
        // not admit (for example Gamma at an argument that might be a pole).
        // This proposal is optional; other methods can still simplify it.
        Err(error)
            if matches!(
                error.kind,
                ErrorKind::NotPolynomial | ErrorKind::SolutionNotFound
            ) =>
        {
            Ok(e)
        }
        result => result,
    }
}

/// A rational coefficient can already contain the entire denominator.
/// Move a bounded integral offset into it when the base is a positive
/// literal. The independent checker still certifies the original domain.
fn scaled_shifted_power(ctx: &Ctx<'_>, factors: &[Expr]) -> Result<Option<Expr>, Error> {
    if !(2..=8).contains(&factors.len()) {
        return Ok(None);
    }
    let mut has_coefficient = false;
    for &factor in factors {
        has_coefficient |= is_number(ctx, factor)?;
    }
    if !has_coefficient {
        return Ok(None);
    }
    for (index, &factor) in factors.iter().enumerate() {
        let Some(&[base, exponent]) = arguments_of(ctx, factor, B::Power.id())? else {
            continue;
        };
        let Some(terms) = arguments_of(ctx, exponent, B::Add.id())? else {
            continue;
        };
        let positive_literal = match ctx.view(base)? {
            NodeView::Integer(n) => n.signum() > 0 && n.bit_length() <= 32,
            NodeView::Rational(q) => {
                q.signum() > 0 && q.numerator().bit_length().max(q.denominator().bit_length()) <= 32
            }
            _ => false,
        };
        if terms.len() > 8 || !positive_literal {
            continue;
        }
        for (position, &term) in terms.iter().enumerate() {
            if !small_integer(ctx, term)?.is_some_and(|n| (1..=16).contains(&n.unsigned_abs())) {
                continue;
            }
            let mut residual = terms.to_vec();
            residual.remove(position);
            let variable_power = ctx.power(base, crate::rewrite::sum(ctx, &residual)?)?;
            let mut product_factors = factors.to_vec();
            product_factors[index] = variable_power;
            product_factors.push(ctx.power(base, term)?);
            return product(ctx, &product_factors).map(Some);
        }
    }
    Ok(None)
}

/// Whether a negative integer power occurs in the arithmetic tree.
fn divides(ctx: &Ctx<'_>, e: Expr, visited: &mut usize) -> Result<bool, Error> {
    super::checkpoint(ctx, *visited)?;
    *visited += 1;
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(e)?
    else {
        return Ok(false);
    };
    if function == B::Power.id() {
        return Ok(
            matches!(ctx.view(arguments[1])?, NodeView::Integer(n) if n.is_negative())
                || divides(ctx, arguments[0], visited)?,
        );
    }
    if function == B::Add.id() || function == B::Multiply.id() {
        for &argument in arguments {
            if divides(ctx, argument, visited)? {
                return Ok(true);
            }
        }
    }
    Ok(false)
}
