//! Check a proposed denesting by squaring its output and proving its sign,
//! not by recomputing a candidate from the input's coefficients.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, FactBits, Integer, NodeView, Rational};

pub(super) fn identity(ctx: &Ctx<'_>, input: Expr, output: &[Expr]) -> Result<bool, Error> {
    let NodeView::Call {
        function,
        arguments: [radicand, exponent],
    } = ctx.view(input)?
    else {
        return Ok(false);
    };
    if function != B::Power.id() {
        return Ok(false);
    }
    if !matches!(ctx.view(*exponent)?, NodeView::Rational(q)
        if q.numerator().to_i64() == Some(1) && q.denominator().to_i64() == Some(2))
    {
        return Ok(false);
    }
    let [a, b] = output else {
        return positive_sparse_square(ctx, *radicand, output, *exponent);
    };
    if nested_positive_square(ctx, *radicand, *a, *b, *exponent)?
        || check_closed_quadratic_split(ctx, *radicand, *a, *b, *exponent)?
    {
        return Ok(true);
    }
    let two = ctx.integer(Integer::from_i64(2))?;
    let square_and_sign = |value| -> Result<Option<_>, Error> {
        if !closed_surd_term(ctx, value)? {
            return Ok(None);
        }
        let facts = ctx.facts(value)?;
        let positive = facts.bits.contains(FactBits::POSITIVE | FactBits::ZERO);
        let negative = facts.bits.contains(FactBits::NEGATIVE);
        if !positive && !negative {
            return Ok(None);
        }
        let square = ctx.power(value, two)?;
        let q = match ctx.view(square)? {
            NodeView::Integer(n) => Rational::from_integer(n.clone()),
            NodeView::Rational(q) => q.clone(),
            _ => return Ok(None),
        };
        Ok(Some((square, q, positive)))
    };
    let (Some((aa, qa, pos_a)), Some((bb, qb, pos_b))) =
        (square_and_sign(*a)?, square_and_sign(*b)?)
    else {
        return Ok(false);
    };
    let nonnegative = match (pos_a, pos_b) {
        (true, true) => true,
        (true, false) => qa >= qb,
        (false, true) => qa <= qb,
        (false, false) => false,
    };
    if !nonnegative {
        return Ok(false);
    }
    let cross = ctx.construct_builtin(B::Multiply, &[two, *a, *b])?;
    let square = ctx.construct_builtin(B::Add, &[aa, bb, cross])?;
    // The proposal may have distributed the original closed radicand.
    // Check the squared candidate against the original, not against the
    // producer's expanded expression. The sign check above is essential.
    Ok(square == *radicand
        || (closed_surd_arithmetic(ctx, *radicand, &mut 64)?
            && super::polynomial::same_rational_function(ctx, *radicand, square)?))
}

pub(super) fn principal_composition(
    ctx: &Ctx<'_>,
    input: Expr,
    output: Expr,
) -> Result<bool, Error> {
    let NodeView::Call {
        function,
        arguments: [inner, b],
    } = ctx.view(input)?
    else {
        return Ok(false);
    };
    if function != B::Power.id() {
        return Ok(false);
    }
    let NodeView::Call {
        function,
        arguments: [base, a],
    } = ctx.view(*inner)?
    else {
        return Ok(false);
    };
    if function != B::Power.id() || !super::principal_power_composition(ctx, *base, *a, *b)? {
        return Ok(false);
    }
    Ok(ctx.power(*base, ctx.multiply(*a, *b)?)? == output)
}

pub(super) fn inverse_nested_square(
    ctx: &Ctx<'_>,
    input: Expr,
    output: Expr,
) -> Result<bool, Error> {
    let (
        NodeView::Call {
            function,
            arguments: [base, exponent],
        },
        NodeView::Call {
            function: result,
            arguments: [root, inverse],
        },
    ) = (ctx.view(input)?, ctx.view(output)?)
    else {
        return Ok(false);
    };
    if function != B::Power.id()
        || result != B::Power.id()
        || !matches!(ctx.view(*exponent)?, NodeView::Rational(q) if q.numerator().to_i64() == Some(-1) && q.denominator().to_i64() == Some(2))
        || !matches!(ctx.view(*inverse)?, NodeView::Integer(n) if n.to_i64() == Some(-1))
    {
        return Ok(false);
    }
    let NodeView::Call {
        function,
        arguments: [a, b],
    } = ctx.view(*root)?
    else {
        return Ok(false);
    };
    if function != B::Add.id() {
        return Ok(false);
    }
    let half = ctx.rational(Rational::from_i128_ratio(1, 2)?)?;
    check_closed_quadratic_split(ctx, *base, *a, *b, half)
}

fn check_closed_quadratic_split(
    ctx: &Ctx<'_>,
    base: Expr,
    a: Expr,
    b: Expr,
    half: Expr,
) -> Result<bool, Error> {
    use super::roots::{minimal::area, quotient::reduces_to_zero};
    // Do not use elimination for two elementary rational roots: the
    // ordinary surd check handles those without constructing any tower.
    let mut nested = false;
    let mut radicands = Vec::with_capacity(2);
    let two = ctx.integer(Integer::from_i64(2))?;
    for e in [a, b] {
        if let NodeView::Call {
            function,
            arguments: [r, h],
        } = ctx.view(e)?
            && function == B::Power.id()
            && *h == half
        {
            nested |= matches!(ctx.view(*r)?, NodeView::Call { .. });
            radicands.push(*r);
        } else if matches!(ctx.view(e)?, NodeView::Integer(_) | NodeView::Rational(_)) {
            radicands.push(ctx.power(e, two)?);
        } else {
            return Ok(false);
        }
    }
    if !nested {
        return Ok(false);
    }
    let good = |x| -> Result<bool, Error> {
        Ok(area(ctx, x, 48)?.is_some_and(|q| {
            q.imaginary_lower.is_zero()
                && q.imaginary_upper.is_zero()
                && q.real_lower >= Rational::ZERO
        }))
    };
    if !good(a)? || !good(b)? || !good(base)? {
        return Ok(false);
    }
    let minus = ctx.integer(Integer::from_i64(-1))?;
    let [u, v] = radicands[..] else {
        return Ok(false);
    };
    let cross = ctx.construct_builtin(
        B::Add,
        &[base, ctx.multiply(minus, u)?, ctx.multiply(minus, v)?],
    )?;
    if !good(cross)? {
        return Ok(false);
    }
    let four = ctx.integer(Integer::from_i64(4))?;
    let difference = ctx.add(
        ctx.power(cross, two)?,
        ctx.construct_builtin(B::Multiply, &[minus, four, u, v])?,
    )?;
    reduces_to_zero(ctx, difference)
}

/// A real expanded square has principal root equal to the magnitude of
/// its root. Verify the expansion without trusting the proposed coefficients.
pub(super) fn mixed_square(
    ctx: &Ctx<'_>,
    input: Expr,
    z: Expr,
    magnitude: bool,
) -> Result<bool, Error> {
    let NodeView::Call {
        function,
        arguments: [base, exponent],
    } = ctx.view(input)?
    else {
        return Ok(false);
    };
    if function != B::Power.id()
        || !matches!(ctx.view(*exponent)?, NodeView::Rational(q)
        if q.numerator().to_i64() == Some(1) && q.denominator().to_i64() == Some(2))
    {
        return Ok(false);
    }
    if !matches!(ctx.view(*base)?, NodeView::Call { function, arguments }
        if function == B::Add.id() && (6..=48).contains(&arguments.len()))
    {
        return Ok(false);
    }
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(z)?
    else {
        return Ok(false);
    };
    if function != B::Add.id() || !(3..=12).contains(&arguments.len()) {
        return Ok(false);
    }
    // This affine branch is for a root with a rational constant, not
    // a second attempt to check a failed pure square-class candidate.
    let mut constant = false;
    for &part in arguments {
        if matches!(
            ctx.view(part)?,
            NodeView::Integer(_) | NodeView::Rational(_)
        ) {
            constant = true;
            break;
        }
    }
    if !constant {
        return Ok(false);
    }
    let facts = ctx.facts(z)?;
    if !magnitude && !facts.bits.contains(FactBits::POSITIVE | FactBits::ZERO) {
        return Ok(false);
    }
    let two = ctx.integer(Integer::from_i64(2))?;
    let mut expanded = Vec::with_capacity(arguments.len() * (arguments.len() + 1) / 2);
    let mut left = 96;
    for (i, &a) in arguments.iter().enumerate() {
        ctx.check()?;
        if !total_real_square_term(ctx, a, &mut left)? {
            return Ok(false);
        }
        expanded.push(ctx.power(a, two)?);
        for &b in &arguments[..i] {
            expanded.push(ctx.construct_builtin(B::Multiply, &[two, a, b])?);
        }
    }
    Ok(ctx.construct_builtin(B::Add, &expanded)? == *base)
}

// Finiteness facts alone only describe an expression when it is defined.
// Require a total fragment so expansion cannot silently cancel a pole.
fn total_real_square_term(ctx: &Ctx<'_>, e: Expr, left: &mut usize) -> Result<bool, Error> {
    let Some(rest) = left.checked_sub(1) else {
        return Ok(false);
    };
    *left = rest;
    let children = match ctx.view(e)? {
        NodeView::Integer(_) | NodeView::Rational(_) => return Ok(true),
        NodeView::Symbol(_) => {
            let facts = ctx.facts(e)?;
            return Ok(facts.is_finite_scalar()
                && facts
                    .domain
                    .standard
                    .contains(verin_kernel::StandardDomain::REALS));
        }
        NodeView::Call {
            function,
            arguments,
        } if [B::Add, B::Multiply, B::Sin, B::Cos]
            .iter()
            .any(|b| b.id() == function) =>
        {
            arguments
        }
        NodeView::Call {
            function,
            arguments: [base, exponent],
        } if function == B::Power.id() => {
            let supported = match ctx.view(*exponent)? {
                NodeView::Integer(n) => n.signum() > 0,
                NodeView::Rational(q) => q.signum() > 0 && positive(ctx, *base)?,
                _ => false,
            };
            if !supported {
                return Ok(false);
            }
            return total_real_square_term(ctx, *base, left);
        }
        _ => return Ok(false),
    };
    for &child in children {
        if !total_real_square_term(ctx, child, left)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Independently square a sum of positive rational surds. No square-class
/// support, scale, or search choices from the producer are trusted.
fn positive_sparse_square(
    ctx: &Ctx<'_>,
    radicand: Expr,
    output: &[Expr],
    half: Expr,
) -> Result<bool, Error> {
    if !(3..=32).contains(&output.len()) {
        return Ok(false);
    }
    let one = ctx.integer(Integer::ONE)?;
    let two = ctx.integer(Integer::from_i64(2))?;
    let mut terms = Vec::with_capacity(output.len());
    for &e in output {
        if !positive(ctx, e)? {
            return Ok(false);
        }
        terms.push(match ctx.view(e)? {
            NodeView::Integer(_) | NodeView::Rational(_) => (e, one),
            _ => match simple_root(ctx, e, half)? {
                Some(term) => term,
                None => return Ok(false),
            },
        });
    }
    let mut expanded = Vec::with_capacity(terms.len() * (terms.len() + 1) / 2);
    for (i, &(c, d)) in terms.iter().enumerate() {
        ctx.check()?;
        expanded.push(ctx.construct_builtin(B::Multiply, &[c, c, d])?);
        for &(other, base) in &terms[..i] {
            let radical = ctx.power(ctx.multiply(d, base)?, half)?;
            expanded.push(ctx.construct_builtin(B::Multiply, &[two, c, other, radical])?);
        }
    }
    Ok(ctx.construct_builtin(B::Add, &expanded)? == radicand)
}

/// Total arithmetic of closed, real surds. No division or symbolic
/// functions may disappear when using a value-only polynomial identity.
fn closed_surd_arithmetic(ctx: &Ctx<'_>, e: Expr, left: &mut u32) -> Result<bool, Error> {
    let Some(remaining) = left.checked_sub(1) else {
        return Ok(false);
    };
    *left = remaining;
    if let NodeView::Call {
        function,
        arguments,
    } = ctx.view(e)?
        && (function == B::Add.id() || function == B::Multiply.id())
    {
        for &arg in arguments {
            if !closed_surd_arithmetic(ctx, arg, left)? {
                return Ok(false);
            }
        }
        Ok(true)
    } else {
        closed_surd_term(ctx, e)
    }
}

/// For a positive binomial `a + sqrt(b)`, square both sides after
/// isolating its cross term: `R - a² - b = 2a sqrt(b)`. The two sides
/// must be nonnegative, so this test proves equality, not just equality
/// up to sign. Read only closed real surds and a small expression.
fn nested_positive_square(
    ctx: &Ctx<'_>,
    radicand: Expr,
    a: Expr,
    b: Expr,
    half: Expr,
) -> Result<bool, Error> {
    let root_of_sum = |e| -> Result<Option<(Expr, &[Expr])>, Error> {
        let NodeView::Call {
            function,
            arguments: [inner, exp],
        } = ctx.view(e)?
        else {
            return Ok(None);
        };
        if function != B::Power.id() || *exp != half {
            return Ok(None);
        }
        Ok(match ctx.view(*inner)? {
            NodeView::Call {
                function,
                arguments: parts @ [_, _],
            } if function == B::Add.id() => Some((*inner, parts)),
            _ => None,
        })
    };
    let (a, inner, terms) = if let Some((inner, parts)) = root_of_sum(b)? {
        (a, inner, parts)
    } else if let Some((inner, parts)) = root_of_sum(a)? {
        (b, inner, parts)
    } else {
        return Ok(false);
    };
    if !closed_surd_term(ctx, a)? || !positive(ctx, a)? || !positive(ctx, inner)? {
        return Ok(false);
    }
    for &term in terms {
        if !closed_surd_term(ctx, term)? {
            return Ok(false);
        }
    }
    let NodeView::Call {
        function,
        arguments: outer @ [_, _, _, _],
    } = ctx.view(radicand)?
    else {
        return Ok(false);
    };
    if function != B::Add.id() {
        return Ok(false);
    }
    for &term in outer {
        if !closed_surd_term(ctx, term)? {
            return Ok(false);
        }
    }
    let integer = |n| ctx.integer(Integer::from_i64(n));
    let two = integer(2)?;
    let minus = integer(-1)?;
    let aa = ctx.power(a, two)?;
    if !matches!(ctx.view(aa)?, NodeView::Integer(_) | NodeView::Rational(_)) {
        return Ok(false);
    }
    let cross = ctx.construct_builtin(
        B::Add,
        &[
            radicand,
            ctx.multiply(minus, aa)?,
            ctx.multiply(minus, terms[0])?,
            ctx.multiply(minus, terms[1])?,
        ],
    )?;
    let NodeView::Call {
        function,
        arguments: [left, right],
    } = ctx.view(cross)?
    else {
        return Ok(false);
    };
    if function != B::Add.id() || !positive(ctx, *left)? || !positive(ctx, *right)? {
        return Ok(false);
    }
    let Some((p, x)) = simple_root(ctx, *left, half)? else {
        return Ok(false);
    };
    let Some((q, y)) = simple_root(ctx, *right, half)? else {
        return Ok(false);
    };
    let pp = ctx.multiply(ctx.power(p, two)?, x)?;
    let qq = ctx.multiply(ctx.power(q, two)?, y)?;
    let pq = ctx.construct_builtin(
        B::Multiply,
        &[two, p, q, ctx.power(ctx.multiply(x, y)?, half)?],
    )?;
    let cross_squared = ctx.construct_builtin(B::Add, &[pp, qq, pq])?;
    let factor = ctx.multiply(integer(4)?, aa)?;
    Ok(cross_squared
        == ctx.add(
            ctx.multiply(factor, terms[0])?,
            ctx.multiply(factor, terms[1])?,
        )?)
}

/// Independently distribute a proposed product inside a principal root.
/// Only closed positive surds are admitted, so no domain condition is lost.
/// Exact arithmetic in a closed positive radical fragment. Restrict the
/// input grammar before invoking the algebraic quotient, so this identity
/// cannot erase a denominator pole or replace a symbolic subexpression.
pub(super) fn grouped_field(ctx: &Ctx<'_>, input: Expr, output: Expr) -> Result<bool, Error> {
    use super::roots::quotient::reduces_to_zero;
    let (mut a, mut b) = (input, output);
    if let NodeView::Call {
        function,
        arguments: [base, exp],
    } = ctx.view(input)?
        && function == B::Power.id()
        && matches!(ctx.view(*exp)?, NodeView::Rational(q) if q.numerator().to_i64() == Some(1) && q.denominator().to_i64() == Some(2))
    {
        let NodeView::Call {
            function,
            arguments: [radicand, e],
        } = ctx.view(output)?
        else {
            return Ok(false);
        };
        if function != B::Power.id() || exp != e {
            return Ok(false);
        }
        (a, b) = (*base, *radicand);
    }
    if !matches!(ctx.view(a)?, NodeView::Call { function, arguments } if function == B::Add.id() && arguments.len() >= 4)
    {
        return Ok(false);
    }
    let mut budget = 128;
    if !closed_surd_arithmetic(ctx, a, &mut budget)?
        || !closed_surd_arithmetic(ctx, b, &mut budget)?
    {
        return Ok(false);
    }
    let minus = ctx.integer(Integer::from_i64(-1))?;
    reduces_to_zero(ctx, ctx.add(a, ctx.multiply(minus, b)?)?)
}

pub(super) fn factored_root(ctx: &Ctx<'_>, input: Expr, output: Expr) -> Result<bool, Error> {
    let NodeView::Call {
        function,
        arguments: [base, exponent],
    } = ctx.view(input)?
    else {
        return Ok(false);
    };
    if function != B::Power.id()
        || !matches!(ctx.view(*exponent)?, NodeView::Rational(q)
            if q.numerator().to_i64() == Some(1) && q.denominator().to_i64() == Some(2))
    {
        return Ok(false);
    }
    let NodeView::Call {
        function,
        arguments: [radicand, exp],
    } = ctx.view(output)?
    else {
        return Ok(false);
    };
    if function != B::Power.id() || exp != exponent {
        return Ok(false);
    }
    let NodeView::Call {
        function,
        arguments: [a, b],
    } = ctx.view(*radicand)?
    else {
        return Ok(false);
    };
    if function != B::Multiply.id() {
        return Ok(false);
    }
    let NodeView::Call {
        function: f,
        arguments: left,
    } = ctx.view(*a)?
    else {
        return Ok(false);
    };
    let NodeView::Call {
        function: g,
        arguments: right,
    } = ctx.view(*b)?
    else {
        return Ok(false);
    };
    if f != B::Add.id() || g != B::Add.id() || left.len().saturating_mul(right.len()) > 16 {
        return Ok(false);
    }
    for &term in left.iter().chain(right) {
        if !closed_surd_term(ctx, term)? || !positive(ctx, term)? {
            return Ok(false);
        }
    }
    let mut expanded = Vec::with_capacity(left.len() * right.len());
    for &x in left {
        for &y in right {
            expanded.push(ctx.multiply(x, y)?);
        }
    }
    Ok(ctx.construct_builtin(B::Add, &expanded)? == *base)
}

fn positive(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(ctx.facts(e)?.bits.contains(FactBits::POSITIVE))
}

/// Coefficient and positive rational radicand; integers are not radicals.
fn simple_root(ctx: &Ctx<'_>, term: Expr, half: Expr) -> Result<Option<(Expr, Expr)>, Error> {
    let rational = |e| -> Result<bool, Error> {
        Ok(matches!(
            ctx.view(e)?,
            NodeView::Integer(_) | NodeView::Rational(_)
        ))
    };
    let (c, root) = match ctx.view(term)? {
        NodeView::Call {
            function,
            arguments: [c, root],
        } if function == B::Multiply.id() && rational(*c)? => (*c, *root),
        NodeView::Call {
            function,
            arguments: [root, c],
        } if function == B::Multiply.id() && rational(*c)? => (*c, *root),
        _ => (ctx.integer(Integer::from_i64(1))?, term),
    };
    Ok(match ctx.view(root)? {
        NodeView::Call {
            function,
            arguments: [x, power],
        } if function == B::Power.id() && *power == half && rational(*x)? && positive(ctx, *x)? => {
            Some((c, *x))
        }
        _ => None,
    })
}

/// Confirm a proposed reciprocal by distributively multiplying it back.
/// Positive square roots multiply to the root of the product, so each
/// product term is normalized before cancellation. No norm or proposed
/// choice of field generators is trusted by this check.
pub(super) fn inverse_identity(ctx: &Ctx<'_>, input: Expr, output: Expr) -> Result<bool, Error> {
    let NodeView::Call {
        function,
        arguments: [denominator, exponent],
    } = ctx.view(input)?
    else {
        return Ok(false);
    };
    if function != B::Power.id()
        || !matches!(ctx.view(*exponent)?, NodeView::Integer(n) if n.to_i64() == Some(-1))
    {
        return Ok(false);
    }
    let NodeView::Call {
        function,
        arguments: source,
    } = ctx.view(*denominator)?
    else {
        return Ok(false);
    };
    if function != B::Add.id() || source.len() > 32 {
        return Ok(false);
    }
    let one = ctx.integer(Integer::ONE)?;
    let scaled_sum = |scale: Expr, value: Expr| -> Result<Option<(Expr, Expr)>, Error> {
        Ok((matches!(
            ctx.view(scale)?,
            NodeView::Integer(_) | NodeView::Rational(_)
        ) && matches!(ctx.view(value)?, NodeView::Call { function, .. } if function == B::Add.id()))
        .then_some((scale, value)))
    };
    let (scale, value) = match ctx.view(output)? {
        NodeView::Call {
            function,
            arguments: [a, b],
        } if function == B::Multiply.id() => scaled_sum(*a, *b)?
            .or(scaled_sum(*b, *a)?)
            .unwrap_or((one, output)),
        _ => (one, output),
    };
    let target = match ctx.view(value)? {
        NodeView::Call {
            function,
            arguments,
        } if function == B::Add.id() => arguments,
        _ => std::slice::from_ref(&value),
    };
    if target.len() > 32 {
        return Ok(false);
    }
    let half = ctx.rational(Rational::new(
        Integer::ONE,
        Integer::from_i64(2),
        ctx.run(),
    )?)?;
    let read = |terms: &[Expr]| -> Result<Option<Vec<_>>, Error> {
        let mut result = Vec::with_capacity(terms.len());
        for &term in terms {
            if matches!(
                ctx.view(term)?,
                NodeView::Integer(_) | NodeView::Rational(_)
            ) {
                result.push((term, one));
            } else if let Some(pair) = simple_root(ctx, term, half)? {
                result.push(pair);
            } else {
                return Ok(None);
            }
        }
        Ok(Some(result))
    };
    let (Some(a), Some(b)) = (read(source)?, read(target)?) else {
        return Ok(false);
    };
    let mut products = Vec::with_capacity(a.len() * b.len());
    for (ac, ar) in a {
        ctx.check()?;
        for &(bc, br) in &b {
            let root = ctx.power(ctx.multiply(ar, br)?, half)?;
            products.push(ctx.construct_builtin(B::Multiply, &[ac, bc, root])?);
        }
    }
    Ok(ctx.multiply(ctx.construct_builtin(B::Add, &products)?, scale)? == one)
}

/// A real rational or a rational multiple of the positive root of a
/// positive rational. These leaves are defined everywhere.
fn closed_surd_term(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    let rational = |value| -> Result<bool, Error> {
        Ok(matches!(
            ctx.view(value)?,
            NodeView::Integer(_) | NodeView::Rational(_)
        ))
    };
    if rational(e)? {
        return Ok(true);
    }
    let radical = match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments: [a, b],
        } if function == B::Multiply.id() => {
            if rational(*a)? {
                *b
            } else if rational(*b)? {
                *a
            } else {
                return Ok(false);
            }
        }
        _ => e,
    };
    let NodeView::Call {
        function,
        arguments: [base, exponent],
    } = ctx.view(radical)?
    else {
        return Ok(false);
    };
    Ok(function == B::Power.id()
        && matches!(ctx.view(*exponent)?, NodeView::Rational(q)
            if q.numerator().to_i64() == Some(1) && q.denominator().to_i64() == Some(2))
        && rational(*base)?
        && ctx.facts(*base)?.bits.contains(FactBits::POSITIVE))
}

/// Combine a quotient of principal square roots over atomic bases of
/// known sign: the numerator is nonnegative and the denominator positive.
/// Atomicity prevents a sign fact on a partial expression from erasing
/// its domain when the quotient is constructed.
pub fn square_root_quotient(ctx: &Ctx<'_>, factors: &[Expr]) -> Result<Option<Expr>, Error> {
    if !(2..=12).contains(&factors.len()) {
        return Ok(None);
    }
    let mut numerator = None;
    let mut denominator = None;
    for (j, &factor) in factors.iter().enumerate() {
        let NodeView::Call {
            function,
            arguments: [base, exponent],
        } = ctx.view(factor)?
        else {
            continue;
        };
        if function != B::Power.id() {
            continue;
        }
        let NodeView::Rational(q) = ctx.view(*exponent)? else {
            continue;
        };
        if q.denominator().to_i64() != Some(2)
            || !matches!(
                ctx.view(*base)?,
                NodeView::Integer(_)
                    | NodeView::Rational(_)
                    | NodeView::Symbol(_)
                    | NodeView::Call { arguments: [], .. }
            )
        {
            continue;
        }
        let facts = ctx.facts(*base)?;
        if !facts.is_finite_scalar() {
            continue;
        }
        match q.numerator().to_i64() {
            Some(1) if facts.bits.contains(FactBits::NONNEGATIVE) => {
                numerator = Some((j, *base, *exponent))
            }
            Some(-1) if facts.bits.contains(FactBits::POSITIVE) => denominator = Some((j, *base)),
            _ => (),
        }
    }
    let (Some((j, a, half)), Some((k, b))) = (numerator, denominator) else {
        return Ok(None);
    };
    let mut rest: Vec<_> = factors
        .iter()
        .enumerate()
        .filter_map(|(i, &e)| (i != j && i != k).then_some(e))
        .collect();
    let minus = ctx.integer(Integer::from_i64(-1))?;
    rest.push(ctx.power(ctx.multiply(a, ctx.power(b, minus)?)?, half)?);
    ctx.construct_builtin(B::Multiply, &rest).map(Some)
}

pub(super) fn square_root_quotient_step(
    ctx: &Ctx<'_>,
    input: Expr,
    output: Expr,
) -> Result<bool, Error> {
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(input)?
    else {
        return Ok(false);
    };
    Ok(function == B::Multiply.id() && square_root_quotient(ctx, arguments)? == Some(output))
}
/// A principal square root equals a nonnegative real result whose square
/// is the radicand with the same poles. Recover a signed real witness
/// from the result, including products where `abs` has already distributed.
pub(super) fn real_rational_square(
    ctx: &Ctx<'_>,
    input: Expr,
    output: Expr,
) -> Result<bool, Error> {
    let (input, input_guards) = match ctx.view(input)? {
        NodeView::Guarded { value, conditions } => (value, conditions),
        _ => (input, &[][..]),
    };
    let NodeView::Call {
        function,
        arguments: [radicand, exponent],
    } = ctx.view(input)?
    else {
        return Ok(false);
    };
    if function != B::Power.id()
        || !matches!(ctx.view(*exponent)?, NodeView::Rational(q)
            if q.numerator().to_i64() == Some(1) && q.denominator().to_i64() == Some(2))
    {
        return Ok(false);
    }
    let (value, guards) = match ctx.view(output)? {
        NodeView::Guarded { value, conditions } => (value, conditions),
        _ => (output, &[][..]),
    };
    // Laurent recovery produces a quotient, possibly inside a magnitude.
    // Leave ordinary (including affine) polynomial squares to their
    // existing checkers instead of rereading them as rational identities.
    if !reciprocal_spine(ctx, value, &mut 32)? {
        return Ok(false);
    }
    let Some(witness) = signed_witness(ctx, value, &mut 64)? else {
        return Ok(false);
    };
    let squared = ctx.power(witness, ctx.integer(Integer::from_i64(2))?)?;
    // The input's explicit guards restrict the radicand, just as the
    // output's guards restrict the signed witness. Compare both domains.
    super::polynomial::exact_identity(
        ctx,
        ctx.guarded(*radicand, input_guards)?,
        ctx.guarded(squared, guards)?,
    )
}

/// Inspect only multiplicative structure, not summands or wave arguments.
fn reciprocal_spine(ctx: &Ctx<'_>, value: Expr, budget: &mut u8) -> Result<bool, Error> {
    let Some(left) = budget.checked_sub(1) else {
        return Ok(false);
    };
    *budget = left;
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(value)?
    else {
        return Ok(false);
    };
    match arguments {
        [_, n] if function == B::Power.id() => {
            Ok(matches!(ctx.view(*n)?, NodeView::Integer(n) if n.is_negative()))
        }
        [arg] if function == B::Magnitude.id() => reciprocal_spine(ctx, *arg, budget),
        _ if function == B::Multiply.id() => {
            for &arg in arguments {
                if reciprocal_spine(ctx, arg, budget)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        _ => Ok(false),
    }
}

/// If this succeeds, `value = abs(witness)`, including definedness.
/// Products and nonzero integer powers retain that relation even when
/// their factors or bases may vanish: either side inverts at the same poles.
fn signed_witness(ctx: &Ctx<'_>, value: Expr, left: &mut u8) -> Result<Option<Expr>, Error> {
    use verin_kernel::StandardDomain;

    let Some(rest) = left.checked_sub(1) else {
        return Ok(None);
    };
    *left = rest;
    let real = |e| {
        let facts = ctx.facts(e)?;
        Ok::<_, Error>(
            facts.is_finite_scalar() && facts.domain.standard.contains(StandardDomain::REALS),
        )
    };
    match ctx.view(value)? {
        NodeView::Call {
            function,
            arguments: [arg],
        } if function == B::Magnitude.id() => Ok(real(*arg)?.then_some(*arg)),
        NodeView::Call {
            function,
            arguments,
        } if function == B::Multiply.id() => {
            let mut factors = Vec::new();
            for &e in arguments {
                let Some(witness) = signed_witness(ctx, e, left)? else {
                    return Ok(None);
                };
                factors.push(witness);
            }
            ctx.construct_builtin(B::Multiply, &factors).map(Some)
        }
        NodeView::Call {
            function,
            arguments: [base, n],
        } if function == B::Power.id()
            && matches!(ctx.view(*n)?, NodeView::Integer(n) if !n.is_zero()) =>
        {
            if let Some(root) = signed_witness(ctx, *base, left)? {
                return ctx.power(root, *n).map(Some);
            }
            // Even powers of sign-indefinite arguments may already be
            // nonnegative; let the regular facts check decide below.
            nonnegative_real(ctx, value, real(value)?)
        }
        _ => nonnegative_real(ctx, value, real(value)?),
    }
}

fn nonnegative_real(ctx: &Ctx<'_>, value: Expr, real: bool) -> Result<Option<Expr>, Error> {
    Ok((real
        && ctx
            .facts(value)?
            .bits
            .contains(FactBits::NONNEGATIVE | FactBits::POSITIVE | FactBits::ZERO))
    .then_some(value))
}
