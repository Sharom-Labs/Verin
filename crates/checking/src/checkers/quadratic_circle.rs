//! Prove an affine reduction of a quadratic on one sine/cosine pair.
//! Read the coefficients from the original factored terms, independently of
//! the producer's expansion and trigonometric reduction.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, Integer, NodeView};

pub(super) fn identity(ctx: &Ctx<'_>, input: Expr, output: Expr) -> Result<bool, Error> {
    let NodeView::Call {
        function,
        arguments: terms,
    } = ctx.view(input)?
    else {
        return Ok(false);
    };
    if function != B::Add.id() || !(2..=8).contains(&terms.len()) {
        return Ok(false);
    }
    let zero = ctx.integer(Integer::ZERO)?;
    let one = ctx.integer(Integer::from_i64(1))?;
    let two = ctx.integer(Integer::from_i64(2))?;
    let mut squares = [(one, zero); 8];
    let mut composite = false;
    for (&term, square_data) in terms.iter().zip(&mut squares) {
        let (mut weight, mut square) = (one, term);
        if let NodeView::Call {
            function,
            arguments: [a, b],
        } = ctx.view(term)?
            && function == B::Multiply.id()
        {
            if literal(ctx, *a)? {
                (weight, square) = (*a, *b);
            } else if literal(ctx, *b)? {
                (weight, square) = (*b, *a);
            }
        }
        let NodeView::Call {
            function,
            arguments: [base, exponent],
        } = ctx.view(square)?
        else {
            return Ok(false);
        };
        if function != B::Power.id() || *exponent != two {
            return Ok(false);
        }
        composite |=
            matches!(ctx.view(*base)?, NodeView::Call { function, .. } if function == B::Add.id());
        *square_data = (weight, *base);
    }
    if !composite {
        return Ok(false);
    }
    let mut reader = Reader {
        ctx,
        zero,
        one,
        angle: None,
    };
    let (mut ss, mut sc, mut cc) = (zero, zero, zero);
    let mut reduced = [zero; 3];
    for &(weight, base) in &squares[..terms.len()] {
        ctx.check()?;
        let Some([k, s, c]) = reader.affine(base)? else {
            return Ok(false);
        };
        let weighted = |value| {
            if weight == one {
                Ok(value)
            } else {
                ctx.multiply(weight, value)
            }
        };
        let square = |a| weighted(ctx.power(a, two)?);
        let product = |a, b| weighted(ctx.multiply(a, b)?);
        if s != zero {
            ss = ctx.add(ss, square(s)?)?;
        }
        if c != zero {
            cc = ctx.add(cc, square(c)?)?;
        }
        if s != zero && c != zero {
            sc = ctx.add(sc, product(s, c)?)?;
        }
        // These are finite numeric coefficients. Only an offset contributes
        // affine terms; do not construct products with a zero coefficient.
        if k != zero {
            reduced[0] = ctx.add(reduced[0], square(k)?)?;
            if s != zero {
                reduced[1] = ctx.add(reduced[1], ctx.multiply(two, product(k, s)?)?)?;
            }
            if c != zero {
                reduced[2] = ctx.add(reduced[2], ctx.multiply(two, product(k, c)?)?)?;
            }
        }
    }
    if sc != zero || ss != cc || reader.angle.is_none() {
        return Ok(false);
    }
    // Equal diagonal coefficients contribute a constant, by sin² + cos² = 1.
    reduced[0] = ctx.add(reduced[0], ss)?;
    Ok(reader.affine(output)? == Some(reduced))
}

struct Reader<'a, 'w> {
    ctx: &'a Ctx<'w>,
    zero: Expr,
    one: Expr,
    angle: Option<Expr>,
}

impl Reader<'_, '_> {
    fn affine(&mut self, e: Expr) -> Result<Option<[Expr; 3]>, Error> {
        let ctx = self.ctx;
        let parts = match ctx.view(e)? {
            NodeView::Call {
                function,
                arguments,
            } if function == B::Add.id() && arguments.len() <= 3 => arguments,
            _ => std::slice::from_ref(&e),
        };
        let mut coefficients = [self.zero; 3];
        for &part in parts {
            let mut coefficient = self.one;
            let mut wave = 0;
            let factors = match ctx.view(part)? {
                NodeView::Call {
                    function,
                    arguments,
                } if function == B::Multiply.id() && arguments.len() <= 4 => arguments,
                _ => std::slice::from_ref(&part),
            };
            for &factor in factors {
                if let NodeView::Call {
                    function,
                    arguments: [u],
                } = ctx.view(factor)?
                    && (function == B::Sin.id() || function == B::Cos.id())
                {
                    if wave != 0 || self.angle.is_some_and(|seen| seen != *u) {
                        return Ok(None);
                    }
                    if self.angle.is_none() {
                        if !total(ctx, *u, &mut 24)? {
                            return Ok(None);
                        }
                        self.angle = Some(*u);
                    }
                    wave = if function == B::Sin.id() { 1 } else { 2 };
                } else if literal(ctx, factor)? || surd(ctx, factor)? {
                    coefficient = ctx.multiply(coefficient, factor)?;
                } else {
                    return Ok(None);
                }
            }
            coefficients[wave] = if coefficients[wave] == self.zero {
                coefficient
            } else {
                ctx.add(coefficients[wave], coefficient)?
            };
        }
        Ok(Some(coefficients))
    }
}

fn literal(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(matches!(
        ctx.view(e)?,
        NodeView::Integer(_) | NodeView::Rational(_)
    ))
}

fn surd(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(
        matches!(ctx.view(e)?, NodeView::Call { function, arguments: [base, exponent] }
        if function == B::Power.id() && literal(ctx, *base)?
            && ctx.facts(*base)?.bits.contains(verin_kernel::FactBits::POSITIVE)
            && matches!(ctx.view(*exponent)?, NodeView::Rational(q)
                if q.numerator().to_i64() == Some(1) && q.denominator().to_i64() == Some(2))),
    )
}

fn total(ctx: &Ctx<'_>, e: Expr, left: &mut usize) -> Result<bool, Error> {
    let Some(remaining) = left.checked_sub(1) else {
        return Ok(false);
    };
    *left = remaining;
    if literal(ctx, e)? {
        return Ok(true);
    }
    let facts = ctx.stored_facts(e)?;
    if !facts.is_finite_scalar() || facts.bits.contains(verin_kernel::FactBits::HAS_SLOT_VALUE) {
        return Ok(false);
    }
    match ctx.view(e)? {
        NodeView::Symbol(_) => Ok(true),
        NodeView::Apply { head, arguments } => {
            // Only an uninterpreted symbol with a declared total function
            // space. Facts about a derived function's range alone are not
            // evidence that dropping the application preserves its domain.
            let NodeView::Symbol(id) = ctx.view(head)? else {
                return Ok(false);
            };
            let Some(domain) = ctx.symbol_definition(id)?.domain else {
                return Ok(false);
            };
            if !matches!(ctx.view(domain)?, NodeView::Call { function, .. }
                if Some(function) == ctx.registry().function("Functions"))
            {
                return Ok(false);
            }
            for &argument in arguments {
                if !total(ctx, argument, left)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        _ => Ok(false),
    }
}
