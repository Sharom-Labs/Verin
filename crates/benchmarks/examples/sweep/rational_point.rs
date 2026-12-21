//! Evaluate an expanded integer polynomial at an exact rational point
//! without interning a substituted tree or reducing fractions per term.

use std::collections::{BTreeMap, HashMap};

use verin::{BuiltinFunction, Ctx, Error, Expr, Integer, NodeView, Rational};

pub(super) fn evaluate(
    ctx: &Ctx<'_>,
    result: Expr,
    replacements: &[(Expr, Expr)],
) -> Result<Option<Rational>, Error> {
    let mut coordinates = Vec::with_capacity(replacements.len());
    let mut denominator = Integer::ONE;
    for &(symbol, value) in replacements {
        let value = match ctx.view(value)? {
            NodeView::Integer(value) => Rational::from_integer(value.clone()),
            NodeView::Rational(value) => value.clone(),
            _ => return Ok(None),
        };
        let d = value.denominator();
        if d != &Integer::ONE && d != &denominator {
            let gcd = denominator.gcd(d, ctx.run())?;
            let (part, _) = d.divide_floor(&gcd, ctx.run())?;
            denominator.multiply_assign(&part, ctx.run())?;
        }
        coordinates.push((symbol, value));
    }
    let mut values = HashMap::with_capacity(coordinates.len());
    let integral = denominator == Integer::ONE;
    let single = match coordinates.as_slice() {
        [(_, coordinate)] if !integral => Some(coordinate.numerator().clone()),
        _ => None,
    };
    for (symbol, coordinate) in coordinates {
        let value = if single.is_some() {
            // Collect coefficients, not the powers of the scaled coordinate.
            Integer::ONE
        } else if integral {
            coordinate.numerator().clone()
        } else {
            let (scale, _) = denominator.divide_floor(coordinate.denominator(), ctx.run())?;
            coordinate.numerator().multiply(&scale, ctx.run())?
        };
        values.insert(symbol, (value, 1));
    }
    let mut point = Point { ctx, values };
    let terms = match ctx.view(result)? {
        NodeView::Call {
            function,
            arguments,
        } if function == BuiltinFunction::Add.id() => arguments,
        _ => std::slice::from_ref(&result),
    };
    if integral {
        let mut sum = Integer::ZERO;
        for chunk in terms.chunks(4096) {
            ctx.check()?;
            for &term in chunk {
                let Some((value, _)) = point.term::<false>(term)? else {
                    return Ok(None);
                };
                sum = sum.add_owned(value);
            }
        }
        return Ok(Some(Rational::from_integer(sum)));
    }
    // A term of total degree k evaluated at coordinates a_i / d is
    // its value at a_i divided by d^k. Collect the homogeneous parts
    // as integers, then use sparse Horner evaluation and reduce once.
    let mut groups = BTreeMap::<u32, Integer>::new();
    for chunk in terms.chunks(4096) {
        ctx.check()?;
        for &term in chunk {
            let Some((value, degree)) = point.term::<true>(term)? else {
                return Ok(None);
            };
            let group = groups.entry(degree).or_insert(Integer::ZERO);
            *group = std::mem::replace(group, Integer::ZERO).add_owned(value);
        }
    }
    let mut groups = groups.into_iter();
    let Some((mut degree, mut sum)) = groups.next() else {
        return Ok(Some(Rational::ZERO));
    };
    // For one variable, grow the coordinate power alongside the sum
    // instead of allocating and retaining one large integer per monomial.
    if let Some(numerator) = single {
        let mut power = numerator.power(degree, ctx.run())?;
        sum.multiply_assign(&power, ctx.run())?;
        for (next, value) in groups {
            let gap = next - degree;
            let (a, d) = if gap == 1 {
                (numerator.clone(), denominator.clone())
            } else {
                (
                    numerator.power(gap, ctx.run())?,
                    denominator.power(gap, ctx.run())?,
                )
            };
            power.multiply_assign(&a, ctx.run())?;
            sum.multiply_assign(&d, ctx.run())?;
            sum = sum.add_owned(value.multiply(&power, ctx.run())?);
            degree = next;
        }
        return Ok(Some(Rational::new(
            sum,
            denominator.power(degree, ctx.run())?,
            ctx.run(),
        )?));
    }
    for (next, value) in groups {
        sum.multiply_assign(&denominator.power(next - degree, ctx.run())?, ctx.run())?;
        sum = sum.add_owned(value);
        degree = next;
    }
    Ok(Some(Rational::new(
        sum,
        denominator.power(degree, ctx.run())?,
        ctx.run(),
    )?))
}

struct Point<'a, 'w> {
    ctx: &'a Ctx<'w>,
    // Coordinates and their cached powers, with each factor's degree.
    values: HashMap<Expr, (Integer, u32)>,
}

impl Point<'_, '_> {
    fn term<const DEGREE: bool>(&mut self, term: Expr) -> Result<Option<(Integer, u32)>, Error> {
        let view = self.ctx.view(term)?;
        if let NodeView::Call {
            function,
            arguments,
        } = view
            && function == BuiltinFunction::Multiply.id()
        {
            let mut product = Integer::ONE;
            let mut degree = 0u32;
            for &factor in arguments {
                let Some((value, power)) = self.factor(factor, self.ctx.view(factor)?)? else {
                    return Ok(None);
                };
                if DEGREE {
                    let Some(next) = degree.checked_add(power) else {
                        return Ok(None);
                    };
                    degree = next;
                }
                product.multiply_assign(&value, self.ctx.run())?;
            }
            return Ok(Some((product, degree)));
        }
        self.factor(term, view)
    }

    fn factor(
        &mut self,
        factor: Expr,
        view: NodeView<'_>,
    ) -> Result<Option<(Integer, u32)>, Error> {
        match view {
            NodeView::Integer(n) => Ok(Some((n.clone(), 0))),
            NodeView::Symbol(..) => Ok(self.values.get(&factor).cloned()),
            NodeView::Call {
                function,
                arguments: [base, exponent],
            } if function == BuiltinFunction::Power.id() => {
                if let Some(known) = self.values.get(&factor) {
                    return Ok(Some(known.clone()));
                }
                let Some((value, base_degree)) = self.values.get(base) else {
                    return Ok(None);
                };
                let NodeView::Integer(exponent) = self.ctx.view(*exponent)? else {
                    return Ok(None);
                };
                let Some(exponent) = exponent.to_i64().and_then(|n| u32::try_from(n).ok()) else {
                    return Ok(None);
                };
                if exponent == 0 {
                    return Ok(None);
                }
                let Some(degree) = base_degree.checked_mul(exponent) else {
                    return Ok(None);
                };
                let value = (value.power(exponent, self.ctx.run())?, degree);
                self.values.insert(factor, value.clone());
                Ok(Some(value))
            }
            _ => Ok(None),
        }
    }
}
