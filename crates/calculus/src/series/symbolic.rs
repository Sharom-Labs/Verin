//! Symbolic coefficients as sparse polynomials over the rationals in their
//! atoms (`sin(2)`, `b`, `log(x)`, `√2`, ...): sums of monomials kept
//! expanded and collected, so a coefficient's size is the number of its
//! distinct monomials, never the history of the series arithmetic that made
//! it. Products of expressions built by construction would nest instead
//! (`(cos(2) - sin(2)/18)·sin(2)⁴ + ...`), growing with every term.
//!
//! An atom is any expression that is not a number, a sum, a product, or a
//! natural power of one of those; a negative power is an atom of its own
//! (so `sin(2)⁻¹` keeps the condition `sin(2) ≠ 0` construction gives it).

use std::cmp::Ordering;

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, Integer, NodeView, Rational};

/// Atoms with positive exponents, sorted by handle (an internal order only:
/// printing goes through construction, which orders canonically).
pub(crate) type Monomial = Vec<(Expr, u32)>;

/// A polynomial with at least one non-constant term: nonzero coefficients,
/// distinct monomials sorted by [`compare`].
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Symbolic {
    pub(crate) terms: Vec<(Monomial, Rational)>,
}

/// Natural powers of a sum up to this exponent are multiplied out when read.
const LARGEST_EXPANDED_POWER: u64 = 8;

fn compare(a: &Monomial, b: &Monomial) -> Ordering {
    for (&(x, j), &(y, k)) in a.iter().zip(b) {
        let order = x.to_bits().cmp(&y.to_bits()).then(j.cmp(&k));
        if order != Ordering::Equal {
            return order;
        }
    }
    a.len().cmp(&b.len())
}

fn multiply_monomials(a: &Monomial, b: &Monomial) -> Monomial {
    let mut product = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0, 0);
    while i < a.len() && j < b.len() {
        match a[i].0.to_bits().cmp(&b[j].0.to_bits()) {
            Ordering::Less => {
                product.push(a[i]);
                i += 1;
            }
            Ordering::Greater => {
                product.push(b[j]);
                j += 1;
            }
            Ordering::Equal => {
                product.push((a[i].0, a[i].1.saturating_add(b[j].1)));
                i += 1;
                j += 1;
            }
        }
    }
    product.extend_from_slice(&a[i..]);
    product.extend_from_slice(&b[j..]);
    product
}

/// A polynomial's terms in normal form: sorted, collected, without zeros.
pub(crate) fn collect(
    ctx: &Ctx<'_>,
    mut terms: Vec<(Monomial, Rational)>,
) -> Result<Vec<(Monomial, Rational)>, Error> {
    terms.sort_by(|a, b| compare(&a.0, &b.0));
    let mut collected: Vec<(Monomial, Rational)> = Vec::with_capacity(terms.len());
    for (monomial, c) in terms {
        match collected.last_mut() {
            Some(last) if compare(&last.0, &monomial) == Ordering::Equal => {
                last.1 = last.1.add(&c, ctx.run())?;
            }
            _ => collected.push((monomial, c)),
        }
    }
    collected.retain(|(_, c)| !c.is_zero());
    Ok(collected)
}

/// `a + b` for term lists in normal form.
pub(crate) fn add(
    ctx: &Ctx<'_>,
    a: &[(Monomial, Rational)],
    b: &[(Monomial, Rational)],
) -> Result<Vec<(Monomial, Rational)>, Error> {
    let mut sum = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0, 0);
    while i < a.len() && j < b.len() {
        match compare(&a[i].0, &b[j].0) {
            Ordering::Less => {
                sum.push(a[i].clone());
                i += 1;
            }
            Ordering::Greater => {
                sum.push(b[j].clone());
                j += 1;
            }
            Ordering::Equal => {
                let c = a[i].1.add(&b[j].1, ctx.run())?;
                if !c.is_zero() {
                    sum.push((a[i].0.clone(), c));
                }
                i += 1;
                j += 1;
            }
        }
    }
    sum.extend_from_slice(&a[i..]);
    sum.extend_from_slice(&b[j..]);
    Ok(sum)
}

/// `a · b` for term lists in normal form.
pub(crate) fn multiply(
    ctx: &Ctx<'_>,
    a: &[(Monomial, Rational)],
    b: &[(Monomial, Rational)],
) -> Result<Vec<(Monomial, Rational)>, Error> {
    let mut product = Vec::with_capacity(a.len() * b.len());
    for (m, c) in a {
        ctx.check()?;
        for (n, d) in b {
            product.push((multiply_monomials(m, n), c.multiply(d, ctx.run())?));
        }
    }
    collect(ctx, product)
}

/// `a · q` for a nonzero rational `q`.
pub(crate) fn scale(
    ctx: &Ctx<'_>,
    a: &[(Monomial, Rational)],
    q: &Rational,
) -> Result<Vec<(Monomial, Rational)>, Error> {
    a.iter()
        .map(|(m, c)| Ok((m.clone(), c.multiply(q, ctx.run())?)))
        .collect()
}

/// The constant `q` as a term list.
pub(crate) fn constant(q: Rational) -> Vec<(Monomial, Rational)> {
    if q.is_zero() {
        Vec::new()
    } else {
        vec![(Vec::new(), q)]
    }
}

/// The polynomial of `e` in its atoms.
pub(crate) fn read(ctx: &Ctx<'_>, e: Expr) -> Result<Vec<(Monomial, Rational)>, Error> {
    let atom = || Ok(vec![(vec![(e, 1)], Rational::ONE)]);
    match ctx.view(e)? {
        NodeView::Integer(n) => Ok(constant(Rational::from_integer(n.clone()))),
        NodeView::Rational(q) => Ok(constant(q.clone())),
        NodeView::Call {
            function,
            arguments,
        } => {
            if function == BuiltinFunction::Add.id() {
                let mut terms = Vec::new();
                for &argument in arguments {
                    terms.extend(read(ctx, argument)?);
                }
                return collect(ctx, terms);
            }
            if function == BuiltinFunction::Multiply.id() {
                let mut product = constant(Rational::ONE);
                for &argument in arguments {
                    product = multiply(ctx, &product, &read(ctx, argument)?)?;
                }
                return Ok(product);
            }
            if function == BuiltinFunction::Power.id()
                && let [base, exponent] = arguments
                && let NodeView::Integer(n) = ctx.view(*exponent)?
                && let Some(n) = n.to_i64()
                && n >= 1
            {
                let base_terms = read(ctx, *base)?;
                if let [(monomial, c)] = base_terms.as_slice()
                    && let Ok(k) = u32::try_from(n)
                    && *c == Rational::ONE
                {
                    let monomial = monomial
                        .iter()
                        .map(|&(atom, e)| (atom, e.saturating_mul(k)))
                        .collect();
                    return Ok(vec![(monomial, Rational::ONE)]);
                }
                if n <= LARGEST_EXPANDED_POWER as i64 {
                    let mut power = constant(Rational::ONE);
                    for _ in 0..n {
                        power = multiply(ctx, &power, &base_terms)?;
                    }
                    return Ok(power);
                }
            }
            atom()
        }
        _ => atom(),
    }
}

/// The expression of a term list (by construction, so canonical).
pub(crate) fn to_expr(ctx: &Ctx<'_>, terms: &[(Monomial, Rational)]) -> Result<Expr, Error> {
    let mut sum = Vec::with_capacity(terms.len());
    for (monomial, c) in terms {
        let mut factors = Vec::with_capacity(monomial.len() + 1);
        if *c != Rational::ONE {
            factors.push(ctx.rational(c.clone())?);
        }
        for &(atom, k) in monomial {
            factors.push(if k == 1 {
                atom
            } else {
                ctx.power(atom, ctx.integer(Integer::from_u64(u64::from(k)))?)?
            });
        }
        sum.push(match factors.len() {
            0 => ctx.integer(Integer::ONE)?,
            1 => factors[0],
            _ => ctx.construct_builtin(BuiltinFunction::Multiply, &factors)?,
        });
    }
    match sum.len() {
        0 => ctx.integer(Integer::ZERO),
        1 => Ok(sum[0]),
        _ => ctx.construct_builtin(BuiltinFunction::Add, &sum),
    }
}
