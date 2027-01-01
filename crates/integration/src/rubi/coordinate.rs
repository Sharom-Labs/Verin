//! A finite change of basis after direct rule search. When u = a + b xⁿ,
//! xⁿ⁻¹ P(xⁿ) uᵖ dx = P((u-a)/b) uᵖ du/(n b). Expand only the polynomial,
//! never a fractional power of a product. Ask the ordinary rule search for
//! the resulting powers, including the logarithmic resonance.
use super::{Agenda, Rubi};
use crate::build::Builder;
use crate::dependence::Dependence;
use crate::reading::integer_exponent;
use verin_kernel::{BuiltinFunction as F, Error, Expr, NodeView, Truth};

// Bound the expansion independently of the AC search. Coefficients stay
// factored expressions, so their parameter domains are not cancelled away.
const DEGREE: usize = 12;

fn multiply(b: &Builder<'_, '_>, a: &[Expr], c: &[Expr]) -> Result<Vec<Expr>, Error> {
    let mut out = vec![b.integer(0)?; a.len() + c.len() - 1];
    for (i, &x) in a.iter().enumerate() {
        for (j, &y) in c.iter().enumerate() {
            out[i + j] = b.ctx.add(out[i + j], b.ctx.multiply(x, y)?)?;
        }
    }
    Ok(out)
}

pub(super) fn polynomial(
    b: &Builder<'_, '_>,
    dep: &mut Dependence,
    e: Expr,
    fuel: &mut usize,
) -> Result<Option<Vec<Expr>>, Error> {
    if *fuel == 0 {
        return Ok(None);
    }
    *fuel -= 1;
    let ctx = b.ctx;
    if e == b.variable {
        return Ok(Some(vec![b.integer(0)?, b.integer(1)?]));
    }
    if !dep.mentions(ctx, e)? {
        return Ok(ctx.facts(e)?.is_finite_scalar().then(|| vec![e]));
    }
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(e)?
    else {
        return Ok(None);
    };
    let sum = function == F::Add.id();
    if function == F::Power.id() {
        let Some(n) =
            integer_exponent(ctx, arguments[1])?.filter(|n| (1..=DEGREE as i64).contains(n))
        else {
            return Ok(None);
        };
        let Some(base) = polynomial(b, dep, arguments[0], fuel)? else {
            return Ok(None);
        };
        if (base.len() - 1) * n as usize > DEGREE {
            return Ok(None);
        }
        let mut out = base.clone();
        for _ in 1..n {
            out = multiply(b, &out, &base)?;
        }
        return Ok(Some(out));
    }
    if !sum && function != F::Multiply.id() {
        return Ok(None);
    }
    let zero = b.integer(0)?;
    let mut out = vec![if sum { zero } else { b.integer(1)? }];
    for &term in arguments {
        let Some(part) = polynomial(b, dep, term, fuel)? else {
            return Ok(None);
        };
        if sum {
            out.resize(out.len().max(part.len()), zero);
            for (x, y) in out.iter_mut().zip(part) {
                *x = ctx.add(*x, y)?;
            }
        } else {
            if out.len() + part.len() > DEGREE + 2 {
                return Ok(None);
            }
            out = multiply(b, &out, &part)?;
        }
    }
    Ok(Some(out))
}

impl Rubi<'_, '_, '_> {
    // The residual uses the original symbol as a dummy coordinate. Never
    // let a sign, discrete domain or interval assumption on x migrate to u.
    pub(super) fn real_coordinate(&self) -> Result<bool, Error> {
        use verin_kernel::{FactBits, StandardDomain};
        let x = self.variable();
        let facts = self.ctx().facts(x)?;
        if let Some(domain) = facts.domain.custom
            && !matches!(self.ctx().view(domain)?, NodeView::Call{function,arguments:[]} if Some(function)==self.ctx().registry().function("Reals"))
        {
            return Ok(false);
        }
        Ok(matches!(self.ctx().view(x)?, NodeView::Symbol(_))
            && facts.is_finite_scalar()
            && !facts.domain.standard.contains(StandardDomain::RATIONALS)
            && !facts.bits.contains(
                FactBits::POSITIVE
                    | FactBits::NEGATIVE
                    | FactBits::NONZERO
                    | FactBits::NONPOSITIVE
                    | FactBits::NONNEGATIVE
                    | FactBits::ZERO,
            ))
    }

    // None means that the substitution is unavailable, not an instruction
    // to silently assume that the slope is nonzero.
    pub(super) fn split_slope(&self, slope: Expr) -> Result<Option<bool>, Error> {
        let ctx = self.ctx();
        let zero = ctx.integer(verin_kernel::Integer::ZERO)?;
        let nz = ctx.construct_builtin(F::NotEqual, &[slope, zero])?;
        let split = match verin_rewriting::decide_condition(ctx, nz)?
            .where_defined(crate::DOMAIN_IS_ATTACHED)
        {
            Truth::True => false,
            Truth::False => return Ok(None),
            Truth::Unknown | Truth::UnknownWith(_) => !self.nonzero.borrow().contains(&slope),
        };
        if split && self.splits.get() >= crate::operation::DEEPEST_CASE {
            return Ok(None);
        }
        Ok(Some(split))
    }

    pub(super) async fn in_power_coordinate(
        &self,
        agenda: &Agenda,
        f: Expr,
        depth: u32,
    ) -> Result<Option<Expr>, Error> {
        let ctx = self.ctx();
        let NodeView::Call {
            function,
            arguments,
        } = ctx.view(f)?
        else {
            return Ok(None);
        };
        if function != F::Multiply.id() || arguments.len() > DEGREE {
            return Ok(None);
        }
        let b = self.integrator.builder(vec![])?;
        let zero = b.integer(0)?;
        let mut dep = Dependence::new(b.variable);
        let mut fuel = 64;
        let mut coordinate = None;
        let mut poly = vec![b.integer(1)?];
        for &factor in arguments {
            if let NodeView::Call {
                function,
                arguments: &[base, p],
            } = ctx.view(factor)?
                && function == F::Power.id()
                && !dep.mentions(ctx, p)?
                && !integer_exponent(ctx, p)?.is_some_and(|n| n >= 0)
            {
                if coordinate.is_some() || !self.integrator.is_real(p)? {
                    return Ok(None);
                }
                coordinate = Some((base, p));
                continue;
            }
            let Some(part) = polynomial(&b, &mut dep, factor, &mut fuel)? else {
                return Ok(None);
            };
            if poly.len() + part.len() > DEGREE + 2 {
                return Ok(None);
            }
            poly = multiply(&b, &poly, &part)?;
        }
        let Some((u, p)) = coordinate else {
            return Ok(None);
        };
        // Collect an ordinary Laurent polynomial immediately: no change
        // of variable, and the recurrence can otherwise produce a deeply
        // nested primitive too large for the differentiation checker.
        if u != b.variable && !self.last_pass.get() {
            return Ok(None);
        }
        let Some(base) = polynomial(&b, &mut dep, u, &mut fuel)? else {
            return Ok(None);
        };
        let n = base.len() - 1;
        if n == 0 || base[1..n].iter().any(|c| *c != zero) || !self.integrator.is_real(u)? {
            return Ok(None);
        }
        let slope = base[n];
        if slope == zero
            || poly
                .iter()
                .enumerate()
                .any(|(i, c)| *c != zero && !(i + 1).is_multiple_of(n))
        {
            return Ok(None);
        }
        let Some(split) = self.split_slope(slope)? else {
            return Ok(None);
        };
        // Horner shift from xⁿ to (u-a)/b.
        let inverse = ctx.power(slope, b.integer(-1)?)?;
        let affine = [b.multiply(&[b.integer(-1)?, base[0], inverse])?, inverse];
        let mut coefficients = Vec::new();
        for &c in poly.iter().skip(n - 1).step_by(n).rev() {
            if coefficients.is_empty() {
                coefficients.push(c)
            } else {
                coefficients = multiply(&b, &coefficients, &affine)?;
                coefficients[0] = ctx.add(coefficients[0], c)?;
            }
        }
        let mut terms = Vec::new();
        for (k, c) in coefficients.into_iter().enumerate() {
            if c == zero {
                continue;
            }
            let power = ctx.power(b.variable, ctx.add(p, b.integer(k as i64)?)?)?;
            let Some(answer) = agenda.solve(power, depth + 1).await? else {
                return Ok(None);
            };
            let at = verin_rewriting::substitute(ctx, answer, &[(b.variable, u)])?;
            terms.push(ctx.multiply(c, at)?);
        }
        if terms.is_empty() {
            return Ok(None);
        }
        let generic = b.divide(b.add(&terms)?, ctx.multiply(b.integer(n as i64)?, slope)?)?;
        let region = if integer_exponent(ctx, p)?.is_some() {
            F::NotEqual
        } else {
            F::Greater
        };
        let guard = ctx.construct_builtin(region, &[u, zero])?;
        if verin_rewriting::decide_condition(ctx, guard)?.refuted() {
            return Ok(None);
        }
        let generic = ctx.guarded(generic, &[guard])?;
        if split {
            self.split_nonzero(agenda, f, generic, &[slope], depth)
                .await
                .map(Some)
        } else {
            Ok(Some(generic))
        }
    }
}
