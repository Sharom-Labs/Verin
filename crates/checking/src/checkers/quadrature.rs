//! Certified real quadrature by integrating a Taylor polynomial and
//! enclosing its Lagrange remainder over each panel. No antiderivative
//! (symbolic or otherwise) is consulted.

use verin_arithmetic::{Ball, Dyadic, Integer, Rational, Rounding};
use verin_kernel::{BuiltinFunction as B, Ctx, Error, ErrorKind, Expr, IdMap, IdSet, NodeView};

use super::boxes::ComplexBox;
use super::derivatives::taylor::Taylor;
use super::evaluate::{Evaluation, Evaluator};

/// The admitted heads are smooth on a panel wherever their interval jets
/// succeed. In particular a pole or unresolved branch cut is not a sample
/// to discard. Do not admit arbitrary piecewise or sampled functions here.
fn supported(ctx: &Ctx<'_>, body: Expr, slot: Expr) -> Result<bool, Error> {
    // These registered functions have interval jets in terms of exp. For
    // tanh the jet reciprocal vetoes any box that cannot exclude a pole.
    let hyperbolic = ["sinh", "cosh", "tanh"].map(|name| ctx.registry().function(name));
    let pi = ctx.registry().function("pi");
    let mut stack = vec![body];
    let mut seen = IdSet::default();
    while let Some(e) = stack.pop() {
        if !seen.insert(e) || e == slot {
            continue;
        }
        ctx.check()?;
        match ctx.view(e)? {
            NodeView::Integer(_) | NodeView::Rational(_) => {}
            NodeView::Guarded { value, .. } => stack.push(value),
            NodeView::Call {
                function,
                arguments,
            } if [
                B::Add,
                B::Multiply,
                B::Power,
                B::Exp,
                B::Log,
                B::Sin,
                B::Cos,
            ]
            .iter()
            .any(|op| op.id() == function) =>
            {
                stack.extend_from_slice(arguments)
            }
            NodeView::Call {
                function,
                arguments: [argument],
            } if hyperbolic.contains(&Some(function)) => stack.push(*argument),
            NodeView::Call {
                function,
                arguments: [],
            } if Some(function) == pi => {}
            _ => return Ok(false),
        }
    }
    Ok(true)
}

/// A real enclosure on a finite interval, or no enclosure within the
/// supported smooth class and subdivision budget. The body uses slot 0.
#[doc(hidden)]
pub fn integrate_real(
    ctx: &Ctx<'_>,
    body: Expr,
    a: &Rational,
    b: &Rational,
    bits: u64,
) -> Result<Option<Ball>, Error> {
    let slot = ctx.slot(0)?;
    if !supported(ctx, body, slot)? {
        return Ok(None);
    }
    if a == b {
        return Ok(Some(Ball::from_dyadic(Dyadic::ZERO)));
    }
    let (left, right, reverse) = if a < b { (a, b, false) } else { (b, a, true) };
    let work = bits.saturating_add(24);
    let order = if bits <= 80 { 16 } else { 24 };
    let quadrature = Quadrature {
        ctx,
        body,
        slot,
        order,
        work,
    };
    let two = Rational::from_integer(Integer::from_i64(2));
    let tolerance = Dyadic::from_parts(Integer::ONE, 8 - bits as i64)?;
    let mut stack = vec![(left.clone(), right.clone(), 0)];
    let mut total = Ball::from_dyadic(Dyadic::ZERO);
    while let Some((lo, hi, depth)) = stack.pop() {
        ctx.check()?;
        let midpoint = lo.add(&hi, ctx.run())?.divide(&two, ctx.run())?;
        let half = hi.subtract(&midpoint, ctx.run())?;
        if let Some((area, error)) = quadrature.panel(&midpoint, &half)?
            && error <= tolerance
        {
            total = total.add(&area, work)?;
            continue;
        }
        if depth == 9 {
            return Ok(None);
        }
        stack.push((midpoint.clone(), hi, depth + 1));
        stack.push((lo, midpoint, depth + 1));
    }
    Ok(Some(if reverse { total.negate() } else { total }))
}

struct Quadrature<'a, 'w> {
    ctx: &'a Ctx<'w>,
    body: Expr,
    slot: Expr,
    order: usize,
    work: u64,
}

impl Quadrature<'_, '_> {
    fn panel(&self, midpoint: &Rational, half: &Rational) -> Result<Option<(Ball, Dyadic)>, Error> {
        match self.panel_checked(midpoint, half) {
            Err(error)
                if matches!(
                    error.kind,
                    ErrorKind::PrecisionNotReached | ErrorKind::Undefined { .. }
                ) =>
            {
                Ok(None)
            }
            outcome => outcome,
        }
    }

    fn panel_checked(
        &self,
        midpoint: &Rational,
        half: &Rational,
    ) -> Result<Option<(Ball, Dyadic)>, Error> {
        let ctx = self.ctx;
        let work = self.work;
        let point = IdMap::default();
        let exact = Evaluation::Value(super::gaussian::Gaussian::real(midpoint.clone()));
        let center = Ball::from_rational(midpoint, work, ctx.run())?;
        let h = Ball::from_rational(half, work, ctx.run())?;
        let radius = Dyadic::from_rational(
            &half.add(&center.radius().to_rational(), ctx.run())?,
            work,
            Rounding::TowardPositiveInfinity,
            ctx.run(),
        )?
        .0;
        let interval = Evaluation::Approximate(ComplexBox::real(Ball::new(
            center.midpoint().clone(),
            &radius,
        )?));
        let mut evaluator = Evaluator::new(ctx, &point, Some(work), 0).without_function_samples();
        evaluator.bind(self.slot, interval);
        let jet =
            Taylor::new(self.slot, self.order, false).coefficients(&mut evaluator, self.body)?;
        let Some(last) = self.ball(&jet[self.order])? else {
            return Ok(None);
        };
        // For |t| ≤ h, |R(t)| ≤ max |f^(n)/n!| · h^n. This
        // is a bound per unit length, so summing panels keeps the tolerance
        // weighted by their lengths.
        let omitted = last.multiply(
            &h.power(self.order as i64, work, ctx.run())?,
            work,
            ctx.run(),
        )?;
        let error = self.abs_upper(&omitted)?;
        let mut evaluator = Evaluator::new(ctx, &point, Some(work), 0).without_function_samples();
        evaluator.bind(self.slot, exact);
        let jet = Taylor::new(self.slot, self.order - 1, false)
            .coefficients(&mut evaluator, self.body)?;
        let mut average = Ball::new(Dyadic::ZERO, &error)?;
        let mut power = Ball::from_dyadic(Dyadic::ONE);
        let square = h.multiply(&h, work, ctx.run())?;
        for (k, coefficient) in jet.iter().enumerate().step_by(2) {
            let Some(value) = self.ball(coefficient)? else {
                return Ok(None);
            };
            let divisor = Ball::from_dyadic(Dyadic::from_integer(&Integer::from_i64(k as i64 + 1)));
            let term =
                value
                    .multiply(&power, work, ctx.run())?
                    .divide(&divisor, work, ctx.run())?;
            average = average.add(&term, work)?;
            power = power.multiply(&square, work, ctx.run())?;
        }
        let width = h.add(&h, work)?;
        Ok(Some((average.multiply(&width, work, ctx.run())?, error)))
    }

    fn abs_upper(&self, ball: &Ball) -> Result<Dyadic, Error> {
        let (lo, hi) = ball.enclosure();
        Ok(Dyadic::from_rational(
            &lo.abs().max(hi.abs()),
            self.work,
            Rounding::TowardPositiveInfinity,
            self.ctx.run(),
        )?
        .0)
    }

    fn ball(&self, value: &Evaluation) -> Result<Option<Ball>, Error> {
        Ok(match value {
            Evaluation::Value(v) if v.is_real() => {
                Some(Ball::from_rational(&v.real, self.work, self.ctx.run())?)
            }
            Evaluation::Approximate(v) if v.is_real() => Some(v.real.clone()),
            _ => None,
        })
    }
}

/// Integrate an exponential of a concave quadratic (including a linear
/// exponent) over an unbounded path. For each omitted tail, the tangent
/// at its cutoff majorizes the exponent, giving an exponential envelope.
mod improper;
pub use improper::integrate_improper_real;
