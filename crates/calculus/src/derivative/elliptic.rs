//! Amplitude and parameter derivatives on the corresponding elliptic charts.

use verin_kernel::{
    BuiltinFunction as B, Ctx, Error, ErrorKind, Expr, FactBits, Integer, NodeView,
};

use super::{Differentiator, named::Named, parameterized_integrals::member};

fn scalar(ctx: &Ctx<'_>, name: &str, args: &[Expr]) -> Result<Expr, Error> {
    let f = ctx
        .registry()
        .function(name)
        .ok_or_else(|| Error::new(ErrorKind::Internal, format!("{name} is not registered")))?;
    ctx.construct(f, args)
}

fn radicand(ctx: &Ctx<'_>, phi: Option<Expr>, m: Expr) -> Result<Expr, Error> {
    let one = ctx.integer(Integer::ONE)?;
    let minus = ctx.integer(Integer::from_i64(-1))?;
    let a = if let Some(phi) = phi {
        let sin = ctx.construct_builtin(B::Sin, &[phi])?;
        ctx.multiply(m, ctx.power(sin, ctx.integer(Integer::from_i64(2))?)?)?
    } else {
        m
    };
    ctx.add(one, ctx.multiply(minus, a)?)
}

fn pi(ctx: &Ctx<'_>) -> Result<Expr, Error> {
    scalar(ctx, "pi", &[])
}

pub(super) fn value_conditions(
    ctx: &Ctx<'_>,
    f: Named,
    args: &[Expr],
    out: &mut Vec<Expr>,
) -> Result<(), Error> {
    // The second kind has a finite complete endpoint, but it is not
    // differentiable in the parameter there.
    if f == Named::EllipticSecond
        && let &[m] = args
        && matches!(ctx.view(m)?, NodeView::Integer(n) if *n == Integer::ONE)
    {
        return Ok(());
    }
    conditions(ctx, f, args, out)
}

/// The real domain without a cut, where the integral from zero exists for
/// an amplitude of any size. `None` for the complete integrals.
pub(super) fn real_conditions(
    ctx: &Ctx<'_>,
    f: Named,
    args: &[Expr],
) -> Result<Option<Vec<Expr>>, Error> {
    let (Some(phi), characteristic, m) = parts(f, args) else {
        return Ok(None);
    };
    let one = ctx.integer(Integer::ONE)?;
    let mut out = vec![member(ctx, phi, "Reals")?];
    for p in std::iter::once(m).chain(characteristic) {
        out.push(member(ctx, p, "Reals")?);
        out.push(ctx.construct_builtin(B::Less, &[p, one])?);
    }
    Ok(Some(out))
}

fn parts(f: Named, args: &[Expr]) -> (Option<Expr>, Option<Expr>, Expr) {
    match (f, args) {
        (Named::EllipticThird, &[n, m]) => (None, Some(n), m),
        (Named::EllipticThird, &[phi, n, m]) => (Some(phi), Some(n), m),
        (Named::EllipticFirst | Named::EllipticSecond, &[m]) => (None, None, m),
        (Named::EllipticFirst | Named::EllipticSecond, &[phi, m]) => (Some(phi), None, m),
        _ => unreachable!("the function constructor checks the arity"),
    }
}

fn conditions(ctx: &Ctx<'_>, f: Named, args: &[Expr], out: &mut Vec<Expr>) -> Result<(), Error> {
    let (phi, characteristic, m) = parts(f, args);
    let minus = ctx.integer(Integer::from_i64(-1))?;
    if let Some(phi) = phi {
        let half = ctx.power(ctx.integer(Integer::from_i64(2))?, minus)?;
        let half_pi = ctx.multiply(pi(ctx)?, half)?;
        let re = scalar(ctx, "real_part", &[phi])?;
        out.push(ctx.construct_builtin(B::Less, &[re, half_pi])?);
        out.push(ctx.construct_builtin(B::Less, &[ctx.multiply(minus, half_pi)?, re])?);
    }
    for p in std::iter::once(m).chain(characteristic) {
        let d = radicand(ctx, phi, p)?;
        if !ctx.facts(d)?.bits.contains(FactBits::POSITIVE) {
            out.push(ctx.construct_builtin(B::Not, &[member(ctx, d, "NonpositiveReals")?])?);
        }
    }
    Ok(())
}

impl Differentiator<'_, '_> {
    pub(super) fn elliptic(&mut self, f: Named, args: &[Expr]) -> Result<Expr, Error> {
        let ctx = self.ctx;
        let minus = ctx.integer(Integer::from_i64(-1))?;
        let (phi, characteristic, m) = parts(f, args);
        if let Some(n) = characteristic {
            return self.elliptic_third(args, phi, n, m);
        }
        if let Some(phi) = phi {
            let mut guards = Vec::new();
            conditions(ctx, f, args, &mut guards)?;
            self.definedness.add_conditions(&guards);
            let dphi = self.argument(phi)?;
            let root = ctx.construct_builtin(B::Sqrt, &[radicand(ctx, Some(phi), m)?])?;
            let slope = if f == Named::EllipticFirst {
                self.cite("Verin.Rules.derivativeEllipticFirstKindAmplitude");
                ctx.power(root, minus)?
            } else {
                self.cite("Verin.Rules.derivativeEllipticSecondKindAmplitude");
                root
            };
            let amplitude = self.multiply(&[slope, dphi])?;
            if !self.mentions(m)? {
                return Ok(amplitude);
            }
            let dm = self.argument(m)?;
            if dm == self.zero {
                return Ok(amplitude);
            }
            let partial = self.incomplete_parameter_partial(f, phi, m, root)?;
            return ctx.add(amplitude, self.multiply(&[partial, dm])?);
        }
        let dm = self.argument(m)?;
        if dm == self.zero {
            return Ok(self.zero);
        }
        let first = f == Named::EllipticFirst;
        let two = ctx.integer(Integer::from_i64(2))?;
        let eighth = ctx.power(ctx.integer(Integer::from_i64(8))?, minus)?;
        let origin =
            self.multiply(&[if first { self.one } else { minus }, pi(ctx)?, eighth, dm])?;
        let facts = ctx.facts(m)?.bits;
        let at_origin = if first {
            "Verin.Rules.derivativeCompleteEllipticFirstKindAtZero"
        } else {
            "Verin.Rules.derivativeCompleteEllipticSecondKindAtZero"
        };
        if facts.contains(FactBits::ZERO) {
            self.cite(at_origin);
            return Ok(origin);
        }
        // The termwise complete parameter rules are proved on the
        // defining disk, which also excludes the parameter cut.
        let magnitude = ctx.construct_builtin(B::Magnitude, &[m])?;
        self.definedness
            .add_conditions(&[ctx.construct_builtin(B::Less, &[magnitude, self.one])?]);
        self.cite(if first {
            "Verin.Rules.derivativeCompleteEllipticFirstKind"
        } else {
            "Verin.Rules.derivativeCompleteEllipticSecondKind"
        });
        let k = Named::EllipticFirst.call(ctx, &[m])?;
        let e = Named::EllipticSecond.call(ctx, &[m])?;
        let (num, den) = if first {
            let delta = radicand(ctx, None, m)?;
            (
                ctx.add(e, self.multiply(&[minus, delta, k])?)?,
                self.multiply(&[two, m, delta])?,
            )
        } else {
            (ctx.add(e, ctx.multiply(minus, k)?)?, ctx.multiply(two, m)?)
        };
        let away = self.multiply(&[num, ctx.power(den, minus)?, dm])?;
        if facts.contains(FactBits::NONZERO | FactBits::POSITIVE | FactBits::NEGATIVE) {
            return Ok(away);
        }
        self.cite(at_origin);
        let at_zero = ctx.construct_builtin(B::Equal, &[m, self.zero])?;
        let always = ctx.construct_builtin(B::True, &[])?;
        ctx.construct_builtin(B::Piecewise, &[origin, at_zero, away, always])
    }

    fn elliptic_third(
        &mut self,
        args: &[Expr],
        phi: Option<Expr>,
        n: Expr,
        m: Expr,
    ) -> Result<Expr, Error> {
        let ctx = self.ctx;
        let head = Named::EllipticThird;
        let mut guards = Vec::new();
        conditions(ctx, head, args, &mut guards)?;
        self.definedness.add_conditions(&guards);
        let mut result = self.zero;
        if let Some(phi) = phi {
            let dphi = self.argument(phi)?;
            let root = ctx.construct_builtin(B::Sqrt, &[radicand(ctx, Some(phi), m)?])?;
            let den = self.multiply(&[root, radicand(ctx, Some(phi), n)?])?;
            let inverse = ctx.power(den, ctx.integer(Integer::from_i64(-1))?)?;
            self.cite("Verin.Rules.derivativeEllipticThirdKindAmplitude");
            result = self.multiply(&[inverse, dphi])?;
        }
        for (coordinate, argument) in [(1, n), (2, m)] {
            let slope = self.argument(argument)?;
            if slope == self.zero {
                continue;
            }
            // Keep the analytic partial in a form whose enclosure is
            // regular even when the characteristic equals the parameter.
            let id = ctx.registry().function(head.name()).ok_or_else(|| {
                Error::new(ErrorKind::Internal, "elliptic integral is not registered")
            })?;
            let partial = verin_sets::derivative_of::build(
                ctx,
                ctx.function_value(id)?,
                coordinate + usize::from(phi.is_some()),
            )?;
            let applied = ctx.apply(partial, args)?;
            result = ctx.add(result, self.multiply(&[applied, slope])?)?;
        }
        Ok(result)
    }

    /// Differentiate the straight-path primitives on the regular moment
    /// chart. Express the integral using F and E by integrating the
    /// derivative of sin(φ) cos(φ)/sqrt(1-m sin²(φ)).
    fn incomplete_parameter_partial(
        &mut self,
        head: Named,
        phi: Expr,
        m: Expr,
        root: Expr,
    ) -> Result<Expr, Error> {
        let ctx = self.ctx;
        let minus = ctx.integer(Integer::from_i64(-1))?;
        let two = ctx.integer(Integer::from_i64(2))?;
        let quarter = ctx.power(ctx.integer(Integer::from_i64(4))?, minus)?;
        let sine = ctx.construct_builtin(B::Sin, &[phi])?;
        let cosine = ctx.construct_builtin(B::Cos, &[phi])?;
        let sine_square = ctx.power(sine, two)?;
        for argument in [sine_square, ctx.multiply(m, sine_square)?] {
            let magnitude = ctx.construct_builtin(B::Magnitude, &[argument])?;
            self.definedness
                .add_conditions(&[ctx.construct_builtin(B::Less, &[magnitude, self.one])?]);
        }
        let first = head == Named::EllipticFirst;
        let boundary = ctx.multiply(sine, cosine)?;
        let origin = self.multiply(&[
            if first { self.one } else { minus },
            quarter,
            ctx.add(phi, ctx.multiply(minus, boundary)?)?,
        ])?;
        let at_zero = ctx.construct_builtin(B::Equal, &[m, self.zero])?;
        let k = Named::EllipticFirst.call(ctx, &[phi, m])?;
        let e = Named::EllipticSecond.call(ctx, &[phi, m])?;
        let always = ctx.construct_builtin(B::True, &[])?;
        let base_den = ctx.multiply(two, m)?;
        if !first {
            let difference = ctx.add(e, ctx.multiply(minus, k)?)?;
            let regular = ctx.multiply(difference, ctx.power(base_den, minus)?)?;
            return ctx.construct_builtin(B::Piecewise, &[origin, at_zero, regular, always]);
        }
        let delta = radicand(ctx, None, m)?;
        let numerator = ctx.add(
            ctx.add(e, self.multiply(&[minus, delta, k])?)?,
            self.multiply(&[minus, m, boundary, ctx.power(root, minus)?])?,
        )?;
        let regular = ctx.multiply(numerator, ctx.power(ctx.multiply(base_den, delta)?, minus)?)?;
        // At m=1 the partial is the primitive of sin²(φ)/(2 cos³(φ)).
        // Keeping F in this primitive preserves its branch and normalization.
        let one_minus_square = radicand(ctx, Some(phi), self.one)?;
        let sine_over_square = ctx.multiply(sine, ctx.power(one_minus_square, minus)?)?;
        let at_one_value =
            ctx.multiply(quarter, ctx.add(sine_over_square, ctx.multiply(minus, k)?)?)?;
        let at_one = ctx.construct_builtin(B::Equal, &[m, self.one])?;
        ctx.construct_builtin(
            B::Piecewise,
            &[origin, at_zero, at_one_value, at_one, regular, always],
        )
    }
}
