//! Amplitude derivatives on the central strip and complete parameter derivatives.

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

fn varying(message: &'static str) -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: "expression".into(),
        },
        message,
    )
}

impl Differentiator<'_, '_> {
    pub(super) fn elliptic(&mut self, f: Named, args: &[Expr]) -> Result<Expr, Error> {
        let ctx = self.ctx;
        let minus = ctx.integer(Integer::from_i64(-1))?;
        let (phi, characteristic, m) = parts(f, args);
        if let Some(n) = characteristic
            && (self.mentions(n)? || self.mentions(m)?)
        {
            return Err(varying(
                "the third-kind elliptic derivative requires fixed characteristic and parameter",
            ));
        }
        if let Some(phi) = phi {
            let mut guards = Vec::new();
            conditions(ctx, f, args, &mut guards)?;
            self.definedness.add_conditions(&guards);
            if self.mentions(m)? {
                return Err(varying(
                    "the incomplete elliptic derivative requires a fixed parameter",
                ));
            }
            let dphi = self.argument(phi)?;
            let root = ctx.construct_builtin(B::Sqrt, &[radicand(ctx, Some(phi), m)?])?;
            if let Some(n) = characteristic {
                let den = self.multiply(&[root, radicand(ctx, Some(phi), n)?])?;
                self.cite("Verin.Rules.derivativeEllipticThirdKindAmplitude");
                return self.multiply(&[ctx.power(den, minus)?, dphi]);
            }
            let slope = if f == Named::EllipticFirst {
                self.cite("Verin.Rules.derivativeEllipticFirstKindAmplitude");
                ctx.power(root, minus)?
            } else {
                self.cite("Verin.Rules.derivativeEllipticSecondKindAmplitude");
                root
            };
            return self.multiply(&[slope, dphi]);
        }
        if characteristic.is_some() {
            return Ok(self.zero);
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
}
