//! The fast path: where the expression is continuous at a finite point,
//! the limit is its value there, found by substitution.
//!
//! Continuity is read from the syntax, node by node, with the branch-cut
//! guards of [derivatives](../../../../docs/design/derivatives.md#branch-cuts-as-built-2026-12-17)
//! evaluated at the point: `log(u)`, `sqrt(u)`, and powers with exponents
//! not known to be integers are continuous where `¬(u(a) ∈
//! NonpositiveReals)` (Mathlib's slit plane, open, so it holds nearby);
//! the inverse functions where their cut expression `w(u(a))` is off the
//! cut; `1/u` and `tan(u)` where `u(a) ≠ 0` and `cos(u(a)) ≠ 0`. Along a
//! real variable a real argument stays on the real line, so `log`, roots,
//! and powers only need `u(a) ≠ 0` (the real-path alternatives).
//!
//! A condition construction decides true is dropped, one it decides false
//! ends the fast path (the general methods take over: one-sided limits
//! onto a cut), and one left undecided (a symbolic point) becomes a
//! condition on the answer, whose otherwise branch is the unevaluated
//! limit. Anything not listed (undefined functions, piecewise values,
//! guards that mention the variable, infinities) ends the fast path.

use verin_kernel::{
    BuiltinFunction, Ctx, Error, Expr, FactBits, IdMap, Integer, NodeView, Rational,
};
use verin_rewriting::substitute_exact;

use crate::derivative::named::{Named, NamedFunctions, one_plus_square};

/// The value at the point and the conditions under which the expression is
/// continuous there, or `None` when continuity is not shown.
pub(crate) fn continuous_value(
    ctx: &Ctx<'_>,
    e: Expr,
    x: Expr,
    a: Expr,
    real_variable: bool,
) -> Result<Option<(Expr, Vec<Expr>)>, Error> {
    let mut walk = Walk {
        ctx,
        x,
        a,
        real_variable,
        named: NamedFunctions::default(),
        seen: IdMap::default(),
        conditions: Vec::new(),
    };
    if !walk.continuous(e)? {
        return Ok(None);
    }
    match super::outcome::attempt(substitute_exact(ctx, e, &[(x, a)])) {
        Ok(Some(value)) => Ok(Some((value, walk.conditions))),
        Ok(None) => Ok(None),
        Err(super::outcome::Stop::Error(error)) => Err(error),
        Err(_) => Ok(None),
    }
}

struct Walk<'c, 'w> {
    ctx: &'c Ctx<'w>,
    x: Expr,
    a: Expr,
    real_variable: bool,
    named: NamedFunctions,
    seen: IdMap<Expr, bool>,
    conditions: Vec<Expr>,
}

/// What a condition construction decided.
enum Decided {
    True,
    False,
    Open(Expr),
}

impl Walk<'_, '_> {
    fn continuous(&mut self, e: Expr) -> Result<bool, Error> {
        if let Some(&known) = self.seen.get(&e) {
            return Ok(known);
        }
        let result = self.node(e)?;
        self.seen.insert(e, result);
        Ok(result)
    }

    fn all(&mut self, arguments: &[Expr]) -> Result<bool, Error> {
        for &argument in arguments {
            if !self.continuous(argument)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn node(&mut self, e: Expr) -> Result<bool, Error> {
        let ctx = self.ctx;
        match ctx.view(e)? {
            NodeView::Integer(_) | NodeView::Rational(_) | NodeView::Symbol(_) => Ok(true),
            NodeView::Call {
                function,
                arguments,
            } => {
                let arguments = arguments.to_vec();
                let is = |builtin: BuiltinFunction| function == builtin.id();
                if arguments.is_empty() {
                    // Constants (`pi`, `E`, `I`); infinities are not values.
                    return Ok(!(is(BuiltinFunction::Infinity)
                        || is(BuiltinFunction::NegativeInfinity)
                        || is(BuiltinFunction::ComplexInfinity)));
                }
                if !self.all(&arguments)? {
                    return Ok(false);
                }
                if is(BuiltinFunction::Add)
                    || is(BuiltinFunction::Multiply)
                    || is(BuiltinFunction::Tuple)
                    || is(BuiltinFunction::Hold)
                    || is(BuiltinFunction::Exp)
                    || is(BuiltinFunction::Sin)
                    || is(BuiltinFunction::Cos)
                    || is(BuiltinFunction::Magnitude)
                {
                    return Ok(true);
                }
                if is(BuiltinFunction::Power) {
                    return self.power(arguments[0], arguments[1]);
                }
                if is(BuiltinFunction::Log) || is(BuiltinFunction::Sqrt) {
                    return self.off_cut(arguments[0]);
                }
                if is(BuiltinFunction::Tan) {
                    let cosine = ctx.construct_builtin(BuiltinFunction::Cos, &[arguments[0]])?;
                    return self.nonzero(cosine);
                }
                let Some(named) = self.named.of(ctx, function) else {
                    return Ok(false);
                };
                let u = arguments[0];
                match named {
                    Named::Sinh
                    | Named::Cosh
                    | Named::ErrorFunction
                    | Named::ComplementaryErrorFunction
                    | Named::ImaginaryErrorFunction
                    | Named::SineIntegral
                    | Named::HyperbolicSineIntegral
                    | Named::FresnelSine
                    | Named::FresnelCosine
                    | Named::AiryAi
                    | Named::AiryBi => Ok(true),
                    Named::Tanh => {
                        let cosh = Named::Cosh.call(ctx, &[u])?;
                        self.nonzero(cosh)
                    }
                    Named::Arcsin | Named::Arccos | Named::Artanh => {
                        self.function_cut(one_plus_square(ctx, u, -1)?, u)
                    }
                    Named::Arctan | Named::Arsinh => {
                        self.function_cut(one_plus_square(ctx, u, 1)?, u)
                    }
                    Named::Arcosh => {
                        let minus_one = ctx.integer(Integer::from_i64(-1))?;
                        let w = ctx.add(u, minus_one)?;
                        self.function_cut(w, u)
                    }
                    Named::GammaFunction | Named::Polygamma | Named::LogGamma => {
                        self.complete_gamma(named, &arguments)
                    }
                    Named::ZetaFunction if arguments.len() == 1 => self.zeta_regular(u),
                    Named::Polylog if let [z, _] = arguments[..] => {
                        let one = ctx.integer(Integer::ONE)?;
                        let minus_one = ctx.integer(Integer::from_i64(-1))?;
                        let delta = ctx.add(one, ctx.multiply(minus_one, z)?)?;
                        match super::outcome::attempt(self.at_point(delta)) {
                            Ok(Some(value)) => self.require_off_cut(value),
                            Err(super::outcome::Stop::Error(error)) => Err(error),
                            _ => Ok(false),
                        }
                    }
                    Named::Polylog => Ok(false),
                    Named::LambertW if let [z, k] = arguments[..] => self.lambert_regular(z, k),
                    Named::LambertW => Ok(false),
                    Named::Lerch if arguments.len() == 3 => self.lerch_regular(&arguments),
                    Named::Lerch => Ok(false),
                    Named::HankelFirst
                    | Named::HankelSecond
                    | Named::SphericalJ
                    | Named::SphericalY
                    | Named::BesselJ
                    | Named::BesselY
                    | Named::BesselI
                    | Named::BesselK => self.cylindrical_value(named, u, arguments[1]),
                    Named::BetaIncomplete | Named::BetaRegularized => self.beta_regular(&arguments),
                    Named::Hypergeometric | Named::AppellF1 => {
                        self.hypergeometric_regular(named, &arguments)
                    }
                    Named::GeneralizedExponentialIntegral
                    | Named::GammaLower
                    | Named::GammaUpper => self.incomplete_gamma_regular(named, &arguments),
                    Named::JacobiSn
                    | Named::JacobiCn
                    | Named::JacobiDn
                    | Named::JacobiAmplitude => self.jacobi_fixed_parameter(&arguments),
                    Named::ArctanXY
                    | Named::ExponentialIntegral
                    | Named::LogarithmicIntegral
                    | Named::CosineIntegral
                    | Named::HyperbolicCosineIntegral
                    | Named::EllipticFirst
                    | Named::EllipticSecond
                    | Named::EllipticThird
                    | Named::Beta
                    | Named::ZetaFunction => Ok(false),
                }
            }
            _ => Ok(false),
        }
    }

    fn jacobi_fixed_parameter(&mut self, arguments: &[Expr]) -> Result<bool, Error> {
        let &[x, m] = arguments else {
            return Ok(false);
        };
        let ctx = self.ctx;
        if !self.real_variable || !super::outcome::is_real(ctx, x)? {
            return Ok(false);
        }
        // For a fixed rational parameter this real branch is continuous
        // everywhere, including both parameter endpoints. This does not
        // treat a varying parameter as fixed at the point.
        let valid_parameter = match ctx.view(m)? {
            NodeView::Integer(n) => n.is_zero() || *n == Integer::ONE,
            NodeView::Rational(q) => q.signum() >= 0 && *q <= Rational::ONE,
            _ => false,
        };
        Ok(valid_parameter)
    }

    /// Use the analytic interior of the principal charts, not a
    /// substitution across a branch cut or at a lower-parameter pole.
    fn hypergeometric_regular(&mut self, head: Named, args: &[Expr]) -> Result<bool, Error> {
        let ctx = self.ctx;
        let tuple = |arg| {
            Ok::<_, Error>(match ctx.view(arg)? {
                NodeView::Call {
                    function,
                    arguments,
                } if function == BuiltinFunction::Tuple.id() => Some(arguments),
                _ => None,
            })
        };
        let point = |value| super::outcome::attempt(self.at_point(value));
        match (head, args) {
            (Named::Hypergeometric, [z, upper, lower]) => {
                let (Some(upper), Some(lower)) = (tuple(*upper)?, tuple(*lower)?) else {
                    return Ok(false);
                };
                for &parameter in lower {
                    match point(parameter) {
                        Ok(Some(value)) if ctx.facts(value)?.bits.contains(FactBits::POSITIVE) => {}
                        Err(super::outcome::Stop::Error(error)) => return Err(error),
                        _ => return Ok(false),
                    }
                }
                if upper.len() <= lower.len() {
                    return Ok(true);
                }
                if upper.len() > lower.len() + 1 {
                    return Ok(false);
                }
                self.hypergeometric_off_cut(*z)
            }
            (Named::AppellF1, [x, y, _, _, c]) => {
                match point(*c) {
                    Ok(Some(value)) if ctx.facts(value)?.bits.contains(FactBits::POSITIVE) => {}
                    Err(super::outcome::Stop::Error(error)) => return Err(error),
                    _ => return Ok(false),
                }
                Ok(self.hypergeometric_off_cut(*x)? && self.hypergeometric_off_cut(*y)?)
            }
            _ => Ok(false),
        }
    }

    fn hypergeometric_off_cut(&mut self, x: Expr) -> Result<bool, Error> {
        let ctx = self.ctx;
        let x = match super::outcome::attempt(self.at_point(x)) {
            Ok(Some(x)) => x,
            Err(super::outcome::Stop::Error(error)) => return Err(error),
            _ => return Ok(false),
        };
        let one = ctx.integer(Integer::ONE)?;
        let minus = ctx.integer(Integer::from_i64(-1))?;
        self.require_off_cut(ctx.add(one, ctx.multiply(minus, x)?)?)
    }

    /// Incomplete beta is jointly analytic in this positive-shape,
    /// two-slit chart. Do not replace a boundary limit by substitution.
    fn beta_regular(&mut self, arguments: &[Expr]) -> Result<bool, Error> {
        let ctx = self.ctx;
        let [x, a, b] = arguments else {
            return Ok(false);
        };
        for &shape in [a, b] {
            let shape = match super::outcome::attempt(self.at_point(shape)) {
                Ok(Some(shape)) => shape,
                Err(super::outcome::Stop::Error(error)) => return Err(error),
                _ => return Ok(false),
            };
            if !ctx.facts(shape)?.bits.contains(FactBits::POSITIVE) {
                return Ok(false);
            }
        }
        let x = match super::outcome::attempt(self.at_point(*x)) {
            Ok(Some(x)) => x,
            Err(super::outcome::Stop::Error(error)) => return Err(error),
            _ => return Ok(false),
        };
        let one = ctx.integer(Integer::ONE)?;
        let minus = ctx.integer(Integer::from_i64(-1))?;
        let complement = ctx.add(one, ctx.multiply(minus, x)?)?;
        Ok(self.require_off_cut(x)? && self.require_off_cut(complement)?)
    }

    /// The single-valued integer extensions do not need the principal
    /// slit guard. In particular, the real axis left of zero is not a
    /// branch boundary for J_n, I_n, or either spherical integer family.
    fn cylindrical_value(&mut self, head: Named, x: Expr, order: Expr) -> Result<bool, Error> {
        match (head, self.ctx.view(order)?) {
            (Named::BesselJ | Named::BesselI, NodeView::Integer(_)) => return Ok(true),
            (Named::SphericalJ, NodeView::Integer(n)) if n.signum() >= 0 => return Ok(true),
            (Named::SphericalY, NodeView::Integer(n)) if n.signum() >= 0 => {
                return self.nonzero(x);
            }
            _ => {}
        }
        let point = match super::outcome::attempt(self.at_point(x)) {
            Ok(Some(point)) => point,
            Err(super::outcome::Stop::Error(error)) => return Err(error),
            _ => return Ok(false),
        };
        self.require_off_cut(point)
    }

    /// Riemann zeta is continuous away from one. A certified enclosure
    /// can exclude the pole even at a non-rational point such as π.
    fn zeta_regular(&mut self, order: Expr) -> Result<bool, Error> {
        let offset = self.ctx.integer(Integer::from_i64(-1))?;
        let from_pole = self.ctx.add(order, offset)?;
        let value = match super::outcome::attempt(self.at_point(from_pole)) {
            Ok(Some(value)) => value,
            Err(super::outcome::Stop::Error(error)) => return Err(error),
            _ => return Ok(false),
        };
        match self.ctx.view(value)? {
            NodeView::Integer(n) => return Ok(!n.is_zero()),
            NodeView::Rational(q) => return Ok(!q.is_zero()),
            // The ball walker does not certify guards. Keep them in the
            // ordinary continuity condition rather than discarding them.
            NodeView::Guarded { .. } => {}
            _ => match super::outcome::attempt(super::enclosure::enclosed_sign(self.ctx, value)) {
                Ok(Some(Some(_))) => return Ok(true),
                Err(super::outcome::Stop::Error(error)) => return Err(error),
                _ => {}
            },
        }
        self.require_nonzero(value)
    }

    /// Use the common open argument chart. Only a fixed positive integer
    /// shape permits crossing the argument slit in the incomplete gamma
    /// functions; a varying shape could reintroduce the cut nearby.
    fn incomplete_gamma_regular(&mut self, named: Named, args: &[Expr]) -> Result<bool, Error> {
        let &[x, shape] = args else {
            return Ok(false);
        };
        if named != Named::GeneralizedExponentialIntegral
            && matches!(self.ctx.view(shape)?, NodeView::Integer(n) if n.signum() > 0)
        {
            return Ok(true);
        }
        let point = match super::outcome::attempt(self.at_point(x)) {
            Ok(Some(point)) => point,
            Err(super::outcome::Stop::Error(error)) => return Err(error),
            _ => return Ok(false),
        };
        if !self.require_off_cut(point)? {
            return Ok(false);
        }
        if named == Named::GammaLower {
            self.complete_gamma(Named::GammaFunction, &[shape])
        } else {
            Ok(true)
        }
    }

    /// Gamma and its logarithmic derivatives are continuous off their
    /// poles. The analytic log gamma has a slit even along real paths.
    fn complete_gamma(&mut self, named: Named, arguments: &[Expr]) -> Result<bool, Error> {
        let z = match super::outcome::attempt(self.at_point(arguments[0])) {
            Ok(Some(z)) => z,
            Err(super::outcome::Stop::Error(error)) => return Err(error),
            _ => return Ok(false),
        };
        if named == Named::LogGamma {
            return self.require_off_cut(z);
        }
        if named == Named::Polygamma
            && !matches!(self.ctx.view(arguments[1])?, NodeView::Integer(n) if !n.is_negative())
        {
            return Ok(false);
        }
        match self.ctx.view(z)? {
            NodeView::Integer(n) => return Ok(n.signum() > 0),
            NodeView::Rational(q) => return Ok(!q.is_integer() || q.signum() > 0),
            _ => {}
        }
        let mut guards = Vec::new();
        crate::derivative::complete_gamma::conditions(self.ctx, named, &[z], &mut guards)?;
        for guard in guards {
            if !self.require(guard)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Continuity of the two real inverses on their open intervals.
    fn lambert_regular(&mut self, z: Expr, k: Expr) -> Result<bool, Error> {
        let ctx = self.ctx;
        let NodeView::Integer(k) = ctx.view(k)? else {
            return Ok(false);
        };
        let Some(k @ (-1 | 0)) = k.to_i64() else {
            return Ok(false);
        };
        if !self.real_variable || !super::outcome::is_real(ctx, z)? {
            return Ok(false);
        }
        let z = match super::outcome::attempt(self.at_point(z)) {
            Ok(Some(z)) => z,
            Err(super::outcome::Stop::Error(error)) => return Err(error),
            _ => return Ok(false),
        };
        let zero = ctx.integer(Integer::ZERO)?;
        let minus = ctx.integer(Integer::from_i64(-1))?;
        let euler = ctx
            .registry()
            .function("E")
            .expect("registered Euler constant");
        let boundary = ctx.multiply(minus, ctx.power(ctx.construct(euler, &[])?, minus)?)?;
        let delta = ctx.add(z, ctx.multiply(minus, boundary)?)?;
        let sign = match super::outcome::attempt(super::enclosure::enclosed_sign(ctx, delta)) {
            Ok(Some(sign)) => sign,
            Err(super::outcome::Stop::Error(error)) => return Err(error),
            _ => None,
        };
        if let Some(sign) = sign {
            if sign < 1 {
                return Ok(false);
            }
        } else if !self.require(ctx.construct_builtin(BuiltinFunction::Less, &[boundary, z])?)? {
            return Ok(false);
        }
        if k == 0 {
            return Ok(true);
        }
        match ctx.view(z)? {
            NodeView::Integer(n) => Ok(n.is_negative()),
            NodeView::Rational(q) => Ok(q.signum() < 0),
            _ => self.require(ctx.construct_builtin(BuiltinFunction::Less, &[z, zero])?),
        }
    }

    fn lerch_regular(&mut self, arguments: &[Expr]) -> Result<bool, Error> {
        let mut evaluated = Vec::with_capacity(arguments.len());
        for &argument in arguments {
            match super::outcome::attempt(self.at_point(argument)) {
                Ok(Some(value)) => evaluated.push(value),
                Err(super::outcome::Stop::Error(error)) => return Err(error),
                _ => return Ok(false),
            }
        }
        let mut guards = Vec::new();
        crate::derivative::lambert_lerch::conditions(
            self.ctx,
            Named::Lerch,
            &evaluated,
            &mut guards,
        )?;
        for guard in guards {
            if !self.require(guard)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `b^w`.
    fn power(&mut self, base: Expr, exponent: Expr) -> Result<bool, Error> {
        if let NodeView::Integer(n) = self.ctx.view(exponent)? {
            return if n.signum() >= 0 {
                Ok(true)
            } else {
                self.nonzero(base)
            };
        }
        // A varying exponent or one not known to be an integer: the base
        // must stay off the cut (or nonzero on a real path).
        self.off_cut(base)
    }

    /// The value of `u` at the point.
    fn at_point(&self, u: Expr) -> Result<Expr, Error> {
        substitute_exact(self.ctx, u, &[(self.x, self.a)])
    }

    fn decide(&self, condition: Expr) -> Result<Decided, Error> {
        Ok(match self.ctx.view(condition)? {
            NodeView::Call { function, .. } if function == BuiltinFunction::True.id() => {
                Decided::True
            }
            NodeView::Call { function, .. } if function == BuiltinFunction::False.id() => {
                Decided::False
            }
            _ => Decided::Open(condition),
        })
    }

    fn require(&mut self, condition: Expr) -> Result<bool, Error> {
        match self.decide(condition)? {
            Decided::True => Ok(true),
            Decided::False => Ok(false),
            Decided::Open(c) => {
                if !self.conditions.contains(&c) {
                    self.conditions.push(c);
                }
                Ok(true)
            }
        }
    }

    /// `u(a) ≠ 0`.
    fn nonzero(&mut self, u: Expr) -> Result<bool, Error> {
        let value = match super::outcome::attempt(self.at_point(u)) {
            Ok(Some(value)) => value,
            _ => return Ok(false),
        };
        // Relations can remain structural even between exact numbers.
        // A zero here is a singular point, not a conditional continuity
        // answer with an impossible guard masking the other methods.
        match self.ctx.view(value)? {
            NodeView::Integer(n) => return Ok(!n.is_zero()),
            NodeView::Rational(q) => return Ok(!q.is_zero()),
            _ => {}
        }
        self.require_nonzero(value)
    }

    fn require_nonzero(&mut self, value: Expr) -> Result<bool, Error> {
        let zero = self.ctx.integer(Integer::ZERO)?;
        let condition = self
            .ctx
            .construct_builtin(BuiltinFunction::NotEqual, &[value, zero])?;
        self.require(condition)
    }

    /// `¬(u(a) ∈ NonpositiveReals)`, or `u(a) ≠ 0` for a real `u` along a
    /// real variable.
    fn off_cut(&mut self, u: Expr) -> Result<bool, Error> {
        if self.real_variable && super::outcome::is_real(self.ctx, u)? {
            return self.nonzero(u);
        }
        let value = match super::outcome::attempt(self.at_point(u)) {
            Ok(Some(value)) => value,
            _ => return Ok(false),
        };
        self.require_off_cut(value)
    }

    /// `¬(w ∈ NonpositiveReals)` for a value at the point: decided from an
    /// exact number or the value's facts, else kept as a condition.
    fn require_off_cut(&mut self, w: Expr) -> Result<bool, Error> {
        match self.ctx.view(w)? {
            NodeView::Integer(n) => return Ok(n.signum() > 0),
            NodeView::Rational(q) => return Ok(q.signum() > 0),
            _ => {}
        }
        let facts = self.ctx.facts(w)?;
        if facts.bits.contains(FactBits::POSITIVE) {
            return Ok(true);
        }
        if facts.bits.contains(FactBits::NONPOSITIVE) {
            return Ok(false);
        }
        let condition = off_cut_condition(self.ctx, w)?;
        self.require(condition)
    }

    /// The cut `w ∈ (-∞, 0]` of an inverse function of `u`; along a real
    /// variable with `u` real, only `w ≠ 0` (the singular endpoints).
    fn function_cut(&mut self, w: Expr, u: Expr) -> Result<bool, Error> {
        if self.real_variable && super::outcome::is_real(self.ctx, u)? {
            return self.nonzero(w);
        }
        let value = match super::outcome::attempt(self.at_point(w)) {
            Ok(Some(value)) => value,
            _ => return Ok(false),
        };
        self.require_off_cut(value)
    }
}

/// `¬(w ∈ NonpositiveReals)`.
pub(crate) fn off_cut_condition(ctx: &Ctx<'_>, w: Expr) -> Result<Expr, Error> {
    let set = ctx.registry().function("NonpositiveReals").ok_or_else(|| {
        Error::new(
            verin_kernel::ErrorKind::Internal,
            "internal error: the set 'NonpositiveReals' is not registered; please report this bug",
        )
    })?;
    let set = ctx.construct(set, &[])?;
    let member = ctx.construct_builtin(BuiltinFunction::Element, &[w, set])?;
    ctx.construct_builtin(BuiltinFunction::Not, &[member])
}
