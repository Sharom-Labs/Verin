//! The complex-component functions. Only `abs` and `sign` of a real
//! argument have complex derivatives anywhere they are not constant; the
//! others (and `abs`, `sign` of a complex argument) are differentiated
//! along the reals, so the variable must be real by its facts.
//!
//! | Input | Derivative | When |
//! |---|---|---|
//! | `abs(u)` | `sign(u) · u′` | `u` real |
//! | `abs(u)` | `real_part(conjugate(u) · u′) / abs(u)` | real variable |
//! | `sign(u)` | `0` (keeping `u`'s definedness) | `u` real |
//! | `sign(u)` | `(u′ - sign(u) · real_part(conjugate(sign u) · u′)) / abs(u)` | real variable |
//! | `conjugate(u)` | `conjugate(u′)` | real variable |
//! | `real_part(u)`, `imaginary_part(u)` | `real_part(u′)`, `imaginary_part(u′)` | real variable |
//! | `phase(u)` | `imaginary_part(u′ / u)` | real variable |
//!
//! As everywhere in `derivative`, nothing is claimed where the derivative
//! does not exist: `abs` and `sign` at `u = 0` (the formula gives
//! `sign(0) = 0` there, the symmetric derivative of `abs` on the reals);
//! `phase` of an argument not known to be real holds off the negative real
//! axis only, a guard (see [`super::cuts`]). Otherwise (a complex variable and
//! an argument not known to be real) the input is not
//! complex-differentiable and `derivative` raises `InvalidArgument`.

use verin_kernel::{
    BuiltinFunction, Ctx, Error, ErrorKind, Expr, FunctionId, Integer, StandardDomain,
};

use super::Differentiator;

/// The complex-component functions (`abs` is the built-in `Magnitude`;
/// the others are named functions, identified by name).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Component {
    Magnitude,
    Sign,
    Conjugate,
    RealPart,
    ImaginaryPart,
    Phase,
}

impl Component {
    fn name(self) -> &'static str {
        match self {
            Component::Magnitude => "abs",
            Component::Sign => "sign",
            Component::Conjugate => "conjugate",
            Component::RealPart => "real_part",
            Component::ImaginaryPart => "imaginary_part",
            Component::Phase => "phase",
        }
    }

    pub(crate) fn of(ctx: &Ctx<'_>, function: FunctionId) -> Option<Component> {
        if function == BuiltinFunction::Magnitude.id() {
            return Some(Component::Magnitude);
        }
        let descriptor = ctx.registry().function_descriptor(function)?;
        if !descriptor.decorations.is_empty() {
            return None;
        }
        [
            Component::Sign,
            Component::Conjugate,
            Component::RealPart,
            Component::ImaginaryPart,
            Component::Phase,
        ]
        .into_iter()
        .find(|component| component.name() == descriptor.name.as_str())
    }
}

const REAL: u16 = StandardDomain::NATURALS
    | StandardDomain::INTEGERS
    | StandardDomain::RATIONALS
    | StandardDomain::REALS;

fn is_real(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(ctx.facts(e)?.domain.standard.0 & REAL != 0)
}

fn apply(ctx: &Ctx<'_>, component: Component, argument: Expr) -> Result<Expr, Error> {
    if component == Component::Magnitude {
        return ctx.construct_builtin(BuiltinFunction::Magnitude, &[argument]);
    }
    let function = ctx.registry().function(component.name()).ok_or_else(|| {
        Error::new(
            ErrorKind::Internal,
            format!(
                "internal error: {} is not registered; please report this bug",
                component.name()
            ),
        )
    })?;
    ctx.construct(function, &[argument])
}

fn not_differentiable(component: Component) -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: "variable".into(),
        },
        format!(
            "{} of a complex value is not complex-differentiable; declare the variable real (domain=Reals) to differentiate along the reals",
            component.name()
        ),
    )
}

impl Differentiator<'_, '_> {
    /// `function(u)` (the node `e`) for a complex part, else the error for a
    /// function with no rule. Out of line, so the common rules' code stays
    /// as it was.
    #[inline(never)]
    pub(super) fn complex_part(
        &mut self,
        e: Expr,
        function: FunctionId,
        argument: Expr,
    ) -> Result<Expr, Error> {
        let Some(component) = Component::of(self.ctx, function) else {
            return Err(super::no_rule(self.ctx, e));
        };
        let inner = self.node(argument)?;
        if inner == self.zero {
            self.definedness.add_term(self.ctx, e)?;
            return Ok(self.zero);
        }
        let ctx = self.ctx;
        let real_argument = is_real(ctx, argument)?;
        match component {
            Component::Magnitude if real_argument => {
                self.cite("Verin.Rules.derivativeRealAbs");
                let sign = apply(ctx, Component::Sign, argument)?;
                return self.multiply(&[sign, inner]);
            }
            Component::Sign if real_argument => {
                self.cite("Verin.Rules.derivativeRealSign");
                self.definedness.add_term(ctx, argument)?;
                return Ok(self.zero);
            }
            _ => {}
        }
        if !is_real(ctx, self.dependence.variable(self.variable))? {
            return Err(not_differentiable(component));
        }
        let real_phase = component == Component::Phase
            && self.off_cut(argument, argument)? == super::cuts::Cut::RealPath;
        self.cite(match component {
            Component::Magnitude => "Verin.Rules.derivativeAbs",
            Component::Sign => "Verin.Rules.derivativeSign",
            Component::Conjugate => "Verin.Rules.derivativeConjugate",
            Component::RealPart => "Verin.Rules.derivativeRealPart",
            Component::ImaginaryPart => "Verin.Rules.derivativeImaginaryPart",
            Component::Phase if real_phase => "Verin.Rules.derivativePhaseRealPath",
            Component::Phase => "Verin.Rules.derivativePhaseSlitPlane",
        });
        let minus_one = ctx.integer(Integer::from_i64(-1))?;
        match component {
            Component::Magnitude => {
                let conjugate = apply(ctx, Component::Conjugate, argument)?;
                let product = self.multiply(&[conjugate, inner])?;
                let numerator = apply(ctx, Component::RealPart, product)?;
                let reciprocal = ctx.power(e, minus_one)?;
                self.multiply(&[numerator, reciprocal])
            }
            Component::Sign => {
                let conjugate = apply(ctx, Component::Conjugate, e)?;
                let product = self.multiply(&[conjugate, inner])?;
                let radial = apply(ctx, Component::RealPart, product)?;
                let correction = self.multiply(&[minus_one, e, radial])?;
                let numerator = self.add(&[inner, correction])?;
                let magnitude = apply(ctx, Component::Magnitude, argument)?;
                let reciprocal = ctx.power(magnitude, minus_one)?;
                self.multiply(&[numerator, reciprocal])
            }
            Component::Conjugate | Component::RealPart | Component::ImaginaryPart => {
                apply(ctx, component, inner)
            }
            Component::Phase => {
                let reciprocal = ctx.power(argument, minus_one)?;
                let quotient = self.multiply(&[inner, reciprocal])?;
                apply(ctx, Component::ImaginaryPart, quotient)
            }
        }
    }
}
