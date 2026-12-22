//! Branch cuts: the rules whose formula holds only off a cut carry that
//! condition as a guard, so nothing is claimed where the chosen branch may
//! jump along the path (approved 2026-12-17; Mathlib's
//! `Complex.hasDerivAt_log` holds only on the slit plane).
//!
//! Every cut is the preimage of `(-∞, 0]` under one expression `w` of the
//! argument `u`, so the guard is `w ∉ (-∞, 0]` (written
//! `¬(w ∈ NonpositiveReals)`, Mathlib's `w ∈ slitPlane`):
//!
//! | Rule | `w` |
//! |---|---|
//! | `log(u)`, `u^c` (`c` not an integer), `u^v` (both varying), `phase(u)` | `u` |
//! | `arcsin(u)`, `arccos(u)`, `artanh(u)` | `1 - u²` |
//! | `arctan(u)`, `arsinh(u)` | `1 + u²` |
//! | `arcosh(u)` | `u - 1` |
//!
//! `arctan(x=x, y=y)` (real arguments) has the cut `y = 0, x ≤ 0`: its guard
//! is `x > 0 ∨ y ≠ 0`, Mathlib's `mem_slitPlane_iff` for `x + iy`, and none
//! when `y` does not depend on the variable (the path then stays on one
//! side or on the cut itself).
//!
//! Facts drop the guard: `w` positive proves it. Along a real variable, a
//! real `u` stays on the real line, where each function is continuous
//! wherever it is defined and its formula's roots are nonzero (the
//! principal value on a cut is its limit from one side, and the path never
//! leaves the cut there); then only `u ≠ 0` is needed for `u^c`, which the
//! result states itself when `c < 1`. Integer exponents, `exp`, the
//! trigonometric and hyperbolic functions, and a constant base `c^v` have
//! no cut.

use verin_kernel::{BuiltinFunction, Error, ErrorKind, Expr, FactBits, Integer, StandardDomain};

use super::Differentiator;

/// How a cut's condition was met.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Cut {
    /// The facts prove `w` positive.
    Proved,
    /// A real argument along a real variable.
    RealPath,
    /// The guard `w ∉ (-∞, 0]` was added.
    Guarded,
}

impl Differentiator<'_, '_> {
    /// Requires `w ∉ (-∞, 0]` where the path of `u` could cross the cut,
    /// unless the facts settle it.
    pub(super) fn off_cut(&mut self, u: Expr, w: Expr) -> Result<Cut, Error> {
        let ctx = self.ctx;
        let positive = FactBits::POSITIVE;
        if ctx.facts(w)?.bits.0 & positive != 0 {
            return Ok(Cut::Proved);
        }
        if self.real_path(u)? {
            return Ok(Cut::RealPath);
        }
        self.require_slit_plane(w)?;
        Ok(Cut::Guarded)
    }

    pub(super) fn require_slit_plane(&mut self, w: Expr) -> Result<(), Error> {
        let ctx = self.ctx;
        if ctx.facts(w)?.bits.contains(FactBits::POSITIVE) {
            return Ok(());
        }
        let set = self.nonpositive_reals()?;
        let member = ctx.construct_builtin(BuiltinFunction::Element, &[w, set])?;
        let guard = ctx.construct_builtin(BuiltinFunction::Not, &[member])?;
        self.definedness.add_conditions(&[guard]);
        Ok(())
    }

    /// `u^c` for a constant exponent: no cut for an integer `c`; else off
    /// the cut, and `u ≠ 0` on a real path.
    pub(super) fn constant_exponent_cut(&mut self, u: Expr, exponent: Expr) -> Result<(), Error> {
        let ctx = self.ctx;
        let value = ctx.view(exponent)?;
        if let verin_kernel::NodeView::Integer(n) = value {
            self.cite(if n.is_negative() {
                "Verin.Rules.derivativeIntegerPower"
            } else {
                "Verin.Rules.derivativeNaturalPower"
            });
            return Ok(());
        }
        let facts = ctx.facts(exponent)?;
        if facts.domain.standard.contains(StandardDomain::INTEGERS) {
            // An integer parameter of unknown sign may specialize to a
            // natural number (including at a zero base).
            if facts.bits.0 & (FactBits::NONNEGATIVE | FactBits::POSITIVE) == 0 {
                self.cite("Verin.Rules.derivativeIntegerPower");
            }
            if facts.bits.0 & FactBits::NEGATIVE == 0 {
                self.cite("Verin.Rules.derivativeNaturalPower");
            }
            return Ok(());
        }
        if self.off_cut(u, u)? == Cut::RealPath {
            self.definedness.require_nonzero(ctx, u)?;
            self.cite("Verin.Rules.derivativeConstantExponentRealPath");
        } else if self.cites.is_some() {
            let sqrt = matches!(value, verin_kernel::NodeView::Rational(q)
                if q.numerator().to_i64() == Some(1) && q.denominator().to_i64() == Some(2));
            self.cite(if sqrt {
                "Verin.Rules.derivativeSqrtSlitPlane"
            } else {
                "Verin.Rules.derivativeConstantExponentSlitPlane"
            });
        }
        Ok(())
    }

    /// `arctan(x=x, y=y)`: `x > 0 ∨ y ≠ 0` unless `y` is constant along the
    /// path or the facts prove it.
    pub(super) fn arctan2_cut(&mut self, y: Expr, x: Expr) -> Result<(), Error> {
        let ctx = self.ctx;
        if !self.mentions(y)? {
            self.cite("Verin.Rules.derivativeArctanXYFixedY");
            return Ok(());
        }
        self.cite("Verin.Rules.derivativeArctanXYOffCut");
        let nonzero = FactBits::NONZERO | FactBits::POSITIVE | FactBits::NEGATIVE;
        if ctx.facts(x)?.bits.0 & FactBits::POSITIVE != 0 || ctx.facts(y)?.bits.0 & nonzero != 0 {
            return Ok(());
        }
        let zero = ctx.integer(Integer::ZERO)?;
        let right = ctx.construct_builtin(BuiltinFunction::Greater, &[x, zero])?;
        let off_axis = ctx.construct_builtin(BuiltinFunction::NotEqual, &[y, zero])?;
        let guard = ctx.construct_builtin(BuiltinFunction::Or, &[right, off_axis])?;
        self.definedness.add_conditions(&[guard]);
        Ok(())
    }

    /// Whether the variable is real and `u` real by its facts.
    pub(super) fn real_path(&mut self, u: Expr) -> Result<bool, Error> {
        let real = |e: Expr| -> Result<bool, Error> {
            Ok(self
                .ctx
                .facts(e)?
                .domain
                .standard
                .contains(StandardDomain::REALS))
        };
        Ok(real(self.dependence.variable(self.variable))? && real(u)?)
    }

    /// The set `NonpositiveReals()`, built once per call.
    fn nonpositive_reals(&mut self) -> Result<Expr, Error> {
        if let Some(set) = self.nonpositive_reals {
            return Ok(set);
        }
        let function = self
            .ctx
            .registry()
            .function("NonpositiveReals")
            .ok_or_else(|| {
                Error::new(
                    ErrorKind::Internal,
                    "internal error: the set 'NonpositiveReals' is not registered; please report this bug",
                )
            })?;
        let set = self.ctx.construct(function, &[])?;
        self.nonpositive_reals = Some(set);
        Ok(set)
    }
}
