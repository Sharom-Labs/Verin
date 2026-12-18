//! Branch cuts and branch points, by the rules of
//! [derivatives](../../../../docs/design/derivatives.md#branch-cuts-as-built-2026-12-17)
//! (approved 2026-12-17: formulas that hold only off a cut carry that
//! condition as a guard).
//!
//! **Off a branch point** (`u → c₀ ≠ 0`): `log(u)` and `u^p` (`p` not an
//! integer) expand around the principal value at `c₀`, which is right where
//! the path of `u` cannot cross the cut `(-∞, 0]` near `c₀`:
//!
//! - `c₀` positive (by value or facts): no condition;
//! - the path of `t` is real (one-sided, at `±∞`, or a real variable) and
//!   every coefficient of `u` is real: `u` stays on the real line, where
//!   the principal branch is continuous (its value on the cut is its limit
//!   from above); no condition;
//! - `c₀` a number on the cut otherwise: the expansion does not exist on
//!   both sides of the cut, so the call raises and names the fix;
//! - otherwise the guard `¬(c₀ ∈ NonpositiveReals)`, Mathlib's
//!   `c₀ ∈ slitPlane`, which keeps `u` in the slit plane near the point.
//!
//! **At a branch point** (`u = t^v·W`, `v ≠ 0`, `W → c₀`): on a one-sided
//! path `t^v` is a positive real, so `(t^v·W)^p = t^(v·p)·W^p` and
//! `log(t^v·W) = v·log t + log W` hold exactly, and `W` is checked as
//! above. On both sides they hold near the point only when `v = 1`, the
//! exponents are integers, and `W` is real with `c₀ > 0` (then
//! `arg t + arg W` stays in `(-π, π]` for small `t`); anything else depends
//! on the side, and the call raises asking for `side=`.

use verin_kernel::{BuiltinFunction, Error, ErrorKind, Expr, StandardDomain};

use super::coefficient::Coefficient;
use super::expand::Expander;
use super::truncated::Series;

impl Expander<'_, '_> {
    /// Whether every coefficient of `s` is real.
    fn real_coefficients(&self, s: &Series) -> Result<bool, Error> {
        for c in &s.coefficients {
            if !self.arithmetic.is_real(c)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether `t` moves along the real line.
    fn real_path(&self) -> Result<bool, Error> {
        if self.place.one_sided() {
            return Ok(true);
        }
        Ok(self
            .ctx
            .facts(self.place.variable)?
            .domain
            .standard
            .contains(StandardDomain::REALS))
    }

    /// Requires the path of a series with value `c0` at the point to stay
    /// off the cut `(-∞, 0]` of `function`.
    pub(crate) fn check_cut(
        &mut self,
        c0: &Coefficient,
        s: &Series,
        function: &str,
    ) -> Result<(), Error> {
        if self.arithmetic.is_positive(c0)? {
            return Ok(());
        }
        if self.real_path()? && self.real_coefficients(s)? {
            self.cite("Verin.Rules.seriesRealPath");
            return Ok(());
        }
        if self.arithmetic.is_on_cut(c0) {
            return Err(Error::new(
                ErrorKind::InvalidArgument {
                    parameter: "side".into(),
                },
                format!(
                    "series_expansion: {function} meets its branch cut at the expansion point, so no single expansion holds on both sides of the cut; pass side=\"right\" or side=\"left\", or declare the variable real"
                ),
            ));
        }
        let w = self.arithmetic.to_expr(c0)?;
        let guard = off_cut(self, w)?;
        self.cite("Verin.Rules.seriesSlitPlane");
        self.guard(guard);
        Ok(())
    }

    /// The cut of an inverse function (`w` from the derivative design's
    /// table): checked at its value when `w` does not vanish at the point;
    /// at a branch point the roots in the integrand are checked instead.
    pub(crate) fn cut_of_function(&mut self, w: &Series, function: &str) -> Result<(), Error> {
        match w.valuation() {
            Some(0) => {
                let c0 = w.coefficients[0].clone();
                self.check_cut(&c0, w, function)
            }
            _ => Ok(()),
        }
    }

    /// Whether splitting `t^v` off is exact here; raises when it depends on
    /// the side.
    fn split_branch_point(&mut self, s: &Series, function: &str) -> Result<(), Error> {
        if self.place.one_sided() {
            self.cite("Verin.Rules.seriesSplitPositive");
            return Ok(());
        }
        let q = s.denominator;
        let integral = s
            .coefficients
            .iter()
            .enumerate()
            .all(|(i, c)| c.is_zero() || (s.start + i as i64) % q == 0);
        if s.start == q
            && integral
            && self.arithmetic.is_positive(&s.coefficients[0])?
            && self.real_coefficients(s)?
        {
            self.cite("Verin.Rules.seriesSplitNearPositiveAxis");
            return Ok(());
        }
        Err(Error::new(
            ErrorKind::InvalidArgument {
                parameter: "side".into(),
            },
            format!(
                "series_expansion: the expansion of {function} at a zero or pole of its argument depends on the side; pass side=\"right\" or side=\"left\""
            ),
        ))
    }

    /// `c₀^p` for a power `b^p`, `p` not an integer, after the checks.
    pub(crate) fn branch_power(
        &mut self,
        b: &Series,
        p: &Coefficient,
    ) -> Result<Coefficient, Error> {
        let c0 = b.coefficients[0].clone();
        if b.start != 0 {
            self.split_branch_point(b, "a power")?;
        }
        self.check_cut(&c0, b, "a power")?;
        self.arithmetic.power(&c0, p)
    }

    /// The constant part of `log(u)`, `log(c₀) + (v/q)·log t`, after the
    /// checks.
    pub(crate) fn branch_logarithm(&mut self, u: &Series) -> Result<Coefficient, Error> {
        let c0 = u.coefficients[0].clone();
        let v = u.start;
        if v != 0 {
            self.split_branch_point(u, "log")?;
        }
        self.check_cut(&c0, u, "log")?;
        let mut constant = if c0.is_one() {
            Coefficient::zero()
        } else {
            self.arithmetic.apply(BuiltinFunction::Log, &c0)?
        };
        if v != 0 {
            let log_t = self.log_basis()?;
            let scaled = self.arithmetic.scale_rational(&log_t, v, u.denominator)?;
            constant = self.arithmetic.add(&constant, &scaled)?;
        }
        Ok(constant)
    }
}

/// `¬(w ∈ NonpositiveReals)`.
fn off_cut(expander: &Expander<'_, '_>, w: Expr) -> Result<Expr, Error> {
    let ctx = expander.ctx;
    let function = ctx.registry().function("NonpositiveReals").ok_or_else(|| {
        Error::new(
            ErrorKind::Internal,
            "internal error: the set 'NonpositiveReals' is not registered; please report this bug",
        )
    })?;
    let set = ctx.construct(function, &[])?;
    let member = ctx.construct_builtin(BuiltinFunction::Element, &[w, set])?;
    ctx.construct_builtin(BuiltinFunction::Not, &[member])
}
