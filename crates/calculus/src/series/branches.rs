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
//!   The known coefficients of a truncated series don't show that: the
//!   remainder may leave the real line (`-1 + i·t³` starts as `-1`), so
//!   either the series is exact or the expression is real by its facts
//!   along the path;
//! - `c₀` on the cut and the path one-sided: the first coefficient that is
//!   not real says which side of the cut the path is on. The cut belongs to
//!   its upper side; from below, `log` is `log(c₀) - 2πi` and the power
//!   `c₀^p·exp(-2πi·p)`;
//! - `c₀` on the cut otherwise: no expansion holds on both sides of the
//!   cut, so the call raises and names the fix;
//! - otherwise the guard `¬(c₀ ∈ NonpositiveReals)`, Mathlib's
//!   `c₀ ∈ slitPlane`, which keeps `u` in the slit plane near the point.
//!
//! **At a branch point** (`u = t^v·W`, `v ≠ 0`, `W → c₀`): on a one-sided
//! path `t^v` is a positive real, so `(t^v·W)^p = t^(v·p)·W^p` and
//! `log(t^v·W) = v·log t + log W` hold exactly, and `W` is checked as
//! above. On both sides they hold near the point only when `v = 1`, the
//! exponents are integers, and `W` is real on the reals with `c₀ > 0` (then
//! `arg t + arg W` stays in `(-π, π]` for small `t`); anything else depends
//! on the side, and the call raises asking for `side=`.

use verin_kernel::{
    BuiltinFunction, Ctx, Error, ErrorKind, Expr, Integer, NodeView, StandardDomain,
};

use super::coefficient::Coefficient;
use super::expand::Expander;
use super::point::{Point, Side};
use super::truncated::{Bound, Series};

/// Expansions of an argument on the cut look this many orders further for
/// a coefficient that is not real.
const CUT_PROBE: i64 = 8;
/// The index of the real symbol standing for the variable on a real path.
const REAL_PATH_SYMBOL: u32 = 250;

/// What is known about a series whose value at the point may lie on a cut.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum OnCut {
    /// The expression is real along the path.
    Real,
    /// The coefficients say which side of the cut the path is on.
    Side,
    /// Only an exact series with real coefficients may start on the cut.
    Refuse,
}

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

    /// Whether `e` is real along the path: by its facts, or by its facts
    /// with the variable written as `a ± t` (`±t` at `±∞`), `t` positive.
    pub(crate) fn real_along_path(&self, e: Expr) -> Result<bool, Error> {
        let ctx = self.ctx;
        let real = |e: Expr| -> Result<bool, Error> {
            Ok(ctx
                .facts(e)?
                .domain
                .standard
                .contains(StandardDomain::REALS))
        };
        if real(e)? {
            return Ok(true);
        }
        if !self.place.one_sided() {
            return Ok(false);
        }
        if e == self.place.variable
            && let Point::Finite(a) = self.place.point
        {
            return real(a);
        }
        // Only its facts are read: the symbol leaves this function in
        // nothing.
        let t = crate::limit::gruntz::positive_symbol(ctx, REAL_PATH_SYMBOL)?;
        let minus_t = || ctx.multiply(ctx.integer(Integer::from_i64(-1))?, t);
        let x = match (self.place.point, self.place.side) {
            (Point::PositiveInfinity, _) => t,
            (Point::NegativeInfinity, _) => minus_t()?,
            (Point::Finite(a), side) => {
                if !real(a)? {
                    return Ok(false);
                }
                ctx.add(a, if side == Side::Left { minus_t()? } else { t })?
            }
        };
        match verin_rewriting::substitute_exact(ctx, e, &[(self.place.variable, x)]) {
            Ok(e) => real(e),
            Err(error) if matches!(error.kind, ErrorKind::Undefined { .. }) => Ok(false),
            Err(error) => Err(error),
        }
    }

    /// Whether `e` is real for real values of the variable near a real
    /// point, so that every coefficient of its expansion is real.
    pub(crate) fn real_on_reals(&self, e: Expr) -> Result<bool, Error> {
        if self.real_along_path(e)? {
            return Ok(true);
        }
        let Point::Finite(a) = self.place.point else {
            return Ok(false);
        };
        let ctx = self.ctx;
        let real = |e: Expr| -> Result<bool, Error> {
            Ok(ctx
                .facts(e)?
                .domain
                .standard
                .contains(StandardDomain::REALS))
        };
        if !real(a)? {
            return Ok(false);
        }
        if e == self.place.variable {
            return Ok(true);
        }
        let t = crate::limit::conditions::symbol_in(ctx, "Reals", REAL_PATH_SYMBOL)?;
        let x = ctx.add(a, t)?;
        match verin_rewriting::substitute_exact(ctx, e, &[(self.place.variable, x)]) {
            Ok(e) => real(e),
            Err(error) if matches!(error.kind, ErrorKind::Undefined { .. }) => Ok(false),
            Err(error) => Err(error),
        }
    }

    /// `s`, the series of `e`, with enough terms to tell which side of the
    /// cut `(-∞, 0]` a one-sided path is on, and what was found.
    pub(crate) fn resolve_cut(&mut self, e: Expr, mut s: Series) -> Result<(Series, OnCut), Error> {
        let Some(c0) = s.coefficients.first() else {
            return Ok((s, OnCut::Refuse));
        };
        if self.arithmetic.is_positive(c0)? {
            // Splitting `t^v` off on both sides needs the whole argument
            // real on the reals, not only its known coefficients.
            let split = s.start != 0 && !self.place.one_sided() && !s.is_exact();
            let cut = if split && self.real_on_reals(e)? {
                OnCut::Real
            } else {
                OnCut::Refuse
            };
            return Ok((s, cut));
        }
        if self.real_path()? && self.real_along_path(e)? {
            return Ok((s, OnCut::Real));
        }
        if !self.place.one_sided() || !self.on_cut(&s.coefficients[0])? {
            return Ok((s, OnCut::Refuse));
        }
        let mut extra = 1;
        while extra <= CUT_PROBE && !s.is_exact() && self.real_coefficients(&s)? {
            let more = Bound::new(s.order + extra, s.denominator);
            s = self.expand(e, more)?;
            extra *= 2;
        }
        Ok((s, OnCut::Side))
    }

    /// Whether `c` is known to lie on the cut `(-∞, 0]`.
    fn on_cut(&self, c: &Coefficient) -> Result<bool, Error> {
        Ok(self.arithmetic.is_on_cut(c) || self.arithmetic.is_negative(c)?)
    }

    /// Whether the first coefficient that is not real lies below the real
    /// line; `None` when none is known or its imaginary part has no known
    /// sign.
    fn below_cut(&self, s: &Series) -> Result<Option<bool>, Error> {
        for c in &s.coefficients {
            if self.arithmetic.is_real(c)? {
                continue;
            }
            let Some(function) = self.ctx.registry().function("imaginary_part") else {
                return Ok(None);
            };
            let c = self.arithmetic.to_expr(c)?;
            let imaginary = self.ctx.construct(function, &[c])?;
            let imaginary = self.arithmetic.read(imaginary)?;
            return Ok(if self.arithmetic.is_positive(&imaginary)? {
                Some(false)
            } else if self.arithmetic.is_negative(&imaginary)? {
                Some(true)
            } else {
                None
            });
        }
        Ok(None)
    }

    /// Requires the path of a series with value `c0` at the point to keep
    /// to one side of the cut `(-∞, 0]` of `function`; true when that is
    /// the side below, where the principal value at `c0` is not the limit.
    fn check_cut(
        &mut self,
        c0: &Coefficient,
        s: &Series,
        function: &str,
        cut: OnCut,
    ) -> Result<bool, Error> {
        if self.arithmetic.is_positive(c0)? {
            return Ok(false);
        }
        let real = cut == OnCut::Real || (s.is_exact() && self.real_coefficients(s)?);
        if real && self.real_path()? {
            self.cite("Verin.Rules.seriesRealPath");
            return Ok(false);
        }
        if self.on_cut(c0)? {
            if cut == OnCut::Side
                && self.place.one_sided()
                && let Some(below) = self.below_cut(s)?
            {
                self.cite("Verin.Rules.limitCut");
                return Ok(below);
            }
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
        Ok(false)
    }

    /// The cut of an inverse function (`w` from the derivative design's
    /// table): checked at its value when `w` does not vanish at the point;
    /// at a branch point the roots in the integrand are checked instead.
    /// Which value `f` takes on its cut depends on the function, so a path
    /// off the real line is refused.
    pub(crate) fn cut_of_function(
        &mut self,
        w: &Series,
        function: &str,
        cut: OnCut,
    ) -> Result<(), Error> {
        match w.valuation() {
            Some(0) => {
                let c0 = w.coefficients[0].clone();
                self.check_cut(&c0, w, function, cut).map(|_| ())
            }
            _ => Ok(()),
        }
    }

    /// Whether splitting `t^v` off is exact here; raises when it depends on
    /// the side.
    fn split_branch_point(&mut self, s: &Series, function: &str, cut: OnCut) -> Result<(), Error> {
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
            && (s.is_exact() || cut == OnCut::Real)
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
        cut: OnCut,
    ) -> Result<Coefficient, Error> {
        let c0 = b.coefficients[0].clone();
        if b.start != 0 {
            self.split_branch_point(b, "a power", cut)?;
        }
        let below = self.check_cut(&c0, b, "a power", cut)?;
        let value = self.arithmetic.power(&c0, p)?;
        if !below {
            return Ok(value);
        }
        let turn = self.full_turn_below()?;
        let turn = self.arithmetic.multiply(&turn, p)?;
        let factor = self.arithmetic.apply(BuiltinFunction::Exp, &turn)?;
        self.arithmetic.multiply(&value, &factor)
    }

    /// The constant part of `log(u)`, `log(c₀) + (v/q)·log t`, after the
    /// checks.
    pub(crate) fn branch_logarithm(
        &mut self,
        u: &Series,
        cut: OnCut,
    ) -> Result<Coefficient, Error> {
        let c0 = u.coefficients[0].clone();
        let v = u.start;
        if v != 0 {
            self.split_branch_point(u, "log", cut)?;
        }
        let below = self.check_cut(&c0, u, "log", cut)?;
        let mut constant = if c0.is_one() {
            Coefficient::zero()
        } else {
            self.arithmetic.apply(BuiltinFunction::Log, &c0)?
        };
        if below {
            let turn = self.full_turn_below()?;
            constant = self.arithmetic.add(&constant, &turn)?;
        }
        if v != 0 {
            let log_t = self.log_basis()?;
            let scaled = self.arithmetic.scale_rational(&log_t, v, u.denominator)?;
            constant = self.arithmetic.add(&constant, &scaled)?;
        }
        Ok(constant)
    }

    /// `-2πi`: what the logarithm below the cut differs by from its value
    /// on the cut.
    fn full_turn_below(&self) -> Result<Coefficient, Error> {
        let mut factors = vec![self.ctx.integer(Integer::from_i64(-2))?];
        for name in ["pi", "I"] {
            let function = self.ctx.registry().function(name).ok_or_else(|| {
                Error::new(
                    ErrorKind::Internal,
                    format!("internal error: the constant '{name}' is not registered; please report this bug"),
                )
            })?;
            factors.push(self.ctx.construct(function, &[])?);
        }
        let turn = self
            .ctx
            .construct_builtin(BuiltinFunction::Multiply, &factors)?;
        self.arithmetic.read(turn)
    }
}

/// The `w` of a guard `¬(w ∈ NonpositiveReals)`.
pub(crate) fn off_cut_value(ctx: &Ctx<'_>, guard: Expr) -> Result<Option<Expr>, Error> {
    let NodeView::Call {
        function,
        arguments: &[member],
    } = ctx.view(guard)?
    else {
        return Ok(None);
    };
    if function != BuiltinFunction::Not.id() {
        return Ok(None);
    }
    let NodeView::Call {
        function,
        arguments: &[w, set],
    } = ctx.view(member)?
    else {
        return Ok(None);
    };
    let nonpositive = ctx.registry().function("NonpositiveReals");
    Ok((function == BuiltinFunction::Element.id()
        && matches!(ctx.view(set)?, NodeView::Call { function, .. } | NodeView::Function(function) if Some(function) == nonpositive))
    .then_some(w))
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
