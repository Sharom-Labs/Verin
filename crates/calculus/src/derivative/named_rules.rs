//! The chain rules of the named elementary functions.
//!
//! | Input | Derivative |
//! |---|---|
//! | `arcsin(u)` | `(1 - u²)^(-1/2) · u′` |
//! | `arccos(u)` | `-(1 - u²)^(-1/2) · u′` |
//! | `arctan(u)` | `(1 + u²)^-1 · u′` |
//! | `arctan2(y, x)` | `(x · y′ - y · x′) · (x² + y²)^-1` |
//! | `sinh(u)` | `cosh(u) · u′` |
//! | `cosh(u)` | `sinh(u) · u′` |
//! | `tanh(u)` | `(1 - tanh(u)²) · u′` |
//! | `arsinh(u)` | `(1 + u²)^(-1/2) · u′` |
//! | `arcosh(u)` | `(u + 1)^(-1/2) · (u - 1)^(-1/2) · u′` |
//! | `artanh(u)` | `(1 - u²)^-1 · u′` |
//!
//! `arcosh` keeps two roots: `(u² - 1)^(-1/2)` differs in sign where
//! `Re u < 0` (at `u = -2` the principal value of `arcosh` has derivative
//! `-1/√3`). Each inverse function and `arctan2` holds off its cut only, a
//! guard (see [`super::cuts`]).

use cedar_kernel::{Error, Expr, Integer, Rational};

use super::Differentiator;
use super::named::{Named, one_plus_square};

impl Differentiator<'_, '_> {
    /// `b^(-1/2)`.
    fn reciprocal_root(&self, b: Expr) -> Result<Expr, Error> {
        let ctx = self.ctx;
        let half = Rational::new(Integer::from_i64(-1), Integer::from_i64(2), ctx.run())?;
        ctx.power(b, ctx.rational(half)?)
    }

    fn reciprocal(&self, b: Expr) -> Result<Expr, Error> {
        self.ctx.power(b, self.ctx.integer(Integer::from_i64(-1))?)
    }

    /// `f(arguments)` (the node `e`) by the chain rule.
    pub(super) fn named(
        &mut self,
        e: Expr,
        function: Named,
        arguments: &[Expr],
    ) -> Result<Expr, Error> {
        let ctx = self.ctx;
        let u = arguments[0];
        let minus_one = ctx.integer(Integer::from_i64(-1))?;
        // The factors of `f′(u)`.
        let outer = match function {
            Named::Arctan2 => return self.arctan2(e, u, arguments[1]),
            Named::Arcsin => vec![self.reciprocal_root(one_plus_square(ctx, u, -1)?)?],
            Named::Arccos => vec![
                minus_one,
                self.reciprocal_root(one_plus_square(ctx, u, -1)?)?,
            ],
            Named::Arctan => vec![self.reciprocal(one_plus_square(ctx, u, 1)?)?],
            Named::Sinh => vec![Named::Cosh.call(ctx, &[u])?],
            Named::Cosh => vec![Named::Sinh.call(ctx, &[u])?],
            Named::Tanh => vec![one_plus_square(ctx, e, -1)?],
            Named::Arsinh => vec![self.reciprocal_root(one_plus_square(ctx, u, 1)?)?],
            Named::Arcosh => vec![
                self.reciprocal_root(ctx.add(u, self.one)?)?,
                self.reciprocal_root(ctx.add(u, minus_one)?)?,
            ],
            Named::Artanh => vec![self.reciprocal(one_plus_square(ctx, u, -1)?)?],
        };
        let inner = self.node(u)?;
        if inner == self.zero {
            self.definedness.add_term(ctx, e)?;
            return Ok(self.zero);
        }
        let cut = match function {
            Named::Arcsin | Named::Arccos | Named::Artanh => Some(one_plus_square(ctx, u, -1)?),
            Named::Arctan | Named::Arsinh => Some(one_plus_square(ctx, u, 1)?),
            Named::Arcosh => Some(ctx.add(u, minus_one)?),
            _ => None,
        };
        let real = match cut {
            Some(w) => self.off_cut(u, w)? == super::cuts::Cut::RealPath,
            None => false,
        };
        self.cite(match function {
            Named::Arcsin if real => "Cedar.Rules.derivativeArcsinRealPath",
            Named::Arccos if real => "Cedar.Rules.derivativeArccosRealPath",
            Named::Artanh if real => "Cedar.Rules.derivativeArtanhRealPath",
            Named::Arcosh if real => "Cedar.Rules.derivativeArcoshRealPath",
            Named::Arcsin => "Cedar.Rules.derivativeArcsinOffCut",
            Named::Arccos => "Cedar.Rules.derivativeArccosOffCut",
            Named::Artanh => "Cedar.Rules.derivativeArtanhOffCut",
            Named::Arcosh => "Cedar.Rules.derivativeArcoshOffCut",
            // The imaginary-axis cuts never meet a real path.
            Named::Arctan => "Cedar.Rules.derivativeArctanOffCut",
            Named::Arsinh => "Cedar.Rules.derivativeArsinhOffCut",
            Named::Sinh => "Cedar.Rules.derivativeSinh",
            Named::Cosh => "Cedar.Rules.derivativeCosh",
            Named::Tanh => "Cedar.Rules.derivativeTanh",
            Named::Arctan2 => unreachable!(),
        });
        let mut factors = outer;
        factors.push(inner);
        self.multiply(&factors)
    }

    /// `arctan2(y, x)′ = (x·y′ - y·x′)·(x² + y²)^-1`; either argument may
    /// be constant.
    fn arctan2(&mut self, e: Expr, y: Expr, x: Expr) -> Result<Expr, Error> {
        let ctx = self.ctx;
        let (dy, dx) = (self.argument(y)?, self.argument(x)?);
        let mut terms = Vec::with_capacity(2);
        if dy != self.zero {
            terms.push(self.multiply(&[x, dy])?);
        }
        if dx != self.zero {
            let minus_one = ctx.integer(Integer::from_i64(-1))?;
            terms.push(self.multiply(&[minus_one, y, dx])?);
        }
        if terms.is_empty() {
            self.definedness.add_term(ctx, e)?;
            return Ok(self.zero);
        }
        let two = ctx.integer(Integer::from_i64(2))?;
        let squares = ctx.add(ctx.power(x, two)?, ctx.power(y, two)?)?;
        let numerator = self.add(&terms)?;
        // A zero rate keeps the angle constant along the path, so the path
        // stays on one ray and never meets the jump (`arctan2(x, x)`).
        if numerator != self.zero {
            self.arctan2_cut(y, x)?;
        } else {
            self.cite("Cedar.Rules.derivativeArctan2ZeroRate");
        }
        self.multiply(&[numerator, self.reciprocal(squares)?])
    }
}
