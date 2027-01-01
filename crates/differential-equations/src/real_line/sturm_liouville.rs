//! Regular eigenvalue problems of Sturm and Liouville,
//! `-(p y')' + q y = λ w y` on `[a, b]` with one condition at each end.
//!
//! When `p`, `q`, and `w` are rational functions without poles on `[a, b]`
//! and `p` and `w` are positive there, the theorems hold:
//!
//! - the eigenvalues are real and simple, `λ₁ < λ₂ < … → ∞`;
//! - an eigenfunction for `λₙ` has exactly `n - 1` zeros in `(a, b)`;
//! - eigenfunctions for different eigenvalues are orthogonal with the
//!   weight `w`, and together they are a basis of `L²((a, b), w)`.
//!
//! The second one makes a list complete: functions that solve the problem
//! and have `0, 1, 2, …` zeros belong to all the eigenvalues. So
//! [`constant_spectrum`] proves that it has them all by counting zeros, not
//! by a discussion of the characteristic equation.
//!
//! E. A. Coddington and N. Levinson, Theory of Ordinary Differential
//! Equations, 1955, chapter 8, theorem 2.1 and chapter 7; G. Teschl,
//! Ordinary Differential Equations and Dynamical Systems, 2012, section 5.5;
//! R. Courant and D. Hilbert, Methods of Mathematical Physics I, 1953,
//! chapter VI, for the comparison of eigenvalues.

use verin_kernel::{Ctx, Error, Rational};

use super::{Interval, RationalFunction};

/// The condition at one end.
#[derive(Clone, Debug, PartialEq)]
pub enum BoundaryCondition {
    /// `y = 0`.
    Dirichlet,
    /// `y' = 0`.
    Neumann,
    /// `p y' = slope · y`.
    Robin { slope: Rational },
}

#[derive(Clone, Debug, PartialEq)]
pub struct Problem {
    pub p: RationalFunction,
    pub q: RationalFunction,
    pub w: RationalFunction,
    pub on: Interval,
    pub lower: BoundaryCondition,
    pub upper: BoundaryCondition,
}

/// A problem whose hypotheses were checked.
#[derive(Clone, Debug, PartialEq)]
pub struct Regular(Problem);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Irregularity {
    /// The interval is empty or a point.
    Interval,
    /// `p` has a pole or is not positive somewhere on the closed interval,
    /// as `1 - x²` at `1` for Legendre's equation.
    Leading,
    /// `q` has a pole there.
    Potential,
    /// `w` has a pole or is not positive.
    Weight,
}

/// `pi_squared · π² + constant`.
#[derive(Clone, Debug, PartialEq)]
pub struct Eigenvalue {
    pub pi_squared: Rational,
    pub constant: Rational,
}

/// The eigenvalues and eigenfunctions for constant coefficients and
/// conditions `y = 0` or `y' = 0`.
///
/// With `n = 1, 2, …` and `ωₙ = (n - shift) π/(b - a)`, the eigenvalue is
/// `(p ωₙ² + q)/w`, and the function `sin(ωₙ (x - a))` or `cos(ωₙ (x - a))`.
#[derive(Clone, Debug, PartialEq)]
pub struct ConstantSpectrum {
    /// `0`, `1/2`, or `1`.
    pub shift: Rational,
    pub is_sine: bool,
    pub length: Rational,
    pub p: Rational,
    pub q: Rational,
    pub w: Rational,
}

impl Regular {
    pub fn new(ctx: &Ctx<'_>, problem: Problem) -> Result<Result<Regular, Irregularity>, Error> {
        if problem.on.lower >= problem.on.upper {
            return Ok(Err(Irregularity::Interval));
        }
        if problem.p.sign_on(ctx, &problem.on)? != Some(1) {
            return Ok(Err(Irregularity::Leading));
        }
        if problem.w.sign_on(ctx, &problem.on)? != Some(1) {
            return Ok(Err(Irregularity::Weight));
        }
        let below = RationalFunction::polynomial(problem.q.denominator.clone());
        if below.sign_on(ctx, &problem.on)?.is_none() {
            return Ok(Err(Irregularity::Potential));
        }
        Ok(Ok(Regular(problem)))
    }

    pub fn problem(&self) -> &Problem {
        &self.0
    }

    /// The whole spectrum for constant coefficients; `None` otherwise, and
    /// for a condition of Robin's kind, where it has no such formula.
    pub fn constant_spectrum(&self, ctx: &Ctx<'_>) -> Result<Option<ConstantSpectrum>, Error> {
        let problem = &self.0;
        let (Some(p), Some(q), Some(w)) = (
            problem.p.constant_value(ctx)?,
            problem.q.constant_value(ctx)?,
            problem.w.constant_value(ctx)?,
        ) else {
            return Ok(None);
        };
        let Some((shift, is_sine)) = frequencies(&problem.lower, &problem.upper)? else {
            return Ok(None);
        };
        Ok(Some(ConstantSpectrum {
            shift,
            is_sine,
            length: problem.on.upper.subtract(&problem.on.lower, ctx.run())?,
            p,
            q,
            w,
        }))
    }

    /// Bounds `lower ≤ λₙ ≤ upper`, `n ≥ 1`, for conditions of the first
    /// two kinds. `None` where a range was not enclosed.
    ///
    /// `λₙ` is the least, over the subspaces of dimension `n` of the
    /// admissible functions, of the greatest quotient
    /// `∫ (p y'² + q y²)/∫ w y²`. With the constants `p₀ ≤ p ≤ p₁` and so on
    /// the quotient lies between `(p₀ R + q₀)/w` and `(p₁ R + q₁)/w` for
    /// `R = ∫ y'²/∫ y²` and a mean value `w` of the weight.
    pub fn eigenvalue_bounds(
        &self,
        ctx: &Ctx<'_>,
        n: u32,
    ) -> Result<Option<(Eigenvalue, Eigenvalue)>, Error> {
        let run = ctx.run();
        let problem = &self.0;
        let Some((shift, _)) = frequencies(&problem.lower, &problem.upper)? else {
            return Ok(None);
        };
        if n == 0 {
            return Ok(None);
        }
        let ranges = (
            problem.p.range_on(ctx, &problem.on)?,
            problem.q.range_on(ctx, &problem.on)?,
            problem.w.range_on(ctx, &problem.on)?,
        );
        let (Some(p), Some(q), Some(w)) = ranges else {
            return Ok(None);
        };
        // The enclosure of a positive function can reach below zero.
        if p.lower.signum() <= 0 || w.lower.signum() <= 0 {
            return Ok(None);
        }
        let length = problem.on.upper.subtract(&problem.on.lower, run)?;
        let index = Rational::from_i128_ratio(i128::from(n), 1)?;
        let rate = index.subtract(&shift, run)?.divide(&length, run)?;
        let square = rate.multiply(&rate, run)?;
        let bound = |p: &Rational, q: &Rational, is_lower: bool| -> Result<_, Error> {
            let value = Eigenvalue {
                pi_squared: p.multiply(&square, run)?,
                constant: q.clone(),
            };
            let Some(sign) = value.sign(ctx)? else {
                return Ok(None);
            };
            // A lower bound divides what is positive by the largest weight.
            let weight = if (sign >= 0) == is_lower {
                &w.upper
            } else {
                &w.lower
            };
            Ok(Some(Eigenvalue {
                pi_squared: value.pi_squared.divide(weight, run)?,
                constant: value.constant.divide(weight, run)?,
            }))
        };
        Ok(
            match (
                bound(&p.lower, &q.lower, true)?,
                bound(&p.upper, &q.upper, false)?,
            ) {
                (Some(lower), Some(upper)) => Some((lower, upper)),
                _ => None,
            },
        )
    }

    /// Whether `-(p y')' + q y = f` has exactly one solution with these
    /// boundary conditions for every continuous `f`: by Fredholm's
    /// alternative, when zero is no eigenvalue. `None` when not decided.
    pub fn is_uniquely_solvable(&self, ctx: &Ctx<'_>) -> Result<Option<bool>, Error> {
        if let Some(spectrum) = self.constant_spectrum(ctx)? {
            return Ok(Some(!spectrum.has_eigenvalue_zero()));
        }
        let problem = &self.0;
        // ∫ p y'² + q y² = 0 leaves only y' = 0 and q y² = 0.
        let potential = problem.q.sign_on(ctx, &problem.on)?;
        let free = [&problem.lower, &problem.upper]
            .iter()
            .all(|condition| matches!(condition, BoundaryCondition::Neumann));
        let robin = [&problem.lower, &problem.upper]
            .iter()
            .any(|condition| matches!(condition, BoundaryCondition::Robin { .. }));
        if !robin && (potential == Some(1) || (problem.q.is_zero() && !free)) {
            return Ok(Some(true));
        }
        if !robin && problem.q.is_zero() && free {
            // The constants.
            return Ok(Some(false));
        }
        // λₙ < 0 < λₙ₊₁ for some n leaves no room for zero.
        let Some((first, _)) = self.eigenvalue_bounds(ctx, 1)? else {
            return Ok(None);
        };
        if first.sign(ctx)? == Some(1) {
            return Ok(Some(true));
        }
        for n in 1..=EIGENVALUES {
            ctx.check()?;
            let (Some((_, upper)), Some((lower, _))) = (
                self.eigenvalue_bounds(ctx, n)?,
                self.eigenvalue_bounds(ctx, n + 1)?,
            ) else {
                return Ok(None);
            };
            match (upper.sign(ctx)?, lower.sign(ctx)?) {
                (Some(-1), Some(1)) => return Ok(Some(true)),
                (Some(-1), _) => {}
                _ => return Ok(None),
            }
        }
        Ok(None)
    }
}

/// How many eigenvalues are compared with zero.
const EIGENVALUES: u32 = 50;

/// The shift of the frequencies and whether the functions are sines.
fn frequencies(
    lower: &BoundaryCondition,
    upper: &BoundaryCondition,
) -> Result<Option<(Rational, bool)>, Error> {
    use BoundaryCondition::{Dirichlet, Neumann, Robin};
    let half = Rational::from_i128_ratio(1, 2)?;
    Ok(match (lower, upper) {
        (Dirichlet, Dirichlet) => Some((Rational::ZERO, true)),
        (Dirichlet, Neumann) => Some((half, true)),
        (Neumann, Dirichlet) => Some((half, false)),
        (Neumann, Neumann) => Some((Rational::ONE, false)),
        (Robin { .. }, _) | (_, Robin { .. }) => None,
    })
}

impl Eigenvalue {
    /// The sign, by `9.8696 < π² < 9.8697`; `None` when these do not
    /// decide it. It is exact when one of the parts is zero.
    pub fn sign(&self, ctx: &Ctx<'_>) -> Result<Option<i32>, Error> {
        let run = ctx.run();
        if self.pi_squared.is_zero() {
            return Ok(Some(self.constant.signum()));
        }
        let mut signs = [0; 2];
        for (sign, bound) in signs.iter_mut().zip([98_696, 98_697]) {
            let bound = Rational::from_i128_ratio(bound, 10_000)?;
            *sign = self
                .pi_squared
                .multiply(&bound, run)?
                .add(&self.constant, run)?
                .signum();
        }
        Ok((signs[0] == signs[1] && signs[0] != 0).then_some(signs[0]))
    }
}

impl ConstantSpectrum {
    /// `λₙ` for `n ≥ 1`.
    pub fn eigenvalue(&self, ctx: &Ctx<'_>, n: u32) -> Result<Eigenvalue, Error> {
        let run = ctx.run();
        let index = Rational::from_i128_ratio(i128::from(n), 1)?;
        let rate = index
            .subtract(&self.shift, run)?
            .divide(&self.length, run)?;
        Ok(Eigenvalue {
            pi_squared: self
                .p
                .multiply(&rate.multiply(&rate, run)?, run)?
                .divide(&self.w, run)?,
            constant: self.q.divide(&self.w, run)?,
        })
    }

    /// Whether zero is an eigenvalue. `π²` is irrational, so that
    /// `p ωₙ² + q = 0` with rational numbers needs `ωₙ = 0` and `q = 0`.
    pub fn has_eigenvalue_zero(&self) -> bool {
        self.shift == Rational::ONE && self.q.is_zero()
    }

    /// The zeros of the eigenfunction for `λₙ` in the open interval, as the
    /// numbers `t` with `x = a + t (b - a)`: the check that the list has
    /// every eigenvalue is that there are `n - 1` of them.
    pub fn zeros(&self, ctx: &Ctx<'_>, n: u32) -> Result<Vec<Rational>, Error> {
        let run = ctx.run();
        let frequency = Rational::from_i128_ratio(i128::from(n), 1)?.subtract(&self.shift, run)?;
        if frequency.is_zero() {
            return Ok(Vec::new());
        }
        // sin(π f t) = 0 at f t = 1, 2, …; cos(π f t) = 0 at f t = 1/2, 3/2, …
        let mut phase = if self.is_sine {
            Rational::ONE
        } else {
            Rational::from_i128_ratio(1, 2)?
        };
        let mut zeros = Vec::new();
        while phase < frequency {
            ctx.check()?;
            zeros.push(phase.divide(&frequency, run)?);
            phase = phase.add(&Rational::ONE, run)?;
        }
        Ok(zeros)
    }
}
