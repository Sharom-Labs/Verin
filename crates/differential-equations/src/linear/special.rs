//! Solutions of an equation of order two in Airy, Bessel, and
//! hypergeometric functions, written from the forms of [`crate::special`].
//!
//! These stay apart from the families of an [`Answer`](crate::Answer),
//! since another check carries them. The change of the variable is an
//! identity between rational functions, which [`crate::special::solve`] has
//! compared. That the named function solves its own equation is a theorem
//! about it and no computation here. What is added are the factors
//! `|ξ'|^(-1/2)` and `exp(-∫ p/2)`, whose rules hold on each interval where
//! `ξ'` has no zero.

use verin_kernel::{BuiltinFunction as F, Error, Expr, Truth};

use crate::build;
use crate::field::{ConstantField, Field, Fraction, FunctionField, ParameterField};
use crate::kovacic::normal_form;
use crate::operator::{Operator, monic};
use crate::problem::{Solver, SpecialFamily};
use crate::reading::{self, Constant, Reader};
use crate::special::{self, NamedForm};

/// The solutions of `Σ cᵢ y⁽ⁱ⁾ = 0` of order two on the real line, a basis
/// for each region; empty when no form was found, which proves nothing.
pub fn families(
    solver: &Solver<'_, '_>,
    x: Expr,
    coefficients: &[Expr],
) -> Result<Vec<SpecialFamily>, Error> {
    let ctx = solver.ctx;
    if coefficients.len() != 3 {
        return Ok(Vec::new());
    }
    let Some(parameters) = reading::parameters(ctx, x, coefficients)? else {
        return Ok(Vec::new());
    };
    let k = ParameterField::new(ctx, parameters.expressions.len());
    k.recording.set(true);
    let f = FunctionField::new(&k);
    let reader = Reader::new(&f, x, &parameters)?;
    if !reader.real {
        return Ok(Vec::new());
    }
    let coefficients = coefficients
        .iter()
        .map(|c| reader.read(*c))
        .collect::<Result<Vec<_>, _>>()?;
    let operator = Operator::new(&f, coefficients);
    if operator.order() != 2 {
        return Ok(Vec::new());
    }
    let operator = monic(&f, &operator)?;
    let p = operator.coefficient(&f, 1);
    let r = normal_form(&f, &p, &operator.coefficient(&f, 0))?;
    let Some(form) = special::solve(&f, &r)? else {
        return Ok(Vec::new());
    };
    let writer = Writer {
        solver,
        reader: &reader,
        scale: reader.exponential_of_integral(solver.services, &p, &k.ratio(-1, 2)?)?,
    };
    let bases = match &form {
        NamedForm::Airy { argument } => writer.airy(argument)?,
        NamedForm::Bessel {
            argument_squared,
            order_squared,
        } => writer.bessel(argument_squared, order_squared)?,
        NamedForm::Whittaker {
            scale,
            argument,
            k,
            order_squared,
        } => writer.whittaker(scale, argument, k, order_squared)?,
        NamedForm::Gauss {
            argument,
            at_zero,
            at_one,
            at_infinity,
        } => writer.gauss(argument, [at_zero, at_one, at_infinity])?,
    };
    let nonzero = reader.recorded()?;
    Ok(bases
        .into_iter()
        .map(|(functions, conditions)| SpecialFamily {
            is_basis: functions.len() == 2,
            functions,
            conditions,
            nonzero: nonzero.clone(),
            form: form.clone(),
        })
        .collect())
}

/// Solutions and where they hold.
type Region = (Vec<Expr>, Vec<Expr>);

struct Writer<'s, 'a, 'w, 'f, 'b, 'c> {
    solver: &'s Solver<'a, 'w>,
    reader: &'s Reader<'f, 'b, 'c, 'w>,
    /// `exp(-∫ p/2)`.
    scale: Expr,
}

impl Writer<'_, '_, '_, '_, '_, '_> {
    /// `|ξ'|^(-1/2)` and the condition `ξ' ≠ 0`.
    fn amplitude(&self, argument: &Fraction<Constant>) -> Result<(Expr, Expr), Error> {
        let ctx = self.solver.ctx;
        let slope = self.reader.fraction(&self.reader.f.derivative(argument)?)?;
        let power = ctx.power(build::magnitude(ctx, slope)?, build::ratio(ctx, -1, 2)?)?;
        Ok((power, build::nonzero(ctx, slope)?))
    }

    fn strict(&self, greater: Expr, less: Expr) -> Result<Expr, Error> {
        self.solver
            .ctx
            .construct_builtin(F::Greater, &[greater, less])
    }

    /// The conditions, or `None` when one of them fails everywhere.
    fn conditions(&self, all: &[Expr]) -> Result<Option<Vec<Expr>>, Error> {
        let ctx = self.solver.ctx;
        let mut kept = Vec::new();
        for &condition in all {
            if build::decide(ctx, condition)? == Truth::False {
                return Ok(None);
            }
            build::add_condition(ctx, &mut kept, condition)?;
        }
        Ok(Some(kept))
    }

    /// The root `≥ 0` of a real constant, with the condition that it is
    /// real.
    fn root(&self, square: &Constant, conditions: &mut Vec<Expr>) -> Result<Expr, Error> {
        let ctx = self.solver.ctx;
        let value = self.reader.constant(square)?;
        if let Some(root) = self.reader.f.constants.square_root(square)? {
            let root = self.reader.constant(&root)?;
            return build::magnitude(ctx, root);
        }
        conditions.push(build::nonnegative(ctx, value)?);
        build::square_root(ctx, value)
    }

    /// Whether the root of `square` is known to be no integer after
    /// multiplication with `factor`.
    fn is_not_integer(&self, square: &Constant, factor: i64) -> Result<bool, Error> {
        let k = self.reader.f.constants;
        let Some(value) = k.rational_value(square) else {
            return Ok(false);
        };
        if value.signum() < 0 {
            return Ok(false);
        }
        let scaled = k.multiply(square, &k.integer(factor * factor)?)?;
        Ok(match k.square_root(&scaled)? {
            Some(root) => k.integer_value(&root).is_none(),
            // An irrational root of a rational number.
            None => true,
        })
    }

    fn airy(&self, argument: &Fraction<Constant>) -> Result<Vec<Region>, Error> {
        let ctx = self.solver.ctx;
        let (amplitude, moving) = self.amplitude(argument)?;
        let Some(conditions) = self.conditions(&[moving])? else {
            return Ok(Vec::new());
        };
        let argument = self.reader.fraction(argument)?;
        let mut functions = Vec::with_capacity(2);
        for name in ["airy_ai", "airy_bi"] {
            let value = build::call(ctx, name, &[argument])?;
            functions.push(build::multiply(ctx, &[self.scale, amplitude, value])?);
        }
        Ok(vec![(functions, conditions)])
    }

    /// `|ξ²/(ξ²)'|^(1/2)` times `I_ν(ξ), K_ν(ξ)`, or for `ξ² < 0`
    /// `J_ν(|ξ|), Y_ν(|ξ|)`: independent for every order.
    fn bessel(
        &self,
        square: &Fraction<Constant>,
        order_squared: &Constant,
    ) -> Result<Vec<Region>, Error> {
        let ctx = self.solver.ctx;
        let f = self.reader.f;
        let mut always = Vec::new();
        let order = self.root(order_squared, &mut always)?;
        let slope = f.logarithmic_derivative(square)?;
        let slope = self.reader.fraction(&slope)?;
        always.push(build::nonzero(ctx, slope)?);
        let amplitude = ctx.power(build::magnitude(ctx, slope)?, build::ratio(ctx, -1, 2)?)?;
        let zero = build::integer(ctx, 0)?;
        let mut regions = Vec::new();
        for (sign, names) in [
            (
                1,
                ["modified_bessel_first_kind", "modified_bessel_second_kind"],
            ),
            (-1, ["bessel_first_kind", "bessel_second_kind"]),
        ] {
            let value = f.scale(square, &f.constants.integer(sign)?)?;
            let value = self.reader.fraction(&value)?;
            let value = build::rewritten(ctx, "factor", value)?;
            let mut needed = always.clone();
            needed.push(self.strict(value, zero)?);
            let Some(conditions) = self.conditions(&needed)? else {
                continue;
            };
            let argument = build::square_root(ctx, value)?;
            let mut functions = Vec::with_capacity(2);
            for name in names {
                let value = build::call(ctx, name, &[argument, order])?;
                functions.push(build::multiply(ctx, &[self.scale, amplitude, value])?);
            }
            regions.push((functions, conditions));
        }
        Ok(regions)
    }

    fn hypergeometric(&self, upper: &[Expr], lower: Expr, at: Expr) -> Result<Expr, Error> {
        let ctx = self.solver.ctx;
        let upper = ctx.construct_builtin(F::Tuple, upper)?;
        let lower = ctx.construct_builtin(F::Tuple, &[lower])?;
        build::call(ctx, "hypergeometric", &[at, upper, lower])
    }

    /// `M_{κ,±μ}(ξ) = ξ^(1/2 ± μ) exp(-ξ/2) ₁F₁(1/2 ± μ - κ; 1 ± 2μ; ξ)`. The
    /// one with `-μ` only where `2 μ` is known to be no integer.
    fn whittaker(
        &self,
        scale: &Constant,
        argument: &Fraction<Constant>,
        first: &Constant,
        order_squared: &Constant,
    ) -> Result<Vec<Region>, Error> {
        let ctx = self.solver.ctx;
        let (amplitude, moving) = self.amplitude(argument)?;
        let eta = self.reader.fraction(argument)?;
        let mut needed = vec![moving, build::nonzero(ctx, eta)?];
        let positive = self.strict(self.reader.constant(scale)?, build::integer(ctx, 0)?)?;
        needed.push(positive);
        let order = self.root(order_squared, &mut needed)?;
        let root = self.root(scale, &mut needed)?;
        let Some(conditions) = self.conditions(&needed)? else {
            return Ok(Vec::new());
        };
        let xi = build::multiply(ctx, &[root, eta])?;
        let kappa = build::divide(ctx, self.reader.constant(first)?, root)?;
        let decay =
            build::exponential(ctx, build::multiply(ctx, &[build::ratio(ctx, -1, 2)?, xi])?)?;
        let half = build::ratio(ctx, 1, 2)?;
        let mut functions = Vec::with_capacity(2);
        let signs: &[i64] = if self.is_not_integer(order_squared, 2)? {
            &[1, -1]
        } else {
            &[1]
        };
        for &sign in signs {
            let own = build::multiply(ctx, &[build::integer(ctx, sign)?, order])?;
            let exponent = build::add(ctx, &[half, own])?;
            let power = ctx.power(build::magnitude(ctx, xi)?, exponent)?;
            let upper = build::subtract(ctx, exponent, kappa)?;
            let lower = build::multiply(ctx, &[build::integer(ctx, 2)?, exponent])?;
            let series = self.hypergeometric(&[upper], lower, xi)?;
            functions.push(build::multiply(
                ctx,
                &[self.scale, amplitude, power, decay, series],
            )?);
        }
        Ok(vec![(functions, conditions)])
    }

    /// Around `ξ = 0`, for `ξ < 1`, and around `ξ = 1`, for `ξ > 0`.
    fn gauss(
        &self,
        argument: &Fraction<Constant>,
        differences: [&Constant; 3],
    ) -> Result<Vec<Region>, Error> {
        let f = self.reader.f;
        let [at_zero, at_one, at_infinity] = differences;
        let other = f.subtract(&f.one(), argument)?;
        let mut regions = Vec::new();
        for (argument, near, far) in [(argument, at_zero, at_one), (&other, at_one, at_zero)] {
            regions.extend(self.gauss_at_zero(argument, near, far, at_infinity)?);
        }
        Ok(regions)
    }

    /// `|ξ|^((1 ± λ)/2) (1 - ξ)^((1 - μ)/2) ₂F₁(a, b; 1 ± λ; ξ)` with
    /// `a, b = (1 ± λ - μ ± ν)/2`, for `ξ < 1`, where the principal branch is
    /// analytic. The signs of `μ` and `ν` change nothing, so that they may be
    /// imaginary; the solution with `-λ` is there only where `λ` is known to
    /// be no integer.
    fn gauss_at_zero(
        &self,
        argument: &Fraction<Constant>,
        near: &Constant,
        far: &Constant,
        at_infinity: &Constant,
    ) -> Result<Option<Region>, Error> {
        let ctx = self.solver.ctx;
        let k = self.reader.f.constants;
        let (amplitude, moving) = self.amplitude(argument)?;
        let one = build::integer(ctx, 1)?;
        let half = build::ratio(ctx, 1, 2)?;
        let xi = self.reader.fraction(argument)?;
        let mut needed = vec![moving, build::nonzero(ctx, xi)?, self.strict(one, xi)?];
        let lambda = self.root(near, &mut needed)?;
        let Some(conditions) = self.conditions(&needed)? else {
            return Ok(None);
        };
        let any_root = |square: &Constant| -> Result<Expr, Error> {
            match k.square_root(square)? {
                Some(root) => self.reader.constant(&root),
                None => build::square_root(ctx, self.reader.constant(square)?),
            }
        };
        let (mu, nu) = (any_root(far)?, any_root(at_infinity)?);
        let rest = build::subtract(ctx, one, xi)?;
        let signs: &[i64] = if self.is_not_integer(near, 1)? {
            &[1, -1]
        } else {
            &[1]
        };
        let mut functions = Vec::with_capacity(2);
        for &sign in signs {
            let own = build::multiply(ctx, &[build::integer(ctx, sign)?, lambda])?;
            let lower = build::add(ctx, &[one, own])?;
            let middle = build::subtract(ctx, lower, mu)?;
            let a = build::multiply(ctx, &[half, build::add(ctx, &[middle, nu])?])?;
            let b = build::multiply(ctx, &[half, build::subtract(ctx, middle, nu)?])?;
            let series = self.hypergeometric(&[a, b], lower, xi)?;
            let at_zero = ctx.power(
                build::magnitude(ctx, xi)?,
                build::multiply(ctx, &[half, lower])?,
            )?;
            let at_one = ctx.power(
                rest,
                build::multiply(ctx, &[half, build::subtract(ctx, one, mu)?])?,
            )?;
            functions.push(build::multiply(
                ctx,
                &[self.scale, amplitude, at_zero, at_one, series],
            )?);
        }
        Ok(Some((functions, conditions)))
    }
}
