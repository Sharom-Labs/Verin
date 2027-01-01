//! The data of an answer as expressions.
//!
//! A sum or product over the roots of an irreducible polynomial is written
//! out: a root of degree one is rational in the parameters, of degree two
//! has a square root, and above that is the exact algebraic number of
//! `root_of`, which needs a polynomial without parameters.

use verin_kernel::{BuiltinFunction as F, Ctx, Error, Expr, Integer, Rational, Value as Argument};
use verin_polynomials::MultivariateIntegerPolynomial;

use crate::build;
use crate::difference_field::{Element, Tower};
use crate::field::{ConstantField, Field, Fraction};
use crate::infinite::hypergeometric::{Condition, Value};
use crate::infinite::rational::PolygammaSum;
use crate::infinite::telescoped::LimitValue;
use crate::polynomial::Polynomial;
use crate::product::GammaQuotient;
use crate::reading::{Constant, Constants, Reader};
use crate::sequence::Sequence;

/// The most terms written out to move an argument by an integer.
const STEPS: i64 = 64;

impl<'c, 'w> Reader<'_, '_, 'c, 'w> {
    pub fn constant(&self, a: &Constant) -> Result<Expr, Error> {
        let numerator = self.parameter_polynomial(&a.numerator)?;
        let denominator = self.parameter_polynomial(&a.denominator)?;
        if denominator == build::integer(self.ctx(), 1)? {
            return Ok(numerator);
        }
        build::divide(self.ctx(), numerator, denominator)
    }

    pub fn parameter_polynomial(&self, p: &MultivariateIntegerPolynomial) -> Result<Expr, Error> {
        polynomial_expression(self.ctx(), &self.parameters.expressions, p)
    }

    pub fn polynomial(&self, p: &Polynomial<Constant>) -> Result<Expr, Error> {
        let ctx = self.ctx();
        let mut terms = Vec::new();
        for (power, c) in p.coefficients().iter().enumerate() {
            if self.f.constants.is_zero(c) {
                continue;
            }
            let c = self.constant(c)?;
            terms.push(match power {
                0 => c,
                1 => build::multiply(ctx, &[c, self.n])?,
                _ => build::multiply(ctx, &[c, build::power(ctx, self.n, power as i64)?])?,
            });
        }
        build::add(ctx, &terms)
    }

    /// A function of the index, without divisions by the parameters that it
    /// does not need.
    pub fn fraction(&self, a: &Fraction<Constant>) -> Result<Expr, Error> {
        let form = crate::validity::cleared(self.f.constants, a)?;
        let ctx = self.ctx();
        let numerator = build::multiply(
            ctx,
            &[
                self.parameter_polynomial(&form.factor.numerator)?,
                self.polynomial(&form.numerator)?,
            ],
        )?;
        let denominator = build::multiply(
            ctx,
            &[
                self.parameter_polynomial(&form.factor.denominator)?,
                self.polynomial(&form.denominator)?,
            ],
        )?;
        if denominator == build::integer(ctx, 1)? {
            return Ok(numerator);
        }
        build::divide(ctx, numerator, denominator)
    }

    /// The roots of a monic irreducible polynomial.
    pub fn roots(&self, modulus: &Polynomial<Constant>) -> Result<Option<Vec<Expr>>, Error> {
        let (k, ctx) = (self.f.constants, self.ctx());
        Ok(match modulus.degree_or_zero() {
            0 => Some(Vec::new()),
            1 => Some(vec![self.constant(&k.negate(&modulus.coefficient(k, 0))?)?]),
            2 => {
                let b = modulus.coefficient(k, 1);
                let c = modulus.coefficient(k, 0);
                let discriminant =
                    k.subtract(&k.multiply(&b, &b)?, &k.multiply(&k.integer(4)?, &c)?)?;
                let half = build::ratio(ctx, 1, 2)?;
                let middle = self.constant(&k.divide(&b, &k.integer(-2)?)?)?;
                let root = build::square_root(ctx, self.constant(&discriminant)?)?;
                let offset = build::multiply(ctx, &[half, root])?;
                Some(vec![
                    build::add(ctx, &[middle, offset])?,
                    build::subtract(ctx, middle, offset)?,
                ])
            }
            degree => {
                if k.is_generic() || ctx.operation("root_of").is_none() {
                    return Ok(None);
                }
                let p = self.polynomial(modulus)?;
                let mut found = Vec::with_capacity(degree);
                for index in 0..degree as i64 {
                    found.push(build::operation(
                        ctx,
                        "root_of",
                        &[
                            Argument::Expr(p),
                            Argument::Expr(self.n),
                            Argument::Integer(Integer::from_i64(index)),
                        ],
                    )?);
                }
                Some(found)
            }
        })
    }

    /// A polynomial in `at`.
    fn polynomial_at(&self, p: &Polynomial<Constant>, at: Expr) -> Result<Expr, Error> {
        let ctx = self.ctx();
        let mut value = build::integer(ctx, 0)?;
        for c in p.coefficients().iter().rev() {
            value = build::add(
                ctx,
                &[build::multiply(ctx, &[value, at])?, self.constant(c)?],
            )?;
        }
        Ok(value)
    }

    /// `Σ u(n, t) Π t a/b` over the roots `t`, for `n ≥ from`.
    pub fn sequence(&self, sequence: &Sequence<Constant>) -> Result<Option<Expr>, Error> {
        let (k, ctx) = (self.f.constants, self.ctx());
        let mut total = Vec::new();
        for term in &sequence.terms {
            let Some(roots) = self.roots(&term.modulus)? else {
                return Ok(None);
            };
            let product = GammaQuotient {
                from: sequence.from,
                scale: k.one(),
                factors: k
                    .factor(&term.numerator)?
                    .into_iter()
                    .map(|(factor, multiplicity)| (factor, multiplicity as i64))
                    .chain(
                        k.factor(&term.denominator)?
                            .into_iter()
                            .map(|(factor, multiplicity)| (factor, -(multiplicity as i64))),
                    )
                    .collect(),
            };
            let Some(product) = self.gamma_quotient(&product)? else {
                return Ok(None);
            };
            let steps = self.steps(sequence.from)?;
            for root in roots {
                // u(n, t): the coefficients of the powers of n at t.
                let side = |p: &Polynomial<Polynomial<Constant>>| -> Result<Expr, Error> {
                    let mut terms = Vec::new();
                    for (power, c) in p.coefficients().iter().enumerate() {
                        let c = self.polynomial_at(c, root)?;
                        let power = build::power(ctx, self.n, power as i64)?;
                        terms.push(build::multiply(ctx, &[c, power])?);
                    }
                    build::add(ctx, &terms)
                };
                let multiplier = build::divide(
                    ctx,
                    side(&term.multiplier.numerator)?,
                    side(&term.multiplier.denominator)?,
                )?;
                let power = ctx.power(root, steps)?;
                total.push(build::multiply(ctx, &[multiplier, power, product])?);
            }
        }
        Ok(Some(build::add(ctx, &total)?))
    }

    /// `n - from`.
    fn steps(&self, from: i64) -> Result<Expr, Error> {
        let ctx = self.ctx();
        build::add(ctx, &[self.n, build::integer(ctx, from.saturating_neg())?])
    }

    /// The product at `n`, where it is defined.
    pub fn gamma_quotient(&self, value: &GammaQuotient<Constant>) -> Result<Option<Expr>, Error> {
        let ctx = self.ctx();
        let steps = self.steps(value.from)?;
        let mut factors = vec![ctx.power(self.constant(&value.scale)?, steps)?];
        for (modulus, exponent) in &value.factors {
            let Some(roots) = self.roots(modulus)? else {
                return Ok(None);
            };
            for root in roots {
                let whole = build::rational_value(ctx, root)?
                    .filter(Rational::is_integer)
                    .and_then(|root| root.numerator().to_i64());
                let quotient = match whole {
                    // (-1)^(n-m) (s-m)!/(s-n)!
                    Some(s) if s >= value.from => {
                        let sign = ctx.power(build::integer(ctx, -1)?, steps)?;
                        let above = self.gamma(build::integer(ctx, s - value.from + 1)?)?;
                        let below = build::subtract(ctx, build::integer(ctx, s + 1)?, self.n)?;
                        build::multiply(
                            ctx,
                            &[sign, build::divide(ctx, above, self.gamma(below)?)?],
                        )?
                    }
                    _ => {
                        let above = self.gamma(build::subtract(ctx, self.n, root)?)?;
                        let start = build::integer(ctx, value.from)?;
                        let below = self.gamma(build::subtract(ctx, start, root)?)?;
                        build::divide(ctx, above, below)?
                    }
                };
                factors.push(build::power(ctx, quotient, *exponent)?);
            }
        }
        Ok(Some(build::multiply(ctx, &factors)?))
    }

    /// The limit of a product that converges to a value other than zero.
    pub fn gamma_limit(&self, value: &GammaQuotient<Constant>) -> Result<Option<Expr>, Error> {
        let ctx = self.ctx();
        let start = build::integer(ctx, value.from)?;
        let mut factors = Vec::new();
        for (modulus, exponent) in &value.factors {
            let Some(roots) = self.roots(modulus)? else {
                return Ok(None);
            };
            for root in roots {
                let gamma = self.gamma(build::subtract(ctx, start, root)?)?;
                factors.push(build::power(ctx, gamma, -exponent)?);
            }
        }
        Ok(Some(build::multiply(ctx, &factors)?))
    }

    fn gamma(&self, argument: Expr) -> Result<Expr, Error> {
        build::call(self.ctx(), "gamma_function", &[argument])
    }

    fn pi(&self) -> Result<Expr, Error> {
        build::call(self.ctx(), "pi", &[])
    }

    /// An element of a tower, with expressions for its sums.
    pub fn element_expression(
        &self,
        tower: &Tower<'_, Constants<'c, 'w>>,
        e: &Element<Constant>,
        sums: &[Expr],
    ) -> Result<Option<Expr>, Error> {
        let ctx = self.ctx();
        let (f, k) = (self.f, self.f.constants);
        let mut products = Vec::with_capacity(tower.products().len());
        for ratio in tower.products() {
            let value = crate::product::finite_product(f, ratio, &[], tower.from)?;
            let Some(product) = self.gamma_quotient(&value.value)? else {
                return Ok(None);
            };
            products.push(product);
        }
        let mut terms = Vec::new();
        for (key, coefficient) in e.terms() {
            k.check()?;
            let mut factors = vec![self.fraction(coefficient)?];
            if key.sign {
                factors.push(ctx.power(build::integer(ctx, -1)?, self.steps(tower.from)?)?);
            }
            for (base, exponent) in products.iter().zip(&key.products) {
                if *exponent != 0 {
                    factors.push(build::power(ctx, *base, i64::from(*exponent))?);
                }
            }
            for (index, exponent) in key.sums.iter().enumerate() {
                if *exponent != 0 {
                    let Some(sum) = sums.get(index) else {
                        return Ok(None);
                    };
                    factors.push(build::power(ctx, *sum, i64::from(*exponent))?);
                }
            }
            terms.push(build::multiply(ctx, &factors)?);
        }
        Ok(Some(build::add(ctx, &terms)?))
    }

    /// The limit of a telescoper, with expressions for the infinite sums.
    pub fn limit_value(
        &self,
        value: &LimitValue<Constant>,
        sums: &[Expr],
    ) -> Result<Option<Expr>, Error> {
        let ctx = self.ctx();
        let mut terms = vec![self.constant(&value.constant)?];
        for (exponents, c) in &value.terms {
            let mut factors = vec![self.constant(c)?];
            for (index, exponent) in exponents.iter().enumerate() {
                if *exponent != 0 {
                    let Some(sum) = sums.get(index) else {
                        return Ok(None);
                    };
                    factors.push(build::power(ctx, *sum, i64::from(*exponent))?);
                }
            }
            terms.push(build::multiply(ctx, &factors)?);
        }
        Ok(Some(build::add(ctx, &terms)?))
    }

    /// The value of a hypergeometric series; gamma functions in the
    /// denominator at a pole make it zero. `None` where the value is zero or
    /// not according to a symbol, and no quotient of gamma functions says so.
    pub fn series_value(&self, value: &Value<Constant>) -> Result<Option<Expr>, Error> {
        let (k, ctx) = (self.f.constants, self.ctx());
        let mut factors = vec![self.constant(&value.scale)?];
        for (argument, above) in &value.gammas {
            if is_pole(k, argument) {
                if *above {
                    return Err(crate::internal("a value has a pole that was not excluded"));
                }
                return Ok(Some(build::integer(ctx, 0)?));
            }
            let gamma = self.gamma(self.constant(argument)?)?;
            factors.push(if *above {
                gamma
            } else {
                build::power(ctx, gamma, -1)?
            });
        }
        for (base, exponent) in &value.powers {
            factors.push(ctx.power(self.constant(base)?, self.constant(exponent)?)?);
        }
        if value.root_of_pi != 0 {
            let exponent = build::ratio(ctx, value.root_of_pi, 2)?;
            factors.push(ctx.power(self.pi()?, exponent)?);
        }
        for (base, count, above) in &value.pochhammers {
            // For a small number c the factors are multiplied.
            if let Some(count) = k
                .integer_value(count)
                .filter(|count| (0..=STEPS).contains(count))
            {
                let mut product = k.one();
                for step in 0..count {
                    product = k.multiply(&product, &k.add(base, &k.integer(step)?)?)?;
                }
                if k.is_zero(&product) {
                    if *above {
                        return Ok(Some(build::integer(ctx, 0)?));
                    }
                    return Err(crate::internal("a value has a pole that was not excluded"));
                }
                let product = if *above {
                    product
                } else {
                    k.inverse(&product)?
                };
                factors.push(self.constant(&product)?);
                continue;
            }
            // (b)_c = Γ(b+c)/Γ(b), or (-1)^c Γ(1-b)/Γ(1-b-c) where b or b+c
            // is a number that is a pole. For b+c ≤ 0 and an integer c ≥ 0
            // no factor is zero.
            if *above && is_pole(k, base) {
                return Ok(None);
            }
            let (top, bottom) = if is_pole(k, base) || is_pole(k, &k.add(base, count)?) {
                let top = k.subtract(&k.one(), base)?;
                let bottom = k.subtract(&top, count)?;
                factors.push(ctx.power(build::integer(ctx, -1)?, self.constant(count)?)?);
                (top, bottom)
            } else {
                (k.add(base, count)?, base.clone())
            };
            let value = build::divide(
                ctx,
                self.gamma(self.constant(&top)?)?,
                self.gamma(self.constant(&bottom)?)?,
            )?;
            factors.push(if *above {
                value
            } else {
                build::power(ctx, value, -1)?
            });
        }
        if let Some(exponent) = &value.exponential {
            factors.push(build::exponential(ctx, self.constant(exponent)?)?);
        }
        Ok(Some(build::multiply(ctx, &factors)?))
    }

    /// Where the written value is defined: a gamma function has no value at
    /// its poles, also below the line, where the theorem has the value zero.
    /// Numbers were looked at when the value was written.
    pub fn poles_of_value(
        &self,
        value: &Value<Constant>,
    ) -> Result<Vec<Condition<Constant>>, Error> {
        let k = self.f.constants;
        // Then the value is zero, and nothing else of it is written.
        if value
            .gammas
            .iter()
            .any(|(a, above)| !above && is_pole(k, a))
        {
            return Ok(Vec::new());
        }
        let mut arguments: Vec<Constant> = value.gammas.iter().map(|(a, _)| a.clone()).collect();
        for (base, count, _) in &value.pochhammers {
            if k.integer_value(count)
                .is_some_and(|count| (0..=STEPS).contains(&count))
            {
                continue;
            }
            let end = k.add(base, count)?;
            if is_pole(k, base) || is_pole(k, &end) {
                arguments.push(k.subtract(&k.one(), base)?);
                arguments.push(k.subtract(&k.one(), &end)?);
            } else {
                arguments.extend([base.clone(), end]);
            }
        }
        let mut found = Vec::new();
        for argument in arguments {
            let condition = Condition::NotNonpositiveInteger(argument.clone());
            if k.rational_value(&argument).is_none() && !found.contains(&condition) {
                found.push(condition);
            }
        }
        Ok(found)
    }

    /// A hypothesis about constants as one about expressions.
    pub fn condition(&self, condition: &Condition<Constant>) -> Result<Condition<Expr>, Error> {
        Ok(match condition {
            Condition::PositiveRealPart(e) => Condition::PositiveRealPart(self.constant(e)?),
            Condition::NotNonpositiveInteger(e) => {
                Condition::NotNonpositiveInteger(self.constant(e)?)
            }
            Condition::NonnegativeInteger(e) => Condition::NonnegativeInteger(self.constant(e)?),
            Condition::PochhammerNonzero { base, count } => Condition::PochhammerNonzero {
                base: self.constant(base)?,
                count: self.constant(count)?,
            },
            Condition::InUnitDisk(e) => Condition::InUnitDisk(self.constant(e)?),
            Condition::InBinomialDisk { argument, border } => Condition::InBinomialDisk {
                argument: self.constant(argument)?,
                border: self.constant(border)?,
            },
        })
    }

    /// A sum of polygamma functions, in simpler terms where there are some:
    /// rational numbers and `ψ(1)`, which cancels, at positive integers;
    /// zeta values for higher orders at positive rational numbers; and the
    /// cotangent for two roots whose sum is an integer and whose residues
    /// are opposite (NIST Digital Library of Mathematical Functions, 5.5.2
    /// and 5.5.4).
    pub fn polygamma_sum(&self, sum: &PolygammaSum<Constant>) -> Result<Option<Expr>, Error> {
        let (k, ctx) = (self.f.constants, self.ctx());
        let mut terms = Vec::new();
        let mut at_one = k.zero();
        for part in &sum.parts {
            let Some(roots) = self.roots(&part.modulus)? else {
                return Ok(None);
            };
            for (index, c) in part.coefficients.iter().enumerate() {
                if c.is_zero() {
                    continue;
                }
                let order = index as i64 + 1;
                if let [root] = roots[..] {
                    let c = c.coefficient(k, 0);
                    let at = k.add(&k.integer(sum.from)?, &part.modulus.coefficient(k, 0))?;
                    let positive = k.rational_value(&at).filter(|at| at.signum() > 0);
                    let steps = positive
                        .as_ref()
                        .filter(|at| at.is_integer())
                        .and_then(|at| at.numerator().to_i64())
                        .filter(|at| *at <= STEPS);
                    if let Some(steps) = steps {
                        // Σ_{i≥m} i^(-j): the whole series less its start.
                        let mut start = k.zero();
                        for i in 1..steps {
                            let mut power = k.ratio(1, i)?;
                            for _ in 1..order {
                                power = k.multiply(&power, &k.ratio(1, i)?)?;
                            }
                            start = k.add(&start, &power)?;
                        }
                        terms.push(self.constant(&k.negate(&k.multiply(&c, &start)?)?)?);
                        if order == 1 {
                            at_one = k.subtract(&at_one, &c)?;
                        } else {
                            let zeta =
                                build::call(ctx, "zeta_function", &[build::integer(ctx, order)?])?;
                            terms.push(build::multiply(ctx, &[self.constant(&c)?, zeta])?);
                        }
                        continue;
                    }
                    if order > 1 && positive.is_some() {
                        let zeta = build::call(
                            ctx,
                            "zeta_function",
                            &[build::integer(ctx, order)?, self.constant(&at)?],
                        )?;
                        terms.push(build::multiply(ctx, &[self.constant(&c)?, zeta])?);
                        continue;
                    }
                    terms.push(self.polygamma_term(self.constant(&c)?, root, sum.from, order)?);
                    continue;
                }
                if order == 1
                    && let Some(value) = self.reflected(&part.modulus, c, &roots, sum.from)?
                {
                    terms.push(value);
                    continue;
                }
                for &root in &roots {
                    let c = self.polynomial_at(c, root)?;
                    terms.push(self.polygamma_term(c, root, sum.from, order)?);
                }
            }
        }
        if !k.is_zero(&at_one) {
            let one = build::integer(ctx, 1)?;
            let psi = build::call(ctx, "polygamma", &[one, build::integer(ctx, 0)?])?;
            terms.push(build::multiply(ctx, &[self.constant(&at_one)?, psi])?);
        }
        Ok(Some(build::add(ctx, &terms)?))
    }

    /// `(-1)^j c/(j-1)! ψ^(j-1)(from - root)`.
    fn polygamma_term(&self, c: Expr, root: Expr, from: i64, order: i64) -> Result<Expr, Error> {
        let ctx = self.ctx();
        let mut scale =
            Rational::from_integer(Integer::from_i64(if order % 2 == 0 { 1 } else { -1 }));
        for factor in 2..order {
            scale = scale.divide(
                &Rational::from_integer(Integer::from_i64(factor)),
                ctx.run(),
            )?;
        }
        let at = build::subtract(ctx, build::integer(ctx, from)?, root)?;
        let psi = build::call(ctx, "polygamma", &[at, build::integer(ctx, order - 1)?])?;
        build::multiply(ctx, &[build::rational(ctx, &scale)?, c, psi])
    }

    /// `-Σ_s c(s) ψ(a-s)` for the two roots `s` of `x² + b x + d` with an
    /// integer `b` and `c(s₁) + c(s₂) = 0`. With `w = a - s₁` and
    /// `M = 2a + b`, the other argument is `M - w`, and
    /// `ψ(M-w) - ψ(w) = π cot(πw) ± Σ 1/(j-w)`, `cot(πw) = -cot(πs₁)`.
    fn reflected(
        &self,
        modulus: &Polynomial<Constant>,
        c: &Polynomial<Constant>,
        roots: &[Expr],
        from: i64,
    ) -> Result<Option<Expr>, Error> {
        let (k, ctx) = (self.f.constants, self.ctx());
        let &[root, _] = roots else {
            return Ok(None);
        };
        let linear = modulus.coefficient(k, 1);
        let Some(b) = k.integer_value(&linear) else {
            return Ok(None);
        };
        // c(s₁) + c(s₂) = 2 c₀ - b c₁
        let total = k.subtract(
            &k.multiply(&k.integer(2)?, &c.coefficient(k, 0))?,
            &k.multiply(&linear, &c.coefficient(k, 1))?,
        )?;
        let middle = from.saturating_mul(2).saturating_add(b);
        if !k.is_zero(&total) || middle.saturating_abs() > STEPS {
            return Ok(None);
        }
        // For some values of a symbol both roots can be integers before
        // `from`. The sum exists there, and the cotangent does not. Up to
        // M = 2 that is only a double root, which is excluded already.
        if middle > 2 && !modulus.coefficients().iter().all(|c| k.is_constant(c)) {
            return Ok(None);
        }
        let angle = build::multiply(ctx, &[self.pi()?, root])?;
        let cotangent = build::divide(
            ctx,
            ctx.construct_builtin(F::Cos, &[angle])?,
            ctx.construct_builtin(F::Sin, &[angle])?,
        )?;
        let mut terms = vec![build::multiply(
            ctx,
            &[build::integer(ctx, -1)?, self.pi()?, cotangent],
        )?];
        // 1/(j - w) = 1/(s₁ + j - a), for 1 ≤ j < M, or less those for
        // M ≤ j ≤ 0. Both roots give the same value, so the sum times c(s₁)
        // is symmetric.
        let (range, sign) = if middle >= 1 {
            (1..middle, 1)
        } else {
            (middle..1, -1)
        };
        for j in range {
            let below = build::add(ctx, &[root, build::integer(ctx, j - from)?])?;
            terms.push(build::multiply(
                ctx,
                &[build::integer(ctx, sign)?, build::power(ctx, below, -1)?],
            )?);
        }
        let c = self.polynomial_at(c, root)?;
        Ok(Some(build::multiply(ctx, &[c, build::add(ctx, &terms)?])?))
    }
}

/// Whether this is a number at which the gamma function has a pole.
fn is_pole(k: &Constants<'_, '_>, a: &Constant) -> bool {
    k.rational_value(a)
        .is_some_and(|value| value.is_integer() && value.signum() <= 0)
}

/// A polynomial in `variables` as an expression.
fn polynomial_expression(
    ctx: &Ctx<'_>,
    variables: &[Expr],
    p: &MultivariateIntegerPolynomial,
) -> Result<Expr, Error> {
    let mut terms = Vec::with_capacity(p.terms().len());
    for (monomial, value) in p.terms() {
        let mut factors = Vec::new();
        if *value != Integer::ONE || monomial.total_degree() == 0 {
            factors.push(ctx.integer(value.clone())?);
        }
        for (variable, &exponent) in variables.iter().zip(monomial.exponents()) {
            match exponent {
                0 => {}
                1 => factors.push(*variable),
                _ => factors.push(build::power(ctx, *variable, i64::from(exponent))?),
            }
        }
        terms.push(build::multiply(ctx, &factors)?);
    }
    build::add(ctx, &terms)
}
