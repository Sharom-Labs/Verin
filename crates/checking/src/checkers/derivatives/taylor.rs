//! Truncated Taylor arithmetic (jets) at a point: forward-mode automatic
//! differentiation of the input expression along one variable, exactly in
//! complex rationals and with guaranteed boxes where exact stops.
//!
//! A jet holds the coefficients `c_0 .. c_n` of `f(a + t)` around the
//! point, so `f^(k)(a) = k! c_k`. Every operation is a recurrence on
//! coefficients (Cauchy products for `·`; `e′ = e u′` for `exp`,
//! `u l′ = u′` for `log`, the coupled pair for `sin` and `cos`,
//! `u p′ = w p u′` for constant powers; the named functions in [`named`]),
//! evaluated on numbers: nothing is
//! built symbolically, and the code shares nothing with the symbolic rules
//! it checks, so a wrong rule or a wrong canonical form is refuted.

use verin_arithmetic::{Integer, Rational};
use verin_kernel::{
    BuiltinFunction, Ctx, Error, Expr, FunctionId, IdMap, NodeView, StandardDomain, Truth,
};

use crate::checkers::evaluate::{Evaluation, Evaluator};
use crate::checkers::gaussian::Gaussian;
use named::{Named, NamedFunctions};

mod cuts;
mod elliptic;
mod named;
mod piecewise;

use super::components::Component;

pub(crate) type Jet = Vec<Evaluation>;

/// Jets of the nodes of one expression along one variable, to one order.
pub(crate) struct Taylor {
    /// A symbol, or a call (`q(t)`) taken as an independent variable.
    variable: Expr,
    /// Whether the variable is real, so non-holomorphic functions (the
    /// complex components) have jets along it.
    real: bool,
    order: usize,
    memory: IdMap<Expr, Jet>,
    /// Whether each node met depends on the variable (see [`cuts`]).
    varying: IdMap<Expr, bool>,
    named: NamedFunctions,
}

fn number(value: i64) -> Evaluation {
    Evaluation::Value(Gaussian::from_i64(value))
}

/// `1/k` or `-1/k`.
fn rational(
    evaluator: &Evaluator<'_, '_>,
    numerator: i64,
    denominator: usize,
) -> Result<Evaluation, Error> {
    let value = Rational::new(
        Integer::from_i64(numerator),
        Integer::from_i64(denominator as i64),
        evaluator.ctx.run(),
    )?;
    Ok(Evaluation::Value(Gaussian::real(value)))
}

fn is_zero(value: &Evaluation) -> bool {
    matches!(value, Evaluation::Value(exact) if exact.is_zero())
}

fn builtin(b: BuiltinFunction) -> FunctionId {
    b.id()
}

impl Taylor {
    pub(crate) fn new(variable: Expr, order: usize, real: bool) -> Taylor {
        Taylor {
            variable,
            real,
            order,
            memory: IdMap::default(),
            varying: IdMap::default(),
            named: NamedFunctions::default(),
        }
    }

    /// `k! c_k`: the `k`-th derivative at the point.
    pub(crate) fn derivative(
        &mut self,
        evaluator: &mut Evaluator<'_, '_>,
        e: Expr,
    ) -> Result<Evaluation, Error> {
        let mut jet = self.jet(evaluator, e)?;
        if self.order <= 1 {
            return Ok(jet.swap_remove(self.order));
        }
        let mut factorial = number(1);
        for k in 2..=self.order {
            factorial = evaluator.apply(
                builtin(BuiltinFunction::Multiply),
                &[factorial, number(k as i64)],
            )?;
        }
        evaluator.apply(
            builtin(BuiltinFunction::Multiply),
            &[factorial, jet[self.order].clone()],
        )
    }

    /// The coefficients `c_0 .. c_order` of `e(a + t)` at the point.
    pub(crate) fn coefficients(
        &mut self,
        evaluator: &mut Evaluator<'_, '_>,
        e: Expr,
    ) -> Result<Jet, Error> {
        self.jet(evaluator, e)
    }

    fn constant(&self, value: Evaluation) -> Jet {
        let mut jet = vec![number(0); self.order + 1];
        jet[0] = value;
        jet
    }

    fn filled(&self, value: Evaluation) -> Jet {
        vec![value; self.order + 1]
    }

    fn jet(&mut self, evaluator: &mut Evaluator<'_, '_>, e: Expr) -> Result<Jet, Error> {
        if let Some(known) = self.memory.get(&e) {
            return Ok(known.clone());
        }
        evaluator.ctx.check()?;
        let mut jet = self.compute(evaluator, e)?;
        if matches!(jet[0], Evaluation::Undefined) {
            // Undefined at the point, so not differentiable there either
            // (`x + log(y)` at `y = 0`), whatever the other coefficients.
            jet = self.filled(Evaluation::Undefined);
        }
        self.memory.insert(e, jet.clone());
        Ok(jet)
    }

    fn compute(&mut self, evaluator: &mut Evaluator<'_, '_>, e: Expr) -> Result<Jet, Error> {
        if e == self.variable {
            let mut jet = self.constant(evaluator.value(e)?);
            if self.order > 0 {
                jet[1] = number(1);
            }
            return Ok(jet);
        }
        let view = evaluator.ctx.view(e)?;
        match view {
            NodeView::Symbol(_) => Ok(self.constant(evaluator.value(e)?)),
            NodeView::Apply { head, arguments } => self.application(evaluator, e, head, arguments),
            NodeView::Guarded { value, conditions } => Ok(match evaluator.all(conditions)? {
                Truth::True => self.jet(evaluator, value)?,
                Truth::False => self.filled(Evaluation::Undefined),
                Truth::Unknown | Truth::UnknownWith(_) => self.filled(Evaluation::Unknown),
            }),
            NodeView::Call {
                function,
                arguments,
            } if function == BuiltinFunction::Piecewise.id() => {
                self.piecewise(evaluator, arguments)
            }
            NodeView::Call {
                function,
                arguments,
            } => self.call(evaluator, e, function, arguments),
            _ => Ok(self.constant(evaluator.value(e)?)),
        }
    }

    fn call(
        &mut self,
        evaluator: &mut Evaluator<'_, '_>,
        e: Expr,
        function: FunctionId,
        arguments: &[Expr],
    ) -> Result<Jet, Error> {
        let mut jets = Vec::with_capacity(arguments.len());
        for &argument in arguments {
            jets.push(self.jet(evaluator, argument)?);
        }
        // A constant jet in, a constant jet out holds only where the
        // function is analytic: zero derivatives up to the order do not make
        // a varying argument constant, so `sign(x^8)` is not `sign(0)` near
        // 0. Functions not known to be analytic (cuts, components such as
        // `sign`, anything unrecognised) never take the shortcut while an
        // argument varies (B13 in docs/design/checker-extraction.md).
        if jets.iter().all(|jet| jet[1..].iter().all(is_zero))
            && !((self.has_cut(evaluator.ctx, function) || !self.analytic(evaluator.ctx, function))
                && self.any_varies(evaluator.ctx, arguments)?)
        {
            return Ok(self.constant(evaluator.value(e)?));
        }
        let ctx = evaluator.ctx;
        let is = |b: BuiltinFunction| function == b.id();
        let mut jets = jets.into_iter();
        let mut next = || jets.next().unwrap_or_default();
        if is(BuiltinFunction::Add) {
            let mut total = next();
            for jet in jets {
                total = self.add(evaluator, &total, &jet)?;
            }
            return Ok(total);
        }
        if is(BuiltinFunction::Multiply) {
            let mut total = next();
            for jet in jets {
                total = self.multiply(evaluator, &total, &jet)?;
            }
            return Ok(total);
        }
        if is(BuiltinFunction::Power) {
            let (base, exponent) = (next(), next());
            let integer_exponent = !self.varies(ctx, arguments[1])?
                && ctx
                    .facts(arguments[1])?
                    .domain
                    .standard
                    .contains(StandardDomain::INTEGERS);
            let cut = !integer_exponent && self.cut_matters(ctx, arguments[0])?;
            return self.power(evaluator, &base, &exponent, cut);
        }
        if is(BuiltinFunction::Hold) {
            return Ok(next());
        }
        let argument = next();
        if is(BuiltinFunction::Exp) {
            return self.exp(evaluator, &argument);
        }
        if is(BuiltinFunction::Log) {
            let cut = self.cut_matters(ctx, arguments[0])?;
            return self.log(evaluator, &argument, cut);
        }
        if is(BuiltinFunction::Sin) {
            return Ok(self.sine_cosine(evaluator, &argument)?.0);
        }
        if is(BuiltinFunction::Cos) {
            return Ok(self.sine_cosine(evaluator, &argument)?.1);
        }
        if is(BuiltinFunction::Tan) {
            let (sine, cosine) = self.sine_cosine(evaluator, &argument)?;
            let reciprocal = self.reciprocal(evaluator, &cosine)?;
            return self.multiply(evaluator, &sine, &reciprocal);
        }
        if let Some(kind) = elliptic::Kind::of(ctx, function, arguments)
            && !self.any_varies(ctx, &arguments[1..])?
        {
            let constants: Vec<Evaluation> = jets.map(|mut jet| jet.swap_remove(0)).collect();
            return self.elliptic(evaluator, function, kind, &argument, &constants);
        }
        if let Some(named) = self.named.of(ctx, function) {
            let second = next();
            let cut = if named == Named::ArctanXY {
                self.varies(ctx, arguments[1])?
            } else {
                self.cut_matters(ctx, arguments[0])?
            };
            return self.named(evaluator, function, named, &argument, &second, cut);
        }
        if self.real
            && let Some(component) = Component::of(ctx, function)
        {
            let cut = self.cut_matters(ctx, arguments[0])?;
            return self.component(evaluator, component, &argument, cut);
        }
        Ok(self.filled(Evaluation::Unknown))
    }

    /// A call of an undefined function: its sampled polynomial composed
    /// with the arguments' jets (Cauchy products), independently of the
    /// symbolic chain rule.
    fn application(
        &mut self,
        evaluator: &mut Evaluator<'_, '_>,
        e: Expr,
        head: Expr,
        arguments: &[Expr],
    ) -> Result<Jet, Error> {
        let mut jets = Vec::with_capacity(arguments.len());
        for &argument in arguments {
            jets.push(self.jet(evaluator, argument)?);
        }
        if jets.iter().all(|jet| jet[1..].iter().all(is_zero)) {
            return Ok(self.constant(evaluator.value(e)?));
        }
        let Some(sampled) = evaluator.sampled(head, arguments.len())? else {
            return Ok(self.filled(Evaluation::Unknown));
        };
        let real_values = |jet: &Jet| {
            jet.iter()
                .all(|c| matches!(c, Evaluation::Value(exact) if exact.is_real()))
        };
        if sampled.real && !jets.iter().all(real_values) {
            return Ok(self.filled(Evaluation::Unknown));
        }
        let mut total = self.constant(number(0));
        for (exponents, coefficient) in &sampled.terms {
            let mut product = self.constant(Evaluation::Value(coefficient.clone()));
            for (jet, &power) in jets.iter().zip(exponents) {
                for _ in 0..power {
                    product = self.multiply(evaluator, &product, jet)?;
                }
            }
            total = self.add(evaluator, &total, &product)?;
        }
        if let Evaluation::Value(value) = &total[0]
            && sampled.admits(value) == Some(false)
        {
            return Ok(self.filled(Evaluation::Unknown));
        }
        if let Some(interval) = sampled.interval
            && evaluator.within(&total[0], interval)? != Truth::True
        {
            return Ok(self.filled(Evaluation::Unknown));
        }
        Ok(total)
    }

    pub(super) fn constant_jet(&self, value: Evaluation) -> Jet {
        self.constant(value)
    }

    pub(super) fn multiply_jets(
        &self,
        evaluator: &mut Evaluator<'_, '_>,
        a: &Jet,
        b: &Jet,
    ) -> Result<Jet, Error> {
        self.multiply(evaluator, a, b)
    }

    pub(super) fn log_jet(
        &self,
        evaluator: &mut Evaluator<'_, '_>,
        u: &Jet,
        cut: bool,
    ) -> Result<Jet, Error> {
        self.log(evaluator, u, cut)
    }

    pub(super) fn power_jet(
        &self,
        evaluator: &mut Evaluator<'_, '_>,
        base: &Jet,
        exponent: &Jet,
    ) -> Result<Jet, Error> {
        self.power(evaluator, base, exponent, false)
    }

    /// Whether `function` has a branch cut (see [`cuts`]).
    fn has_cut(&mut self, ctx: &Ctx<'_>, function: FunctionId) -> bool {
        function == BuiltinFunction::Log.id()
            || function == BuiltinFunction::Power.id()
            || self
                .named
                .of(ctx, function)
                .is_some_and(|named| !matches!(named, Named::Sinh | Named::Cosh | Named::Tanh))
            || (self.real && Component::of(ctx, function) == Some(Component::Phase))
    }

    /// Whether `function` is analytic wherever it is defined and has no
    /// cut, apart from what `has_cut` reports.
    fn analytic(&mut self, ctx: &Ctx<'_>, function: FunctionId) -> bool {
        [
            BuiltinFunction::Add,
            BuiltinFunction::Multiply,
            BuiltinFunction::Power,
            BuiltinFunction::Hold,
            BuiltinFunction::Exp,
            BuiltinFunction::Log,
            BuiltinFunction::Sin,
            BuiltinFunction::Cos,
            BuiltinFunction::Tan,
        ]
        .iter()
        .any(|b| function == b.id())
            || self.named.of(ctx, function).is_some()
    }

    fn any_varies(&mut self, ctx: &Ctx<'_>, arguments: &[Expr]) -> Result<bool, Error> {
        for &argument in arguments {
            if self.varies(ctx, argument)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn sum(evaluator: &mut Evaluator<'_, '_>, terms: &[Evaluation]) -> Result<Evaluation, Error> {
        if terms.is_empty() {
            return Ok(number(0));
        }
        evaluator.apply(builtin(BuiltinFunction::Add), terms)
    }

    fn product(
        evaluator: &mut Evaluator<'_, '_>,
        factors: &[Evaluation],
    ) -> Result<Evaluation, Error> {
        evaluator.apply(builtin(BuiltinFunction::Multiply), factors)
    }

    fn add(&self, evaluator: &mut Evaluator<'_, '_>, a: &Jet, b: &Jet) -> Result<Jet, Error> {
        let mut jet = Vec::with_capacity(self.order + 1);
        for k in 0..=self.order {
            jet.push(Self::sum(evaluator, &[a[k].clone(), b[k].clone()])?);
        }
        Ok(jet)
    }

    /// The Cauchy product, truncated.
    fn multiply(&self, evaluator: &mut Evaluator<'_, '_>, a: &Jet, b: &Jet) -> Result<Jet, Error> {
        let mut jet = Vec::with_capacity(self.order + 1);
        for k in 0..=self.order {
            let mut terms = Vec::with_capacity(k + 1);
            for j in 0..=k {
                terms.push(Self::product(evaluator, &[a[j].clone(), b[k - j].clone()])?);
            }
            jet.push(Self::sum(evaluator, &terms)?);
        }
        Ok(jet)
    }

    /// `1/a`: `q_0 = 1/a_0`, `q_k = -q_0 Σ_{j=1..k} a_j q_(k-j)`.
    fn reciprocal(&self, evaluator: &mut Evaluator<'_, '_>, a: &Jet) -> Result<Jet, Error> {
        let first =
            evaluator.apply(builtin(BuiltinFunction::Power), &[a[0].clone(), number(-1)])?;
        let mut jet = vec![first.clone()];
        for k in 1..=self.order {
            let mut terms = Vec::with_capacity(k);
            for j in 1..=k {
                terms.push(Self::product(
                    evaluator,
                    &[a[j].clone(), jet[k - j].clone()],
                )?);
            }
            let total = Self::sum(evaluator, &terms)?;
            jet.push(Self::product(
                evaluator,
                &[number(-1), first.clone(), total],
            )?);
        }
        Ok(jet)
    }

    /// `e_0 = exp(u_0)`, `e_k = (1/k) Σ_{j=1..k} j u_j e_(k-j)`.
    fn exp(&self, evaluator: &mut Evaluator<'_, '_>, u: &Jet) -> Result<Jet, Error> {
        let mut jet =
            vec![evaluator.apply(builtin(BuiltinFunction::Exp), std::slice::from_ref(&u[0]))?];
        for k in 1..=self.order {
            let mut terms = Vec::with_capacity(k);
            for j in 1..=k {
                terms.push(Self::product(
                    evaluator,
                    &[number(j as i64), u[j].clone(), jet[k - j].clone()],
                )?);
            }
            let total = Self::sum(evaluator, &terms)?;
            let weight = rational(evaluator, 1, k)?;
            jet.push(Self::product(evaluator, &[weight, total])?);
        }
        Ok(jet)
    }

    /// `l_0 = log(u_0)`, `l_k = (u_k - (1/k) Σ_{j=1..k-1} j l_j u_(k-j)) / u_0`;
    /// with `cut`, undefined beyond the value on the cut.
    fn log(&self, evaluator: &mut Evaluator<'_, '_>, u: &Jet, cut: bool) -> Result<Jet, Error> {
        let mut jet =
            vec![evaluator.apply(builtin(BuiltinFunction::Log), std::slice::from_ref(&u[0]))?];
        if cut && let Some(filler) = Self::cut_filler(&u[0]) {
            return Ok(self.after(jet.swap_remove(0), filler));
        }
        let inverse =
            evaluator.apply(builtin(BuiltinFunction::Power), &[u[0].clone(), number(-1)])?;
        for k in 1..=self.order {
            let mut terms = Vec::with_capacity(k);
            for j in 1..k {
                terms.push(Self::product(
                    evaluator,
                    &[number(j as i64), jet[j].clone(), u[k - j].clone()],
                )?);
            }
            let total = Self::sum(evaluator, &terms)?;
            let weight = rational(evaluator, -1, k)?;
            let scaled = Self::product(evaluator, &[weight, total])?;
            let difference = Self::sum(evaluator, &[u[k].clone(), scaled])?;
            jet.push(Self::product(evaluator, &[inverse.clone(), difference])?);
        }
        Ok(jet)
    }

    /// `s_k = (1/k) Σ j u_j c_(k-j)`, `c_k = -(1/k) Σ j u_j s_(k-j)`.
    fn sine_cosine(&self, evaluator: &mut Evaluator<'_, '_>, u: &Jet) -> Result<(Jet, Jet), Error> {
        let (s, c) = if let Evaluation::Value(x) = &u[0]
            && let Some((s, c)) = crate::core::closed::sine_cosine(x)
        {
            (Evaluation::Value(s), Evaluation::Value(c))
        } else {
            (
                evaluator.apply(builtin(BuiltinFunction::Sin), std::slice::from_ref(&u[0]))?,
                evaluator.apply(builtin(BuiltinFunction::Cos), std::slice::from_ref(&u[0]))?,
            )
        };
        let (mut sine, mut cosine) = (vec![s], vec![c]);
        for k in 1..=self.order {
            let (mut for_sine, mut for_cosine) = (Vec::new(), Vec::new());
            for j in 1..=k {
                let weight = number(j as i64);
                for_sine.push(Self::product(
                    evaluator,
                    &[weight.clone(), u[j].clone(), cosine[k - j].clone()],
                )?);
                for_cosine.push(Self::product(
                    evaluator,
                    &[weight, u[j].clone(), sine[k - j].clone()],
                )?);
            }
            let s = Self::sum(evaluator, &for_sine)?;
            let c = Self::sum(evaluator, &for_cosine)?;
            let (positive, negative) = (rational(evaluator, 1, k)?, rational(evaluator, -1, k)?);
            sine.push(Self::product(evaluator, &[positive, s])?);
            cosine.push(Self::product(evaluator, &[negative, c])?);
        }
        Ok((sine, cosine))
    }

    /// `b^w`: for a constant `w`, by repeated products when `w` is a small
    /// integer and by `u p′ = w p u′` otherwise; else `exp(w log b)`. With
    /// `cut` (the exponent is not an integer by its facts), undefined
    /// beyond the value where `b` is on the cut of `log`.
    fn power(
        &self,
        evaluator: &mut Evaluator<'_, '_>,
        base: &Jet,
        exponent: &Jet,
        cut: bool,
    ) -> Result<Jet, Error> {
        if !exponent[1..].iter().all(is_zero) {
            let logarithm = self.log(evaluator, base, cut)?;
            let product = self.multiply(evaluator, exponent, &logarithm)?;
            return self.exp(evaluator, &product);
        }
        let w = exponent[0].clone();
        if cut && let Some(filler) = Self::cut_filler(&base[0]) {
            let value = evaluator.apply(
                builtin(BuiltinFunction::Power),
                &[base[0].clone(), w.clone()],
            )?;
            return Ok(self.after(value, filler));
        }
        if let Evaluation::Value(exact) = &w
            && exact.is_real()
            && exact.real.is_integer()
            && let Some(n) = exact.real.numerator().to_i64()
            && n.unsigned_abs() <= 64
        {
            let mut remaining = n.unsigned_abs();
            let mut power = base.clone();
            let mut result = None;
            while remaining != 0 {
                if remaining & 1 != 0 {
                    result = Some(match result {
                        Some(current) => self.multiply(evaluator, &current, &power)?,
                        None => power.clone(),
                    });
                }
                remaining >>= 1;
                if remaining != 0 {
                    power = self.multiply(evaluator, &power, &power)?;
                }
            }
            let result = result.unwrap_or_else(|| self.constant(number(1)));
            return if n < 0 {
                self.reciprocal(evaluator, &result)
            } else {
                Ok(result)
            };
        }
        if is_zero(&base[0]) {
            // Not differentiable at a zero base (or not by this rule).
            let mut jet = self.filled(Evaluation::Undefined);
            jet[0] = evaluator.apply(builtin(BuiltinFunction::Power), &[base[0].clone(), w])?;
            return Ok(jet);
        }
        let inverse = evaluator.apply(
            builtin(BuiltinFunction::Power),
            &[base[0].clone(), number(-1)],
        )?;
        let mut jet = vec![evaluator.apply(
            builtin(BuiltinFunction::Power),
            &[base[0].clone(), w.clone()],
        )?];
        for k in 1..=self.order {
            let mut terms = Vec::with_capacity(k);
            for j in 1..=k {
                // (w j - (k - j)) b_j p_(k-j)
                let scaled = Self::product(evaluator, &[w.clone(), number(j as i64)])?;
                let weight = Self::sum(evaluator, &[scaled, number(j as i64 - k as i64)])?;
                terms.push(Self::product(
                    evaluator,
                    &[weight, base[j].clone(), jet[k - j].clone()],
                )?);
            }
            let total = Self::sum(evaluator, &terms)?;
            let weight = rational(evaluator, 1, k)?;
            jet.push(Self::product(evaluator, &[weight, inverse.clone(), total])?);
        }
        Ok(jet)
    }
}
