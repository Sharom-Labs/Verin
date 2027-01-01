//! Answers as expressions. An answer in `tan(u/2)` has poles at odd
//! multiples of π where the integrand may be regular, so for an integrand
//! with sines or cosines each element is written in `S = sin u` and
//! `C = cos u`: `1/(1 + t²) = (1 + C)/2`, `t/(1 + t²) = S/2`, and
//! `t²/(1 + t²) = (1 − C)/2`.
use super::functions::Writing;
use super::read::{Plan, Symbol};
use super::reduce::{Answer, trace};
use super::*;
use crate::build::{Expressible, logarithms};
use crate::field::ExtensionField;
use crate::rational::LogarithmTerm;
use std::cell::RefCell;

pub(super) struct Writer<'a, 'b, 'c, 'w> {
    k: &'a K<'b, 'w>,
    letters: &'a Letters,
    /// The expressions of the field's variables, with the cosine in the
    /// place of the tangent for a circle.
    /// It is real only if every generator is: along a real variable
    /// `log(x)` is complex for negative `x`, and `log(|s|)` is then no
    /// antiderivative.
    builder: Builder<'c, 'w>,
    /// The variable itself is real.
    real_variable: bool,
    symbols: Vec<Symbol>,
    /// What writing the logarithms used as not zero, such as the
    /// discriminant of a pair of residues.
    written: RefCell<Vec<Multi>>,
}

impl<'a, 'b, 'c, 'w> Writer<'a, 'b, 'c, 'w> {
    pub(super) fn new(
        b: &Builder<'c, 'w>,
        k: &'a K<'b, 'w>,
        letters: &'a Letters,
        plan: &Plan,
        symbols: Vec<Symbol>,
    ) -> Result<Self, Error> {
        let mut parameters = vec![b.variable; k.count];
        let mut real = b.real;
        for (i, &letter) in plan.letters.iter().enumerate() {
            parameters[letters.first + i] = letter;
            real &= b
                .ctx
                .facts(letter)?
                .domain
                .standard
                .contains(StandardDomain::REALS);
        }
        for (axis, symbol) in symbols.iter().enumerate() {
            match *symbol {
                // The argument of a tangent is made of earlier generators.
                Symbol::Plain(e) => {
                    parameters[axis] = e;
                    real &= b
                        .ctx
                        .facts(e)?
                        .domain
                        .standard
                        .contains(StandardDomain::REALS);
                }
                Symbol::Tangent { angle } => parameters[axis] = b.function("tan", angle)?,
                Symbol::Circle { angle, sine } => {
                    let whole = b.multiply(&[b.integer(2)?, angle])?;
                    parameters[axis] = b.function("cos", whole)?;
                    parameters[sine] = b.function("sin", whole)?;
                }
            }
        }
        Ok(Writer {
            k,
            letters,
            builder: Builder {
                ctx: b.ctx,
                variable: b.variable,
                parameters,
                real,
            },
            real_variable: b.real,
            symbols,
            written: RefCell::new(Vec::new()),
        })
    }

    /// The expression and what it needs of the letters, for an integrand
    /// `f`. Where a denominator of `f` vanishes as a whole, there is nothing
    /// to integrate, so that is no condition.
    pub(super) fn integral(
        self,
        answer: &Answer,
        f: &F,
        tower: &Tower<'_, K<'_, '_>>,
    ) -> Outcome<Integral> {
        let value = self.answer(answer)?;
        let conditions = if self.letters.any() {
            self.conditions(answer, f, tower)?
        } else {
            Vec::new()
        };
        Ok(Integral {
            value,
            parameters: self.builder.parameters,
            conditions,
        })
    }

    /// The answer is an identity of rational functions in the letters, the
    /// variable, and the generators. It survives every value of the letters
    /// at which no denominator becomes the zero polynomial, or vanishes
    /// because the generators are no longer independent.
    fn conditions(
        &self,
        answer: &Answer,
        f: &F,
        tower: &Tower<'_, K<'_, '_>>,
    ) -> Outcome<Vec<Multi>> {
        let k = self.k;
        let mut denominators = vec![answer.exact.denominator.clone()];
        for (_, c) in &answer.tangents {
            denominators.push(c.denominator.clone());
        }
        for (axis, term) in &answer.logarithms {
            for c in term.q.coefficients() {
                denominators.push(c.denominator.clone());
            }
            for c in term.s.coefficients().iter().flat_map(|c| c.coefficients()) {
                denominators.push(c.denominator.clone());
            }
            // The argument of a single logarithm must not vanish either.
            if term.q.degree_or_zero() == 1 {
                let mut argument = k.zero();
                for c in term.s.coefficients().iter().rev() {
                    let c = c.coefficient(k, 0);
                    argument = k.add(&k.multiply(&argument, &k.parameter(*axis)?)?, &c)?;
                }
                denominators.push(argument.numerator);
            }
        }
        denominators.extend(self.written.borrow().iter().cloned());
        for term in &answer.functions {
            for element in term.elements() {
                denominators.push(element.denominator.clone());
            }
            for divisor in term.divisors(k)? {
                denominators.push(divisor.numerator.clone());
            }
        }
        if tower
            .generators
            .iter()
            .any(|g| self.letters.mentions_letter(std::slice::from_ref(&g.rate)))
        {
            for denominator in &denominators {
                if !self.stays_nonzero(denominator, f, tower)? {
                    return Err(Stop::Unsupported);
                }
            }
        }
        let undefined = self.letters.zeros(k, &f.denominator)?;
        let mut conditions = Vec::new();
        for denominator in &denominators {
            for set in self.letters.zeros(k, denominator)? {
                if undefined.contains(&set) {
                    continue;
                }
                // Of several polynomials with only common zeros, one that
                // is not zero is enough. The values where this one is zero
                // get a case of their own, which is right there too.
                if let Some(first) = set.into_iter().next()
                    && !conditions.contains(&first)
                {
                    conditions.push(first);
                }
            }
        }
        Ok(conditions)
    }

    /// At special values of the letters a generator can become algebraic,
    /// such as `exp(a x)` at `a = 0`, and a polynomial in it can vanish
    /// though its coefficients don't. That does no harm if each factor with
    /// a generator is an exponential, or divides the denominator of `f`:
    /// then `f` is undefined there too.
    fn stays_nonzero(
        &self,
        denominator: &Multi,
        f: &F,
        tower: &Tower<'_, K<'_, '_>>,
    ) -> Outcome<bool> {
        let run = self.k.ctx.run();
        let factorization = denominator.factor(run).map_err(crate::polynomial_error)?;
        for (factor, _) in &factorization.factors {
            let used: Vec<usize> = (1..tower.generators.len())
                .filter(|&axis| factor.terms().iter().any(|(m, _)| m.exponents()[axis] > 0))
                .collect();
            let exponential = matches!(used.as_slice(), &[axis]
                if factor.terms().len() == 1
                    && tower.generators[axis].kind == Kind::Exponential);
            if used.is_empty() || exponential {
                continue;
            }
            let shared = factor
                .gcd(&f.denominator, run)
                .map_err(crate::polynomial_error)?
                .0;
            if shared.total_degree() == Some(0) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn answer(&self, answer: &Answer) -> Outcome<Expr> {
        let k = self.k;
        let b = &self.builder;
        let mut terms = vec![k.expression(b, &self.on_circles(&answer.exact)?)?];
        // The coefficient of log(1 + t²) for each tangent.
        let mut weights = vec![k.zero(); self.symbols.len()];
        for (axis, c) in &answer.tangents {
            weights[*axis] = k.add(&weights[*axis], c)?;
        }
        for (axis, term) in &answer.logarithms {
            if self.real_variable && term.q.degree_or_zero() > 1 && self.has_tangent(*axis, term)? {
                // An arctangent of a tangent could jump where the
                // integrand is regular.
                return Err(Stop::Unsupported);
            }
            let (term, variable) = match self.symbols[*axis] {
                Symbol::Circle { sine, .. } => {
                    let degree = k.integer(term.s.degree_or_zero() as i64)?;
                    let alpha = Polynomial::monomial(k, k.one(), 1);
                    let weight = k.divide(
                        &k.multiply(&trace(k, &term.q, &alpha)?, &degree)?,
                        &k.integer(2)?,
                    )?;
                    weights[*axis] = k.add(&weights[*axis], &weight)?;
                    (self.circle_term(*axis, sine, term)?, b.variable)
                }
                _ => {
                    let s = self.map_term(&term.s, |c| self.on_circles(c))?;
                    let q = term.q.clone();
                    (LogarithmTerm { q, s }, b.parameters[*axis])
                }
            };
            let local = Builder {
                ctx: b.ctx,
                variable,
                parameters: b.parameters.clone(),
                real: b.real,
            };
            let earlier = k.conditions.take();
            let written = logarithms::term_in_tower(k, &local, &term);
            self.written
                .borrow_mut()
                .extend(k.conditions.replace(earlier));
            match written? {
                Some(value) => terms.push(value),
                None => return Err(Stop::Unsupported),
            }
        }
        for (symbol, (axis, weight)) in self.symbols.iter().zip(weights.iter().enumerate()) {
            if k.is_zero(weight) {
                continue;
            }
            let (argument, factor) = match *symbol {
                Symbol::Plain(_) => {
                    return Err(crate::internal("only a tangent has a special pole").into());
                }
                // 1 + tan² v = 1/cos² v.
                Symbol::Tangent { angle } => (b.function("cos", angle)?, -2),
                // 1 + t² = 2/(1 + C).
                Symbol::Circle { .. } => (b.add(&[b.integer(1)?, b.parameters[axis]])?, -1),
            };
            let weight = k.multiply(weight, &k.integer(factor)?)?;
            terms.push(b.multiply(&[k.expression(b, &weight)?, b.logarithm(argument, b.real)?])?);
        }
        let element = |f: &F| self.on_circles(f);
        let writing = Writing {
            k,
            builder: b,
            element: &element,
        };
        for term in &answer.functions {
            if !term.has_form(k)? {
                return Err(Stop::Unsupported);
            }
            terms.push(term.write(&writing)?);
        }
        Ok(b.add(&terms)?)
    }

    fn map_term(
        &self,
        s: &Polynomial<P>,
        mut each: impl FnMut(&F) -> Result<F, Error>,
    ) -> Result<Polynomial<P>, Error> {
        let k = self.k;
        let coefficients = s
            .coefficients()
            .iter()
            .map(|c| p::map(k, k, c, &mut each))
            .collect::<Result<Vec<_>, _>>()?;
        self.in_residues(coefficients)
    }

    /// Coefficients that are polynomials in the residue, as a polynomial in
    /// the generator. This only drops zeros, so any extension will do.
    fn in_residues(&self, coefficients: Vec<P>) -> Result<Polynomial<P>, Error> {
        let k = self.k;
        let any = ExtensionField::new(k, &Polynomial::monomial(k, k.one(), 1))?;
        Ok(Polynomial::new(&any, coefficients))
    }

    fn has_tangent(&self, axis: usize, term: &LogarithmTerm<F>) -> Result<bool, Error> {
        let k = self.k;
        for (i, symbol) in self.symbols.iter().enumerate() {
            if matches!(symbol, Symbol::Plain(_)) {
                continue;
            }
            if i == axis {
                return Ok(true);
            }
            for c in term.s.coefficients() {
                for f in c.coefficients() {
                    if !k.is_zero(&base::partial(k, f, i)?) {
                        return Ok(true);
                    }
                }
            }
        }
        Ok(false)
    }

    /// An element with every circle's tangent replaced.
    fn on_circles(&self, f: &F) -> Result<F, Error> {
        let k = self.k;
        let mut f = f.clone();
        for (axis, symbol) in self.symbols.iter().enumerate() {
            if let Symbol::Circle { sine, .. } = *symbol {
                let (a, d) = k.fraction(&f, axis)?;
                let m = a.degree_or_zero().max(d.degree_or_zero()).div_ceil(2);
                if m > 0 {
                    f = k.divide(
                        &self.on_circle(axis, sine, &a, m)?,
                        &self.on_circle(axis, sine, &d, m)?,
                    )?;
                }
            }
        }
        Ok(f)
    }

    /// `a(t)/(1 + t²)ᵐ` for `a` of degree at most `2m`.
    fn on_circle(&self, axis: usize, sine: usize, a: &P, m: usize) -> Result<F, Error> {
        let k = self.k;
        let half = k.inverse(&k.integer(2)?)?;
        let cosine = k.parameter(axis)?;
        let low = k.multiply(&k.subtract(&k.one(), &cosine)?, &half)?;
        let high = k.multiply(&k.add(&k.one(), &cosine)?, &half)?;
        let sine = k.multiply(&k.parameter(sine)?, &half)?;
        let mut sum = k.zero();
        for (i, c) in a.coefficients().iter().enumerate() {
            if k.is_zero(c) {
                continue;
            }
            let odd = i % 2;
            let mut term = c.clone();
            if odd == 1 {
                term = k.multiply(&term, &sine)?;
            }
            for _ in 0..i / 2 {
                term = k.multiply(&term, &low)?;
            }
            for _ in 0..m - i / 2 - odd {
                term = k.multiply(&term, &high)?;
            }
            sum = k.add(&sum, &term)?;
        }
        Ok(sum)
    }

    /// `Σ α log(s(α))` without its multiple of `log(1 + t²)`: the argument
    /// becomes `s/(1 + t²)^(m/2)`, and its square if the degree `m` is odd.
    fn circle_term(
        &self,
        axis: usize,
        sine: usize,
        term: &LogarithmTerm<F>,
    ) -> Result<LogarithmTerm<F>, Error> {
        let k = self.k;
        let mut s = self.map_term(&term.s, |c| self.on_circles(c))?;
        let mut q = term.q.clone();
        let mut m = s.degree_or_zero();
        if m % 2 == 1 {
            // α log s = β log s² with β = α/2, a root of q(2β).
            let double = |a: &P| -> Result<P, Error> {
                let mut factor = k.one();
                let mut scaled = Vec::with_capacity(a.coefficients().len());
                for c in a.coefficients() {
                    scaled.push(k.multiply(c, &factor)?);
                    factor = k.multiply(&factor, &k.integer(2)?)?;
                }
                Ok(P::new(k, scaled))
            };
            q = p::monic(k, &double(&q)?)?;
            let e = ExtensionField::new(k, &q)?;
            let doubled = s
                .coefficients()
                .iter()
                .map(double)
                .collect::<Result<Vec<_>, _>>()?;
            let doubled = Polynomial::new(&e, doubled);
            s = p::multiply(&e, &doubled, &doubled)?;
            m *= 2;
        }
        let residue_degree = s
            .coefficients()
            .iter()
            .map(|c| c.coefficients().len())
            .max()
            .unwrap_or(0);
        let mut argument = Vec::with_capacity(residue_degree);
        for power in 0..residue_degree {
            let column = s
                .coefficients()
                .iter()
                .map(|c| c.coefficient(k, power))
                .collect();
            argument.push(self.on_circle(axis, sine, &P::new(k, column), m / 2)?);
        }
        // The sign of an argument is free. A positive lowest coefficient makes
        // it positive where the tangent is small: cos(x), not -cos(x).
        let lowest = s.coefficients().iter().find(|c| !c.is_zero());
        if let Some(lowest) = lowest
            && let [argument] = argument.as_mut_slice()
            && let Some(number) = k.as_rational(&lowest.coefficient(k, 0))
            && number.numerator().is_negative()
        {
            *argument = k.negate(argument)?;
        }
        let s = self.in_residues(vec![P::new(k, argument)])?;
        Ok(LogarithmTerm { q, s })
    }
}
