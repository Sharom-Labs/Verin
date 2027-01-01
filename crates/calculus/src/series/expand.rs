//! From an expression to its truncated series: one pass over the DAG,
//! memoized per node, each node asked for a [`Bound`] its remainder must
//! pass. Sums ask every term for the bound; a product first learns each
//! factor's leading exponent, then asks each factor for the bound less the
//! others' leading exponents (so `sin(x)/x³` gets `sin` three orders
//! further); powers and reciprocals ask their base for the relative
//! precision they need. Precision lost to cancellation (`1/(sin(x) - x)`)
//! is found when the result falls short, and the caller retries with
//! padding (see [`super::series_of`]).

use verin_kernel::{
    BuiltinFunction, Ctx, Error, ErrorKind, Expr, FunctionId, IdMap, NodeView, Rational,
};

use super::branches::OnCut;
use super::coefficient::{Arithmetic, Coefficient};
use super::point::{Place, Point, Side};
use super::recurrences;
use super::truncated::{Bound, MAX_GRID, Series, grid_too_large, leading_exponent};
use crate::derivative::dependence::Dependence;

/// How far past a bound a product or power probes for a leading term
/// hidden by cancellation, in units of the bound's denominator.
const PROBE_LIMIT: i64 = 64;

pub(crate) struct Expander<'c, 'w> {
    pub(crate) ctx: &'c Ctx<'w>,
    pub(crate) arithmetic: Arithmetic<'c, 'w>,
    pub(crate) place: Place,
    dependence: Dependence,
    memo: IdMap<Expr, Series>,
    /// Conditions the result needs (input guards, cut guards).
    pub(crate) guards: Vec<Expr>,
    /// Rule theorems the result relies on.
    pub(crate) cites: Vec<&'static str>,
    log_basis: Option<Expr>,
    /// An expression equal to `log t` along the path, used instead of the
    /// atom `log t` (Gruntz: `log ω = G` for `ω = exp(G)`).
    pub(crate) log_value: Option<Expr>,
    pub(crate) named: crate::derivative::named::NamedFunctions,
}

impl<'c, 'w> Expander<'c, 'w> {
    pub(crate) fn new(ctx: &'c Ctx<'w>, place: Place) -> Result<Self, Error> {
        Ok(Expander {
            ctx,
            arithmetic: Arithmetic::new(ctx),
            place,
            dependence: Dependence::new(ctx, vec![place.variable])?,
            memo: IdMap::default(),
            guards: Vec::new(),
            cites: Vec::new(),
            log_basis: None,
            log_value: None,
            named: Default::default(),
        })
    }

    pub(crate) fn cite(&mut self, name: &'static str) {
        if !self.cites.contains(&name) {
            self.cites.push(name);
        }
    }

    pub(crate) fn guard(&mut self, condition: Expr) {
        if !self.guards.contains(&condition) {
            self.guards.push(condition);
        }
    }

    pub(crate) fn mentions(&mut self, e: Expr) -> Result<bool, Error> {
        self.dependence.mentions(self.ctx, e, 0)
    }

    /// `log t` as a coefficient.
    pub(crate) fn log_basis(&mut self) -> Result<Coefficient, Error> {
        if let Some(value) = self.log_value {
            return self.arithmetic.read(value);
        }
        let e = match self.log_basis {
            Some(e) => e,
            None => {
                let e = self.place.log_basis(self.ctx)?;
                self.log_basis = Some(e);
                e
            }
        };
        Ok(Coefficient::atom(e))
    }

    /// The series of `e`, known beyond `bound` when the input allows.
    pub(crate) fn expand(&mut self, e: Expr, bound: Bound) -> Result<Series, Error> {
        if !self.mentions(e)? {
            let (value, conditions) = match self.ctx.view(e)? {
                NodeView::Guarded { value, conditions } => (value, conditions.to_vec()),
                _ => (e, Vec::new()),
            };
            for condition in conditions {
                self.guard(condition);
            }
            return Ok(Series::constant(self.arithmetic.read(value)?));
        }
        if let Some(known) = self.memo.get(&e)
            && known.meets(bound)
        {
            return Ok(known.clone().truncated_to(bound));
        }
        self.ctx.check()?;
        let result = self.node(e, bound)?;
        let keep = match self.memo.get(&e) {
            Some(known) => result.order > known.order,
            None => true,
        };
        if keep {
            self.memo.insert(e, result.clone());
        }
        Ok(result)
    }

    fn node(&mut self, e: Expr, bound: Bound) -> Result<Series, Error> {
        match self.ctx.view(e)? {
            NodeView::Symbol(_) => Ok(self.variable()),
            NodeView::Guarded { value, conditions } => {
                for &condition in conditions {
                    self.guard(condition);
                }
                self.expand(value, bound)
            }
            NodeView::Pending(_) => {
                let forced = self.ctx.force(e)?;
                self.expand(forced, bound)
            }
            NodeView::Call {
                function,
                arguments,
            } => self.call(e, function, arguments, bound),
            _ => Err(self.no_rule(e)),
        }
    }

    /// The variable in terms of `t`.
    fn variable(&self) -> Series {
        match self.place.point {
            Point::Finite(a) => {
                let a = match self.arithmetic.read(a) {
                    Ok(a) => a,
                    Err(_) => Coefficient::atom(a),
                };
                let slope = if self.place.side == Side::Left { -1 } else { 1 };
                Series::exact(0, 1, vec![a, Coefficient::integer(slope)])
            }
            Point::PositiveInfinity => Series::exact(-1, 1, vec![Coefficient::one()]),
            Point::NegativeInfinity => Series::exact(-1, 1, vec![Coefficient::integer(-1)]),
        }
    }

    fn call(
        &mut self,
        e: Expr,
        function: FunctionId,
        arguments: &[Expr],
        bound: Bound,
    ) -> Result<Series, Error> {
        let is = |builtin: BuiltinFunction| function == builtin.id();
        if is(BuiltinFunction::Add) {
            let mut total = Series::exact(0, 1, Vec::new());
            if arguments.len() >= 16 {
                let at_zero = arguments.len() >= 64
                    && matches!(self.place.point, Point::Finite(point)
                        if matches!(self.ctx.view(point)?, NodeView::Integer(n) if n.is_zero()));
                for &term in arguments {
                    let term = if at_zero && let Some(monomial) = self.rational_monomial(term)? {
                        monomial
                    } else {
                        self.expand(term, bound)?
                    };
                    total.add_into(&self.arithmetic, term)?;
                }
                return Ok(total.normalized());
            }
            for &term in arguments {
                let term = self.expand(term, bound)?;
                total = Series::add(&self.arithmetic, &total, &term)?;
            }
            return Ok(total);
        }
        if is(BuiltinFunction::Multiply) {
            return self.product(arguments, bound);
        }
        if is(BuiltinFunction::Power) {
            return self.power(arguments[0], arguments[1], bound);
        }
        if is(BuiltinFunction::Hold) {
            return self.expand(arguments[0], bound);
        }
        if is(BuiltinFunction::Sqrt) {
            let half = Coefficient::Rational(verin_kernel::Rational::new(
                verin_kernel::Integer::ONE,
                verin_kernel::Integer::from_i64(2),
                self.ctx.run(),
            )?);
            return self.rational_power_of(arguments[0], &half, 1, 2, bound);
        }
        self.function(e, function, arguments, bound)
    }

    /// Read a literal rational monomial at zero without expanding and
    /// memoizing its power and product separately. Guarded expressions and
    /// all other terms still go through the ordinary expansion.
    fn rational_monomial(&self, term: Expr) -> Result<Option<Series>, Error> {
        let (power, coefficient) = match self.ctx.view(term)? {
            NodeView::Call {
                function,
                arguments: [first, second],
            } if function == BuiltinFunction::Multiply.id() => {
                let rational = |e| match self.ctx.view(e)? {
                    NodeView::Integer(n) => Ok::<_, Error>(Some(Rational::from_integer(n.clone()))),
                    NodeView::Rational(q) => Ok(Some(q.clone())),
                    _ => Ok(None),
                };
                if let Some(q) = rational(*first)? {
                    (*second, q)
                } else if let Some(q) = rational(*second)? {
                    (*first, q)
                } else {
                    return Ok(None);
                }
            }
            _ => (term, Rational::ONE),
        };
        let degree = if power == self.place.variable {
            1
        } else {
            let NodeView::Call {
                function,
                arguments: [base, exponent],
            } = self.ctx.view(power)?
            else {
                return Ok(None);
            };
            if function != BuiltinFunction::Power.id() || *base != self.place.variable {
                return Ok(None);
            }
            let NodeView::Integer(n) = self.ctx.view(*exponent)? else {
                return Ok(None);
            };
            let Some(degree @ 0..=4096) = n.to_i64() else {
                return Ok(None);
            };
            degree
        };
        self.ctx.check()?;
        let coefficient = if self.place.side == Side::Left && degree % 2 != 0 {
            coefficient.negate()
        } else {
            coefficient
        };
        Ok(Some(Series::exact(
            degree,
            1,
            vec![Coefficient::Rational(coefficient)],
        )))
    }

    /// The product: each factor asked for the bound less the other
    /// factors' leading exponents.
    fn product(&mut self, factors: &[Expr], bound: Bound) -> Result<Series, Error> {
        if let [left, right] = *factors
            && bound.units(1) >= 64
            && let Some(result) = self.short_quotient(left, right, bound)?
        {
            return Ok(result);
        }
        let mut series = Vec::with_capacity(factors.len());
        for &factor in factors {
            series.push(self.expand(factor, bound)?);
        }
        for _ in 0..3 {
            let mut changed = false;
            for i in 0..factors.len() {
                let mut needed = bound;
                for (j, other) in series.iter().enumerate() {
                    if j != i {
                        let lowest = other
                            .valuation()
                            .unwrap_or(other.order.min(super::truncated::EXACT - 1));
                        if other.is_zero_exactly() {
                            return Ok(Series::exact(0, 1, Vec::new()));
                        }
                        needed = needed.minus(lowest, other.denominator);
                    }
                }
                if !series[i].meets(needed) && !series[i].is_exact() {
                    let refined = self.expand(factors[i], needed)?;
                    if refined.order > series[i].order {
                        series[i] = refined;
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
        let mut total = Series::constant(Coefficient::one());
        for factor in &series {
            total = Series::multiply(&self.arithmetic, &total, factor)?;
        }
        Ok(total.truncated_to(bound))
    }

    /// Try a unit-denominator recurrence before expanding the reciprocal
    /// and multiplying two dense coefficient vectors.
    fn short_quotient(
        &mut self,
        left: Expr,
        right: Expr,
        bound: Bound,
    ) -> Result<Option<Series>, Error> {
        for (numerator, reciprocal) in [(left, right), (right, left)] {
            let NodeView::Call {
                function,
                arguments: &[divisor, exponent],
            } = self.ctx.view(reciprocal)?
            else {
                continue;
            };
            if function != BuiltinFunction::Power.id()
                || !matches!(self.ctx.view(exponent)?, NodeView::Integer(n) if n.to_i64() == Some(-1))
            {
                continue;
            }
            let divisor = self.expand(divisor, bound)?;
            if divisor.start != 0 || divisor.coefficients.len() < 2 {
                continue;
            }
            let numerator = self.expand(numerator, bound)?;
            return super::rational_product::divide_short(self.ctx, &numerator, &divisor, bound);
        }
        Ok(None)
    }

    /// The series of `e` with a known leading term: when every coefficient
    /// up to the bound vanishes, the bound is raised until one appears.
    pub(crate) fn with_valuation(&mut self, e: Expr, bound: Bound) -> Result<Series, Error> {
        let mut series = self.expand(e, bound)?;
        let mut extra = 1;
        while series.valuation().is_none() {
            if series.is_zero_exactly() {
                return Ok(series);
            }
            if extra > PROBE_LIMIT {
                return Err(Error::new(
                    ErrorKind::PrecisionNotReached,
                    "series_expansion could not find the leading term of a part of the expression: every coefficient it computed is zero (the part may be zero, written in a form the expansion cannot recognize)",
                ));
            }
            series = self.expand(e, bound.plus_integer(extra))?;
            extra *= 2;
        }
        Ok(series)
    }

    /// `base^exponent`.
    fn power(&mut self, base: Expr, exponent: Expr, bound: Bound) -> Result<Series, Error> {
        if self.mentions(exponent)? {
            return self.variable_power(base, exponent, bound);
        }
        let p = self.arithmetic.read(exponent)?;
        match &p {
            Coefficient::Rational(q) if q.is_integer() => {
                let n = q.numerator().to_i64().ok_or_else(|| {
                    Error::new(
                        ErrorKind::InvalidArgument { parameter: "expression".into() },
                        "series_expansion supports integer exponents of at most 2^63 in absolute value",
                    )
                })?;
                if n == 0 {
                    return Ok(Series::constant(Coefficient::one()));
                }
                if n == 1 {
                    return self.expand(base, bound);
                }
                let b = self.with_valuation(base, bound)?;
                self.integer_power(base, b, n, bound)
            }
            Coefficient::Rational(q) => {
                let (r, s) = (q.numerator().to_i64(), q.denominator().to_i64());
                let (Some(r), Some(s)) = (r, s) else {
                    return Err(crate::invalid(
                        "expression",
                        "series_expansion supports rational exponents with numerator and denominator below 2^63",
                    ));
                };
                self.rational_power_of(base, &p, r, s, bound)
            }
            Coefficient::Symbolic(_) => {
                let b = self.with_valuation(base, bound)?;
                let (b, cut) = self.resolve_cut(base, b)?;
                self.symbolic_power(b, &p, bound, cut)
            }
        }
    }

    fn integer_power(
        &mut self,
        base: Expr,
        mut b: Series,
        n: i64,
        bound: Bound,
    ) -> Result<Series, Error> {
        if b.is_zero_exactly() {
            if n > 0 {
                return Ok(b);
            }
            return Err(Error::new(
                ErrorKind::Undefined { condition: None },
                "series_expansion: the expression divides by zero",
            ));
        }
        for _ in 0..3 {
            let v = b.start;
            let q = b.denominator;
            let start = leading_exponent(v, n)?;
            let needed_relative = bound.units(q) - start;
            if b.is_exact() || b.order - v >= needed_relative {
                break;
            }
            let more = Bound::new(v + needed_relative - 1, q);
            let refined = self.expand(base, more)?;
            if refined.order <= b.order {
                break;
            }
            b = refined;
        }
        if n >= 2 && b.coefficients.iter().any(Coefficient::is_symbolic) {
            return recurrences::natural_power(&self.arithmetic, &b, n as u64, bound);
        }
        let c0 = b.coefficients[0].clone();
        let leading = self.arithmetic.power(&c0, &Coefficient::integer(n))?;
        let start = leading_exponent(b.start, n)?;
        recurrences::power(
            &self.arithmetic,
            &b,
            &Coefficient::integer(n),
            leading,
            start,
            bound,
        )
    }

    /// Request the input precision in its own exponent grid. A fractional
    /// power preserves relative precision, not the absolute cutoff: for
    /// example sqrt(t^40·exp(t)) needs its base through t^44 for a result
    /// through t^24. Blindly padding the whole expression can miss this.
    fn rational_power_of(
        &mut self,
        base: Expr,
        p: &Coefficient,
        r: i64,
        s: i64,
        bound: Bound,
    ) -> Result<Series, Error> {
        let mut b = self.with_valuation(base, bound)?;
        if !b.is_exact() && b.start != 0 {
            let v = i128::from(b.start);
            let q = i128::from(b.denominator);
            let wanted = i128::from(bound.numerator) * q;
            let d = i128::from(bound.denominator);
            let s = i128::from(s);
            // Adding v - v*r/s to the requested bound in units of 1/q.
            // Separate the integer and fractional parts to avoid multiplying
            // the (possibly large) valuation by both denominators.
            let shift = v * (s - i128::from(r));
            let degree = wanted.div_euclid(d)
                + shift.div_euclid(s)
                + (wanted.rem_euclid(d) * s + shift.rem_euclid(s) * d) / (d * s);
            if degree >= i128::from(b.order) {
                let degree = i64::try_from(degree).map_err(|_| {
                    Error::new(
                        ErrorKind::PrecisionNotReached,
                        "fractional power requires too many input terms",
                    )
                })?;
                let needed = Bound::new(degree, b.denominator);
                b = self.expand(base, needed)?;
            }
        }
        let (b, cut) = self.resolve_cut(base, b)?;
        self.rational_power(b, p, r, s, bound, cut)
    }

    /// `b^(r/s)` for `s > 1`: the leading exponent `v·r/s` may need a finer
    /// denominator; the leading coefficient's branch is checked
    /// ([`super::branches`]).
    pub(crate) fn rational_power(
        &mut self,
        b: Series,
        p: &Coefficient,
        r: i64,
        s: i64,
        bound: Bound,
        cut: OnCut,
    ) -> Result<Series, Error> {
        if b.is_zero_exactly() {
            return if r > 0 {
                Ok(b)
            } else {
                Err(Error::new(
                    ErrorKind::Undefined { condition: None },
                    "series_expansion: a negative power of zero",
                ))
            };
        }
        let v = b.start;
        let q = b.denominator;
        let numerator = leading_exponent(v, r)?;
        let denominator = q.checked_mul(s).ok_or_else(grid_too_large)?;
        let g = super::truncated::gcd(numerator, denominator).max(1);
        let (numerator, denominator) = (numerator / g, denominator / g);
        let fine = (q / super::truncated::gcd(q, denominator))
            .checked_mul(denominator)
            .filter(|&fine| fine <= MAX_GRID)
            .ok_or_else(grid_too_large)?;
        let b = b.ramified(fine);
        let start = numerator * (fine / denominator);
        let leading = self.branch_power(&b, p, cut)?;
        let result = recurrences::power(&self.arithmetic, &b, p, leading, start, bound)?;
        if r < 0 || b.coefficient_logs == 0 {
            return Ok(result);
        }
        let c0 = self.arithmetic.to_expr(&b.coefficients[0])?;
        if !self.mentions(c0)? {
            return Ok(result);
        }
        // The coefficient of relative degree n has the factor `c₀^(r/s)`
        // besides n factors from the coefficients of b. The remainder of b
        // only counts where the result reaches it.
        let n = result.order - start;
        let factors = n.saturating_add((r - 1) / s + 1);
        let factors = u32::try_from(factors).unwrap_or(u32::MAX);
        let coefficient_logs = b.coefficient_logs.saturating_mul(factors);
        let reached = if n < b.order - b.start { 0 } else { b.logs };
        Ok(Series {
            logs: coefficient_logs.saturating_add(reached),
            coefficient_logs,
            ..result
        })
    }

    /// `b^p` for a symbolic constant `p`: only where `b` tends to a nonzero
    /// value (otherwise the leading power `t^(v·p)` is not a Puiseux term).
    fn symbolic_power(
        &mut self,
        b: Series,
        p: &Coefficient,
        bound: Bound,
        cut: OnCut,
    ) -> Result<Series, Error> {
        if b.start != 0 {
            return Err(crate::invalid(
                "expression",
                "series_expansion cannot expand a power with a symbolic exponent at a zero or pole of its base: the leading term t^(v·p) is not a power series term (not supported yet)",
            ));
        }
        let leading = self.branch_power(&b, p, cut)?;
        recurrences::power(&self.arithmetic, &b, p, leading, 0, bound)
    }

    pub(crate) fn no_rule(&self, e: Expr) -> Error {
        let what = match self.ctx.view(e) {
            Ok(NodeView::Call { function, .. }) => self
                .ctx
                .registry()
                .function_descriptor(function)
                .map(|descriptor| format!("the function {}", descriptor.name))
                .unwrap_or_else(|| "this function".into()),
            Ok(NodeView::Apply { .. }) => "calls of undefined functions (not supported yet)".into(),
            _ => "this kind of expression".into(),
        };
        crate::invalid(
            "expression",
            format!(
                "series_expansion has no rule for {what}; it expands sums, products, powers, exp, log, sin, cos, tan, sqrt, sinh, cosh, tanh, arcsin, arccos, arctan, arsinh, arcosh, and artanh"
            ),
        )
    }
}
