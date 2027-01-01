//! Solutions are put back into their equations with floating-point numbers:
//! a check that shares nothing with the one in the crate but the derivative
//! rules. Functions are on their principal branches.

use verin_differential_equations::build;
use verin_differential_equations::problem::{
    Answer, Completeness, Equation, Family, Kind, Relation,
};

use crate::engine::*;
use crate::random::Random;

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Complex(pub f64, pub f64);

impl Complex {
    pub fn real(value: f64) -> Self {
        Complex(value, 0.0)
    }

    pub fn size(self) -> f64 {
        self.0.hypot(self.1)
    }

    pub fn add(self, other: Self) -> Self {
        Complex(self.0 + other.0, self.1 + other.1)
    }

    pub fn subtract(self, other: Self) -> Self {
        Complex(self.0 - other.0, self.1 - other.1)
    }

    pub fn multiply(self, other: Self) -> Self {
        Complex(
            self.0 * other.0 - self.1 * other.1,
            self.0 * other.1 + self.1 * other.0,
        )
    }

    pub fn divide(self, other: Self) -> Option<Self> {
        let size = other.0 * other.0 + other.1 * other.1;
        (size > 1e-280).then(|| {
            Complex(
                (self.0 * other.0 + self.1 * other.1) / size,
                (self.1 * other.0 - self.0 * other.1) / size,
            )
        })
    }

    fn exp(self) -> Self {
        let size = self.0.exp();
        Complex(size * self.1.cos(), size * self.1.sin())
    }

    fn log(self) -> Option<Self> {
        (self.size() > 1e-140).then(|| Complex(self.size().ln(), self.1.atan2(self.0)))
    }

    fn times(self, factor: f64) -> Self {
        Complex(self.0 * factor, self.1 * factor)
    }

    /// `ⅈ` times the value.
    fn turned(self) -> Self {
        Complex(-self.1, self.0)
    }

    fn cosh(self) -> Self {
        self.exp().add(self.times(-1.0).exp()).times(0.5)
    }

    fn sinh(self) -> Self {
        self.exp().subtract(self.times(-1.0).exp()).times(0.5)
    }

    /// `1/2 log((1 + z)/(1 - z))`
    fn artanh(self) -> Option<Self> {
        let one = Complex::real(1.0);
        Some(
            one.add(self)
                .log()?
                .subtract(one.subtract(self).log()?)
                .times(0.5),
        )
    }

    fn power(self, exponent: Self) -> Option<Self> {
        if exponent.1 == 0.0 && exponent.0.fract() == 0.0 && exponent.0.abs() < 200.0 {
            let mut value = Complex::real(1.0);
            for _ in 0..exponent.0.abs() as u32 {
                value = value.multiply(self);
            }
            return if exponent.0 < 0.0 {
                Complex::real(1.0).divide(value)
            } else {
                Some(value)
            };
        }
        if self.size() < 1e-140 {
            return (exponent.0 > 0.0).then_some(Complex(0.0, 0.0));
        }
        Some(self.log()?.multiply(exponent).exp())
    }
}

/// Values of symbols.
#[derive(Clone, Debug)]
pub struct Point {
    pub values: Vec<(Expr, Complex)>,
    /// Where unevaluated integrals start.
    pub base: f64,
}

impl Point {
    pub fn with(&self, values: &[(Expr, f64)]) -> Point {
        let mut point = self.clone();
        for &(symbol, value) in values {
            point.set(symbol, Complex::real(value));
        }
        point
    }

    pub fn set(&mut self, symbol: Expr, value: Complex) {
        match self.values.iter_mut().find(|(known, _)| *known == symbol) {
            Some((_, old)) => *old = value,
            None => self.values.push((symbol, value)),
        }
    }

    pub fn get(&self, symbol: Expr) -> Option<Complex> {
        let found = self.values.iter().find(|(known, _)| *known == symbol);
        found.map(|(_, value)| *value)
    }
}

/// Why a value is missing.
#[derive(Clone, Debug, PartialEq)]
pub enum Missing {
    Undefined,
    /// A function these tests have no numbers for.
    Unsupported(String),
}

pub type Number = Result<Complex, Missing>;

pub fn evaluate(ctx: &Ctx<'_>, e: Expr, at: &Point) -> Number {
    let value = evaluate_part(ctx, e, at)?;
    if value.0.is_finite() && value.1.is_finite() {
        Ok(value)
    } else {
        Err(Missing::Unsupported("overflow".into()))
    }
}

fn evaluate_part(ctx: &Ctx<'_>, e: Expr, at: &Point) -> Number {
    use BuiltinFunction as F;
    let unsupported = |what: &str| Err(Missing::Unsupported(what.to_string()));
    let e = ctx.force(e).unwrap();
    let (function, arguments) = match ctx.view(e).unwrap() {
        NodeView::Integer(_) | NodeView::Rational(_) => {
            let value = build::rational_value(ctx, e).unwrap().unwrap();
            let read = |n: &Integer| n.to_string().parse::<f64>().unwrap();
            return Ok(Complex::real(
                read(value.numerator()) / read(value.denominator()),
            ));
        }
        NodeView::Symbol(_) => {
            return at
                .get(e)
                .ok_or_else(|| Missing::Unsupported(crate::support::text(ctx, e)));
        }
        NodeView::Guarded { value, conditions } => {
            for &condition in conditions {
                if !holds(ctx, condition, at)? {
                    return Err(Missing::Undefined);
                }
            }
            return evaluate(ctx, value, at);
        }
        NodeView::Call {
            function,
            arguments,
        } => (function, arguments),
        _ => return unsupported("a node"),
    };
    let name = ctx
        .registry()
        .function_descriptor(function)
        .unwrap()
        .name
        .to_string();
    if function == F::Piecewise.id() {
        for pair in arguments.chunks(2) {
            if holds(ctx, pair[1], at)? {
                return evaluate(ctx, pair[0], at);
            }
        }
        return Err(Missing::Undefined);
    }
    if name == "integral" {
        return integral(ctx, arguments[0], arguments[1], at);
    }
    let values = arguments
        .iter()
        .map(|argument| evaluate(ctx, *argument, at))
        .collect::<Result<Vec<_>, _>>()?;
    let one = Complex::real(1.0);
    let defined = |value: Option<Complex>| value.ok_or(Missing::Undefined);
    if function == F::Add.id() {
        return Ok(values.into_iter().fold(Complex(0.0, 0.0), Complex::add));
    }
    if function == F::Multiply.id() {
        return Ok(values.into_iter().fold(one, Complex::multiply));
    }
    if function == F::Power.id() {
        return defined(values[0].power(values[1]));
    }
    let Some(&z) = values.first() else {
        return match name.as_str() {
            "pi" => Ok(Complex::real(std::f64::consts::PI)),
            "I" | "imaginary_unit" => Ok(Complex(0.0, 1.0)),
            _ => unsupported(&name),
        };
    };
    let iz = z.turned();
    defined(match name.as_str() {
        "exp" => Some(z.exp()),
        "log" => z.log(),
        "cosh" => Some(z.cosh()),
        "sinh" => Some(z.sinh()),
        "tanh" => z.sinh().divide(z.cosh()),
        "cos" => Some(iz.cosh()),
        "sin" => Some(iz.sinh().turned().times(-1.0)),
        "tan" => iz.sinh().divide(iz.cosh()).map(|t| t.turned().times(-1.0)),
        "cot" => iz.cosh().divide(iz.sinh()).map(Complex::turned),
        "sec" => one.divide(iz.cosh()),
        "csc" => one.divide(iz.sinh().turned().times(-1.0)),
        "sqrt" => z.power(Complex::real(0.5)),
        "magnitude" | "abs" => Some(Complex::real(z.size())),
        "sign" if z.size() < 1e-13 => Some(Complex(0.0, 0.0)),
        "sign" => Some(z.times(1.0 / z.size())),
        "arctan" => iz.artanh().map(|t| t.turned().times(-1.0)),
        "artanh" | "arctanh" => z.artanh(),
        "arcsin" if z.1 == 0.0 && z.0.abs() <= 1.0 => Some(Complex::real(z.0.asin())),
        "arccos" if z.1 == 0.0 && z.0.abs() <= 1.0 => Some(Complex::real(z.0.acos())),
        "arsinh" | "arcsinh" if z.1 == 0.0 => Some(Complex::real(z.0.asinh())),
        "arcosh" | "arccosh" if z.1 == 0.0 && z.0 >= 1.0 => Some(Complex::real(z.0.acosh())),
        "conjugate" => Some(Complex(z.0, -z.1)),
        "real_part" | "re" => Some(Complex::real(z.0)),
        "imaginary_part" | "im" => Some(Complex::real(z.1)),
        _ => return unsupported(&name),
    })
}

/// From the base of `at` to its value of `variable`, by Simpson's rule.
fn integral(ctx: &Ctx<'_>, integrand: Expr, variable: Expr, at: &Point) -> Number {
    const STEPS: usize = 12;
    let end = at.get(variable).ok_or(Missing::Undefined)?;
    let step = (end.0 - at.base) / STEPS as f64;
    let mut sum = Complex(0.0, 0.0);
    for i in 0..=STEPS {
        let here = at.with(&[(variable, at.base + step * i as f64)]);
        let weight = match i {
            0 | STEPS => 1.0,
            _ if i % 2 == 1 => 4.0,
            _ => 2.0,
        };
        sum = sum.add(evaluate(ctx, integrand, &here)?.times(weight));
    }
    Ok(sum.times(step / 3.0))
}

/// Whether a condition holds; values closer than 1e-7 count as equal.
pub fn holds(ctx: &Ctx<'_>, condition: Expr, at: &Point) -> Result<bool, Missing> {
    use BuiltinFunction as F;
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(condition).unwrap()
    else {
        return Err(Missing::Unsupported("a condition".into()));
    };
    if function == F::True.id() {
        return Ok(true);
    }
    if function == F::False.id() {
        return Ok(false);
    }
    if function == F::And.id() || function == F::Or.id() {
        let all = function == F::And.id();
        for &part in arguments {
            if holds(ctx, part, at)? != all {
                return Ok(!all);
            }
        }
        return Ok(all);
    }
    if function == F::Not.id() {
        return Ok(!holds(ctx, arguments[0], at)?);
    }
    if function == F::Element.id() {
        let value = match evaluate(ctx, arguments[0], at) {
            Err(Missing::Undefined) => return Ok(false),
            value => value?,
        };
        return match crate::support::text(ctx, arguments[1]).as_str() {
            "Reals" | "ℝ" => Ok(value.1.abs() < 1e-7),
            "Integers" | "ℤ" => {
                Ok(value.1.abs() < 1e-7 && (value.0 - value.0.round()).abs() < 1e-7)
            }
            "NonpositiveReals" => Ok(value.1.abs() < 1e-7 && value.0 < 1e-7),
            "Complexes" | "ℂ" => Ok(true),
            other => Err(Missing::Unsupported(other.to_string())),
        };
    }
    let mut values = Vec::new();
    for &argument in arguments {
        match evaluate(ctx, argument, at) {
            Ok(value) => values.push(value),
            Err(Missing::Undefined) => return Ok(false),
            Err(missing) => return Err(missing),
        }
    }
    let &[a, b] = values.as_slice() else {
        return Err(Missing::Unsupported("a relation".into()));
    };
    let gap = a.subtract(b);
    if function == F::Equal.id() {
        return Ok(gap.size() < 1e-7);
    }
    if function == F::NotEqual.id() {
        return Ok(gap.size() > 1e-200);
    }
    if gap.1.abs() > 1e-7 {
        return Ok(false);
    }
    if function == F::Less.id() || function == F::LessOrEqual.id() {
        return Ok(gap.0 < 1e-7);
    }
    if function == F::Greater.id() || function == F::GreaterOrEqual.id() {
        return Ok(gap.0 > -1e-7);
    }
    Err(Missing::Unsupported("a relation".into()))
}

/// A family with the formulas of its derivatives.
pub struct Curves<'a> {
    pub family: &'a Family,
    /// `x`, or the parameter of the curve.
    variable: Expr,
    /// `y, y', …` in `x`, or `(x, y)` and its derivatives by the parameter,
    /// or the relation with its first derivatives by `x` and `y`.
    formulas: Vec<Vec<Expr>>,
}

impl<'a> Curves<'a> {
    pub fn new(ctx: &Ctx<'_>, equation: &Equation, family: &'a Family) -> Self {
        let order = equation.order();
        let chain = |e: Expr, variable: Expr| {
            let mut all = vec![e];
            for _ in 0..order {
                let last = all[all.len() - 1];
                all.push(build::derivative(ctx, last, variable).unwrap());
            }
            all
        };
        let (variable, formulas) = match family.relation {
            Relation::Explicit(y) => (equation.x, vec![chain(y, equation.x)]),
            Relation::Parametric { parameter, x, y } => {
                (parameter, vec![chain(x, parameter), chain(y, parameter)])
            }
            Relation::Implicit(e) => {
                let by = |e, variable| build::derivative(ctx, e, variable).unwrap();
                let (x, y) = (equation.x, equation.y());
                let mut all = vec![e, by(e, x), by(e, y)];
                if order > 1 {
                    all.extend([by(all[1], x), by(all[1], y), by(all[2], y)]);
                }
                (equation.x, vec![all])
            }
        };
        Curves {
            family,
            variable,
            formulas,
        }
    }

    /// The symbols of the constants, and the parameter of a curve.
    pub fn unknowns(&self) -> Vec<Expr> {
        let mut unknowns = self.family.constants.clone();
        if matches!(self.family.relation, Relation::Parametric { .. }) {
            unknowns.push(self.variable);
        }
        unknowns
    }

    /// `x`, and `y` with its derivatives, at a point. For an implicit
    /// family the point has a value of `y`, and the relation must hold.
    pub fn jets(
        &self,
        ctx: &Ctx<'_>,
        equation: &Equation,
        at: &Point,
    ) -> Result<(Complex, Vec<Complex>), Missing> {
        let values = self
            .formulas
            .iter()
            .map(|chain| chain.iter().map(|e| evaluate(ctx, *e, at)).collect())
            .collect::<Result<Vec<Vec<Complex>>, _>>()?;
        let quotient = |a: Complex, b: Complex| a.divide(b).ok_or(Missing::Undefined);
        let x = at.get(equation.x);
        match self.family.relation {
            Relation::Explicit(_) => Ok((x.unwrap(), values[0].clone())),
            Relation::Implicit(_) => {
                let e = &values[0];
                let slope = quotient(e[1].times(-1.0), e[2])?;
                let mut jets = vec![at.get(equation.y()).unwrap(), slope];
                if equation.order() > 1 {
                    // e_xx + 2 e_xy y' + e_yy y'² + e_y y'' = 0
                    let bend = e[3]
                        .add(e[4].multiply(slope).times(2.0))
                        .add(e[5].multiply(slope).multiply(slope));
                    jets.push(quotient(bend.times(-1.0), e[2])?);
                }
                if equation.order() > 2 {
                    return Err(Missing::Unsupported("an implicit third order".into()));
                }
                Ok((x.unwrap(), jets))
            }
            Relation::Parametric { .. } => {
                let (x, y) = (&values[0], &values[1]);
                let mut jets = vec![y[0], quotient(y[1], x[1])?];
                if equation.order() > 1 {
                    // (y' x'' ...) by the quotient rule
                    let above = y[2].multiply(x[1]).subtract(y[1].multiply(x[2]));
                    jets.push(quotient(above, x[1].multiply(x[1]).multiply(x[1]))?);
                }
                if equation.order() > 2 {
                    return Err(Missing::Unsupported("a curve of the third order".into()));
                }
                Ok((x[0], jets))
            }
        }
    }

    /// Whether the conditions hold at a point that has values of `x`, the
    /// parameters, and the constants.
    pub fn conditions_hold(&self, ctx: &Ctx<'_>, at: &Point) -> Result<bool, Missing> {
        for &condition in &self.family.conditions {
            if !holds(ctx, condition, at)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// What putting a family into the equation at random points showed.
#[derive(Clone, Debug, Default)]
pub struct Report {
    /// Points at which the conditions hold and the equation does.
    pub good: usize,
    /// Points at which the conditions hold and the equation does not, or
    /// has no value.
    pub bad: Vec<String>,
    pub unsupported: Option<String>,
}

pub fn random_point(random: &mut Random, symbols: &[Expr]) -> Point {
    let mut point = Point {
        values: Vec::new(),
        base: 0.0,
    };
    for &symbol in symbols {
        point.set(symbol, Complex::real(random.coordinate()));
    }
    point
}

/// `left` with its jets in place, and the size of its terms.
fn residual(ctx: &Ctx<'_>, equation: &Equation, at: &Point) -> Result<(Complex, f64), Missing> {
    for &condition in &equation.conditions {
        if !holds(ctx, condition, at)? {
            return Err(Missing::Undefined);
        }
    }
    let mut size = 1.0;
    let mut sum = Complex(0.0, 0.0);
    for term in build::terms(ctx, equation.left).unwrap() {
        let value = evaluate(ctx, term, at)?;
        size += value.size();
        sum = sum.add(value);
    }
    Ok((sum, size))
}

/// Puts `family` into the equation at up to `points` points.
pub fn put_back(
    ctx: &Ctx<'_>,
    equation: &Equation,
    parameters: &[Expr],
    family: &Family,
    random: &mut Random,
    points: usize,
) -> Report {
    let curves = Curves::new(ctx, equation, family);
    let mut symbols = vec![equation.x];
    symbols.extend(parameters);
    symbols.extend(curves.unknowns());
    let mut report = Report::default();
    for _ in 0..points * 8 {
        if report.good >= points {
            break;
        }
        let mut at = random_point(random, &symbols);
        assign(ctx, &family.conditions, &mut at);
        at.base = 0.98 * at.get(equation.x).unwrap().0;
        if let Relation::Implicit(e) = family.relation {
            at.set(equation.y(), Complex::real(random.coordinate()));
            let Some(&constant) = family.constants.last() else {
                // No constant: y must be found.
                match root(ctx, &[e], &[equation.y()], &at, random, 20) {
                    Some(found) => at = found,
                    None => continue,
                }
                match check_at(ctx, equation, &curves, &at, &mut report) {
                    true => continue,
                    false => break,
                }
            };
            match root(ctx, &[e], &[constant], &at, random, 20) {
                Some(found) => at = found,
                None => continue,
            }
        }
        if !check_at(ctx, equation, &curves, &at, &mut report) {
            break;
        }
    }
    report
}

/// Gives symbols the values that conditions `a = 1` ask for.
fn assign(ctx: &Ctx<'_>, conditions: &[Expr], at: &mut Point) {
    for &condition in conditions {
        if let Some(&[a, b]) = build::arguments_of(ctx, condition, BuiltinFunction::Equal).unwrap()
        {
            for (symbol, value) in [(a, b), (b, a)] {
                if at.get(symbol).is_some()
                    && let Ok(value) = evaluate(ctx, value, at)
                {
                    at.set(symbol, value);
                    break;
                }
            }
        }
    }
}

/// Returns false when nothing more can be learned.
fn check_at(
    ctx: &Ctx<'_>,
    equation: &Equation,
    curves: &Curves<'_>,
    at: &Point,
    report: &mut Report,
) -> bool {
    match curves.conditions_hold(ctx, at) {
        Ok(true) => {}
        Ok(false) => return true,
        Err(missing) => {
            report.unsupported = Some(format!("{missing:?}"));
            return false;
        }
    }
    let describe = || {
        let values: Vec<String> = at
            .values
            .iter()
            .map(|(symbol, value)| format!("{} = {value:?}", crate::support::text(ctx, *symbol)))
            .collect();
        values.join(", ")
    };
    let (x, jets) = match curves.jets(ctx, equation, at) {
        Ok(found) => found,
        Err(Missing::Undefined) => {
            // A vertical tangent of a curve is not a fault.
            if matches!(curves.family.relation, Relation::Explicit(_)) {
                report.bad.push(format!("no value at {}", describe()));
            }
            return true;
        }
        Err(Missing::Unsupported(what)) => {
            if what != "overflow" {
                report.unsupported = Some(what);
                return false;
            }
            return true;
        }
    };
    let mut full = at.clone();
    full.set(equation.x, x);
    let mut large = false;
    for (symbol, value) in equation.jets.iter().zip(&jets) {
        full.set(*symbol, *value);
        large |= value.size() > 1e6;
    }
    if large {
        return true;
    }
    match residual(ctx, equation, &full) {
        Ok((sum, size)) if sum.size() > 1e-6 * size => report.bad.push(format!(
            "residual {sum:?} of size {size} at {}, jets {jets:?}",
            describe()
        )),
        Ok(_)
            if equation.is_real(ctx).unwrap()
                && jets
                    .iter()
                    .any(|value| value.1.abs() > 1e-6 * (1.0 + value.size())) =>
        {
            report
                .bad
                .push(format!("not real at {}: {jets:?}", describe()));
        }
        Ok(_) => report.good += 1,
        Err(Missing::Undefined) => report.bad.push(format!(
            "the equation has no value at {}, jets {jets:?}",
            describe()
        )),
        Err(Missing::Unsupported(what)) => {
            if what != "overflow" {
                report.unsupported = Some(what);
                return false;
            }
        }
    }
    true
}

/// A common real zero of `functions` in `unknowns`, by Newton's method from
/// random starts.
pub fn zero_of(
    functions: &dyn Fn(&Point) -> Option<Vec<f64>>,
    unknowns: &[Expr],
    at: &Point,
    random: &mut Random,
    starts: usize,
) -> Option<Point> {
    let n = unknowns.len();
    for _ in 0..starts {
        let mut point = at.clone();
        // Starts of very different sizes.
        let scale = [0.001, 0.1, 1.0, 1.0, 10.0, 200.0, 2000.0][random.below(7)];
        for &unknown in unknowns {
            point.set(unknown, Complex::real(scale * random.coordinate()));
        }
        let norm = |values: &[f64]| values.iter().map(|v| v * v).sum::<f64>();
        let Some(mut values) = functions(&point) else {
            continue;
        };
        for _ in 0..40 {
            if norm(&values) < 1e-22 {
                return Some(point);
            }
            let here: Vec<f64> = unknowns.iter().map(|u| point.get(*u).unwrap().0).collect();
            // Gauss-Newton: (JᵀJ) d = -Jᵀ f
            let mut columns = Vec::new();
            for (unknown, value) in unknowns.iter().zip(&here) {
                let h = 1e-6 * (1.0 + value.abs());
                let column = functions(&point.with(&[(*unknown, value + h)])).map(|moved| {
                    moved
                        .iter()
                        .zip(&values)
                        .map(|(a, b)| (a - b) / h)
                        .collect::<Vec<_>>()
                });
                columns.push(column);
            }
            let Some(columns) = columns.into_iter().collect::<Option<Vec<_>>>() else {
                break;
            };
            let dot = |a: &[f64], b: &[f64]| a.iter().zip(b).map(|(a, b)| a * b).sum::<f64>();
            let mut matrix: Vec<Vec<f64>> = (0..n)
                .map(|i| {
                    let mut row: Vec<f64> = (0..n).map(|j| dot(&columns[i], &columns[j])).collect();
                    row.push(-dot(&columns[i], &values));
                    row
                })
                .collect();
            let Some(step) = linear_solution(&mut matrix) else {
                break;
            };
            let mut factor = 1.0;
            let mut moved = None;
            while factor > 1e-4 {
                let next: Vec<(Expr, f64)> = unknowns
                    .iter()
                    .zip(here.iter().zip(&step))
                    .map(|(u, (v, d))| (*u, v + factor * d))
                    .collect();
                let next = point.with(&next);
                if let Some(found) = functions(&next)
                    && norm(&found) < norm(&values)
                {
                    moved = Some((next, found));
                    break;
                }
                factor /= 2.0;
            }
            match moved {
                Some((next, found)) => (point, values) = (next, found),
                None => break,
            }
        }
        if norm(&values) < 1e-16 {
            return Some(point);
        }
    }
    None
}

fn linear_solution(rows: &mut [Vec<f64>]) -> Option<Vec<f64>> {
    let n = rows.len();
    for column in 0..n {
        let pivot =
            (column..n).max_by(|a, b| rows[*a][column].abs().total_cmp(&rows[*b][column].abs()))?;
        rows.swap(column, pivot);
        if rows[column][column].abs() < 1e-300 {
            return None;
        }
        let first = rows[column].clone();
        for row in rows.iter_mut().skip(column + 1) {
            let factor = row[column] / first[column];
            for (entry, other) in row.iter_mut().zip(&first) {
                *entry -= factor * other;
            }
        }
    }
    let mut solution = vec![0.0; n];
    for row in (0..n).rev() {
        let known: f64 = (row + 1..n).map(|j| rows[row][j] * solution[j]).sum();
        solution[row] = (rows[row][n] - known) / rows[row][row];
    }
    Some(solution)
}

fn root(
    ctx: &Ctx<'_>,
    zeros: &[Expr],
    unknowns: &[Expr],
    at: &Point,
    random: &mut Random,
    starts: usize,
) -> Option<Point> {
    let functions = |point: &Point| {
        let mut values = Vec::new();
        for zero in zeros {
            let value = evaluate(ctx, *zero, point).ok()?;
            values.push(value.0);
            if value.1.abs() > 1e-9 {
                return None;
            }
        }
        Some(values)
    };
    zero_of(&functions, unknowns, at, random, starts)
}

/// A zero of all `functions` in one unknown, by bisection of the first one
/// between powers of ten.
fn scanned(
    functions: &dyn Fn(&Point) -> Option<Vec<f64>>,
    unknown: Expr,
    at: &Point,
) -> Option<Point> {
    let value = |c: f64| functions(&at.with(&[(unknown, c)]));
    let mut grid: Vec<f64> = (-28..=44).map(|k| 10f64.powf(k as f64 / 2.0)).collect();
    grid = grid
        .iter()
        .rev()
        .map(|c| -c)
        .chain([0.0])
        .chain(grid.iter().copied())
        .collect();
    let first = |c: f64| value(c).map(|values| values[0]);
    let mut before: Option<(f64, Option<f64>)> = None;
    for c in grid {
        let here = (c, first(c));
        let bracket = match before {
            Some((low, Some(a))) if here.1.is_some_and(|b| (a > 0.0) != (b > 0.0)) => {
                Some((low, c, a))
            }
            Some(before) => edge(&first, before, here),
            None => None,
        };
        before = Some(here);
        let Some((mut low, mut high, sign)) = bracket else {
            continue;
        };
        for _ in 0..90 {
            let middle = (low + high) / 2.0;
            match first(middle) {
                Some(value) if (value > 0.0) == (sign > 0.0) => low = middle,
                _ => high = middle,
            }
        }
        for c in [low, high] {
            if value(c).is_some_and(|values| values.iter().all(|v| v.abs() < 1e-5)) {
                return Some(at.with(&[(unknown, c)]));
            }
        }
    }
    None
}

/// Between a point where a function has a value and one where it has none:
/// two points with values of different signs on the way to the edge, and
/// the first value.
fn edge(
    function: &dyn Fn(f64) -> Option<f64>,
    one: (f64, Option<f64>),
    other: (f64, Option<f64>),
) -> Option<(f64, f64, f64)> {
    let (inside, sign, mut outside) = match (one, other) {
        ((c, Some(value)), (d, None)) | ((d, None), (c, Some(value))) => (c, value, d),
        _ => return None,
    };
    let mut last = inside;
    for _ in 0..50 {
        let middle = (last + outside) / 2.0;
        match function(middle) {
            None => outside = middle,
            Some(value) if (value > 0.0) == (sign > 0.0) => last = middle,
            Some(_) => return Some((last, middle, sign)),
        }
    }
    None
}

/// Whether some family goes through the data: `x`, and `y` with all its
/// derivatives, in `at`. `Err` names what has no numbers.
pub fn is_reached(
    ctx: &Ctx<'_>,
    equation: &Equation,
    families: &[Curves<'_>],
    at: &Point,
    random: &mut Random,
) -> Result<bool, String> {
    let wanted: Vec<f64> = equation
        .jets
        .iter()
        .map(|jet| at.get(*jet).unwrap().0)
        .collect();
    let x0 = at.get(equation.x).unwrap().0;
    let mut unknown = None;
    for curves in families {
        let is_curve = matches!(curves.family.relation, Relation::Parametric { .. });
        let close = |point: &Point| -> Option<Vec<f64>> {
            if let Relation::Implicit(e) = curves.family.relation {
                let value = evaluate(ctx, e, point).ok()?;
                let (_, jets) = curves.jets(ctx, equation, point).ok()?;
                return Some(vec![value.0, value.1, jets[1].0 - wanted[1], jets[1].1]);
            }
            let (x, jets) = curves.jets(ctx, equation, point).ok()?;
            let mut values: Vec<f64> = jets
                .iter()
                .zip(&wanted)
                .flat_map(|(jet, wanted)| [(jet.0 - wanted) / (1.0 + wanted.abs()), jet.1])
                .collect();
            if is_curve {
                values.push(x.0 - x0);
                values.push(x.1);
            }
            Some(values)
        };
        let mut start = at.clone();
        start.base = if is_curve { 0.9 * wanted[1] } else { 0.98 * x0 };
        if curves.unknowns().is_empty() {
            if let Some(values) = close(&start)
                && values.iter().all(|v| v.abs() < 1e-6)
                && curves.conditions_hold(ctx, &start) == Ok(true)
            {
                return Ok(true);
            }
            continue;
        }
        // One constant is searched for in all orders of magnitude.
        if let [constant] = curves.unknowns()[..]
            && let Some(found) = scanned(&close, constant, &start)
            && curves.conditions_hold(ctx, &found) == Ok(true)
        {
            return Ok(true);
        }
        for _ in 0..4 {
            let Some(found) = zero_of(&close, &curves.unknowns(), &start, random, 8) else {
                continue;
            };
            match curves.conditions_hold(ctx, &found) {
                Ok(true) => return Ok(true),
                Ok(false) => {}
                Err(missing) => {
                    unknown = Some(format!("{missing:?}"));
                    break;
                }
            }
        }
        if let Err(Missing::Unsupported(what)) = curves.jets(
            ctx,
            equation,
            &start.with(
                &curves
                    .unknowns()
                    .iter()
                    .map(|u| (*u, 1.1))
                    .collect::<Vec<_>>(),
            ),
        ) {
            unknown = Some(what);
        }
    }
    match unknown {
        Some(what) => Err(what),
        None => Ok(false),
    }
}

/// Random data of the equation that an answer claiming to be complete does
/// not reach.
pub fn missed(
    ctx: &Ctx<'_>,
    equation: &Equation,
    parameters: &[Expr],
    answer: &Answer,
    random: &mut Random,
    tries: usize,
) -> (usize, Vec<String>) {
    let Completeness::Complete { nonzero } = &answer.completeness else {
        return (0, Vec::new());
    };
    let families: Vec<Curves<'_>> = answer
        .families
        .iter()
        .filter(|family| !(family.kind == Kind::Particular && !family.constants.is_empty()))
        .map(|family| Curves::new(ctx, equation, family))
        .collect();
    let mut symbols = vec![equation.x];
    symbols.extend(parameters);
    symbols.extend(&equation.jets);
    let highest = equation.highest();
    let (mut reached, mut lost) = (0, Vec::new());
    for index in 0..tries {
        let mut at = random_point(random, &symbols);
        if index % 3 == 0 {
            // Where a formula for most parameters can fail.
            for &parameter in parameters {
                at.set(parameter, Complex::real(random.below(5) as f64 - 2.0));
            }
        }
        // A solution at rest, which a division may have lost.
        let constant = index % 4 == 3;
        if constant {
            for &jet in &equation.jets[1..] {
                at.set(jet, Complex::real(0.0));
            }
        }
        let unknown = if constant { equation.y() } else { highest };
        let zero = |point: &Point| {
            let (sum, _) = residual(ctx, equation, point).ok()?;
            (sum.1.abs() < 1e-9).then_some(vec![sum.0])
        };
        let Some(at) = zero_of(&zero, &[unknown], &at, random, 6) else {
            continue;
        };
        // Extreme data need more digits than there are.
        let size = |symbol| at.get(symbol).unwrap().size();
        let is_extreme = |size: f64| size > 12.0 || size < 0.05;
        if at.values.iter().any(|(_, value)| value.size() > 50.0)
            || is_extreme(size(equation.x))
            || size(equation.y()) != 0.0 && is_extreme(size(equation.y()))
        {
            continue;
        }
        if constant {
            let away = at.with(&[(equation.x, at.get(equation.x).unwrap().0 + 0.3)]);
            if !zero(&away).is_some_and(|v| v[0].abs() < 1e-8) {
                continue;
            }
        }
        if nonzero
            .iter()
            .any(|e| evaluate(ctx, *e, &at).is_ok_and(|value| value.size() < 1e-3))
        {
            continue;
        }
        match is_reached(ctx, equation, &families, &at, random) {
            Ok(true) => reached += 1,
            Ok(false) => {
                let values: Vec<String> = at
                    .values
                    .iter()
                    .map(|(symbol, value)| {
                        format!("{} = {}", crate::support::text(ctx, *symbol), value.0)
                    })
                    .collect();
                lost.push(values.join(", "));
            }
            Err(_) => {}
        }
    }
    (reached, lost)
}
