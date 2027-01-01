//! Integrals with the square root of a cubic or quartic over ℚ in
//! Legendre's elliptic integrals (`verin_algebraic_functions::legendre`).

use verin_algebraic_functions as functions;
use verin_algebraic_functions::legendre::{
    self, ElementaryTerm, Kind, LegendreForm, Number, Piece, Refusal,
};
use verin_algebraic_functions::{Field, Fraction, Polynomial, RationalField};
use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, Rational};

use super::writing::{self, Writer};
use super::{checked, reading};
use crate::build::Builder;
use crate::dependence::Dependence;
use crate::operation::{Integrator, Method};

/// An integral in Legendre's normal forms.
#[derive(Clone, Debug)]
pub enum LegendreAnswer {
    /// Antiderivatives on different parts of the real line, each with its
    /// conditions and confirmed by the independent derivative check. Their
    /// constants of integration are unrelated.
    Pieces(Vec<Expr>),
    /// The integrand is not a rational function of the variable and the
    /// square root of one polynomial, with rational coefficients, or the
    /// variable is not real.
    NotRead,
    Refused(Refusal),
    /// The expressions were not confirmed.
    Unconfirmed,
}

/// Integrates `integrand`, a rational function of the real `variable` and of
/// the square root of a cubic or quartic, or of a polynomial of degree 6 or 8
/// that is symmetric about a point where that reduces to these.
pub fn integrate_in_legendre_form(
    ctx: &Ctx<'_>,
    integrand: Expr,
    variable: Expr,
) -> Result<LegendreAnswer, Error> {
    let Some(survey) = reading::survey(ctx, variable, integrand)? else {
        return Ok(LegendreAnswer::NotRead);
    };
    let [root] = survey.roots.as_slice() else {
        return Ok(LegendreAnswer::NotRead);
    };
    let integrator = Integrator {
        ctx,
        variable,
        method: Method::Algorithms,
        rubi_depth: None,
        citations: Default::default(),
        partial_guards: None,
    };
    let builder = integrator.builder(Vec::new())?;
    if root.index != 2 || !survey.letters.is_empty() || !builder.real {
        return Ok(LegendreAnswer::NotRead);
    }
    let k = RationalField::new(ctx.run());
    let Some(read) = reading::read(ctx, &k, variable, &survey, integrand)? else {
        return Ok(LegendreAnswer::NotRead);
    };
    let radicand = match read.extensions.as_slice() {
        [extension] => extension.power[0].clone(),
        _ => return Err(crate::internal("one root gives one extension")),
    };
    if !radicand.denominator().is_constant() {
        return Ok(LegendreAnswer::Refused(Refusal::Radicand));
    }
    // A + B y = A + B P/y.
    let over_root = checked(read.coefficients[1].multiply(&radicand, &k))?;
    let values = match antiderivatives(&k, &builder, &over_root, radicand.numerator())? {
        Ok(values) => values,
        Err(refusal) => return Ok(LegendreAnswer::Refused(refusal)),
    };
    let writer = Writer {
        monomials: Vec::new(),
        builder: &builder,
    };
    let rational = if read.coefficients[0].is_zero() {
        None
    } else {
        let rest = writer.fraction(&read.coefficients[0], &|c: &Rational| builder.rational(c))?;
        let dependence = Dependence::new(variable);
        let value = integrator.rational(rest, &dependence, Vec::new(), 1, false)?;
        if value.is_none() {
            return Ok(LegendreAnswer::Unconfirmed);
        }
        value
    };
    let positive = ctx.construct_builtin(B::Greater, &[root.base, builder.integer(0)?])?;
    let mut pieces = Vec::with_capacity(values.len());
    for (value, inside) in values {
        let mut terms = vec![value];
        terms.extend(rational);
        let mut conditions = vec![positive];
        conditions.extend(inside);
        let value = ctx.guarded(builder.add(&terms)?, &conditions)?;
        let value = integrator.with_derivative_guards(value)?;
        if !integrator.checked_candidate(integrand, value)? {
            return Ok(LegendreAnswer::Unconfirmed);
        }
        pieces.push(value);
    }
    Ok(LegendreAnswer::Pieces(pieces))
}

/// An antiderivative of the part with the root, and the conditions for its
/// part of the line besides a positive radicand.
type OnInterval = (Expr, Vec<Expr>);

/// Of `over_root/√radicand`.
fn antiderivatives(
    k: &RationalField<'_>,
    builder: &Builder<'_, '_>,
    over_root: &Fraction<Rational>,
    radicand: &Polynomial<Rational>,
) -> Result<Result<Vec<OnInterval>, Refusal>, Error> {
    if radicand.degree_or_zero() > 4 {
        return in_square(k, builder, over_root, radicand);
    }
    let form = match checked(legendre::legendre_form(k, over_root, radicand))? {
        Ok(form) => form,
        Err(refusal) => return Ok(Err(refusal)),
    };
    let writer = Writer::with_square_root(builder, radicand)?;
    let constants = Constants::new(k, builder, &form)?;
    form.pieces
        .iter()
        .map(|piece| {
            let (value, inside) = constants.piece(&writer, piece)?;
            Ok((value, inside.into_iter().collect()))
        })
        .collect::<Result<_, Error>>()
        .map(Ok)
}

/// For a radicand in `t = (x − c)²`, from two elliptic integrals in `t`.
fn in_square(
    k: &RationalField<'_>,
    builder: &Builder<'_, '_>,
    over_root: &Fraction<Rational>,
    radicand: &Polynomial<Rational>,
) -> Result<Result<Vec<OnInterval>, Refusal>, Error> {
    let ctx = builder.ctx;
    let forms = match checked(legendre::even_forms(k, over_root, radicand))? {
        Ok(forms) => forms,
        Err(refusal) => return Ok(Err(refusal)),
    };
    let center = builder.rational(&checked(k.negate(&forms.center))?)?;
    let distance = builder.add(&[builder.variable, center])?;
    let square = Builder {
        ctx,
        variable: builder.multiply(&[distance, distance])?,
        parameters: Vec::new(),
        real: true,
    };
    let t = Polynomial::monomial(k, k.one(), 1);
    let times_square = checked(functions::polynomial::multiply(k, &t, &forms.radicand))?;
    let even_writer = Writer::with_square_root(&square, &times_square)?;
    let odd_writer = Writer::with_square_root(&square, &forms.radicand)?;
    let mut values = Vec::with_capacity(forms.intervals.len());
    for interval in &forms.intervals {
        let mut terms = Vec::new();
        let mut conditions = Vec::new();
        if let (Some(form), Some(index)) = (&forms.even, interval.even) {
            let constants = Constants::new(k, &square, form)?;
            let (value, inside) = constants.piece(&even_writer, &form.pieces[index])?;
            let magnitude = ctx.construct_builtin(B::Magnitude, &[distance])?;
            let sign = builder.divide(distance, magnitude)?;
            terms.push(builder.multiply(&[sign, value])?);
            let zero = builder.integer(0)?;
            conditions.push(ctx.construct_builtin(B::NotEqual, &[distance, zero])?);
            conditions.extend(inside);
        }
        if let (Some(form), Some(index)) = (&forms.odd, interval.odd) {
            let constants = Constants::new(k, &square, form)?;
            let (value, inside) = constants.piece(&odd_writer, &form.pieces[index])?;
            terms.push(value);
            conditions.extend(inside);
        }
        values.push((builder.add(&terms)?, conditions));
    }
    Ok(Ok(values))
}

/// The numbers of a form as expressions.
struct Constants<'b, 'c, 'w> {
    builder: &'b Builder<'c, 'w>,
    /// `θ`.
    root: Expr,
    /// `√D`, or 0 when it does not occur.
    square_root: Expr,
}

impl<'b, 'c, 'w> Constants<'b, 'c, 'w> {
    fn new(
        k: &RationalField<'_>,
        builder: &'b Builder<'c, 'w>,
        form: &LegendreForm<'_>,
    ) -> Result<Self, Error> {
        let (modulus, index) = form.numbers.root();
        let root = if modulus.degree_or_zero() == 1 {
            builder.rational(&checked(k.negate(&modulus.coefficient(k, 0)))?)?
        } else {
            writing::root(builder, modulus.coefficients().to_vec(), index)?.0
        };
        let mut constants = Constants {
            builder,
            root,
            square_root: builder.integer(0)?,
        };
        if let Some(radicand) = form.numbers.radicand() {
            constants.square_root = builder.square_root(constants.in_root(radicand)?)?;
        }
        Ok(constants)
    }

    /// A polynomial in `θ`.
    fn in_root(&self, a: &Polynomial<Rational>) -> Result<Expr, Error> {
        let mut coefficients = Vec::with_capacity(a.coefficients().len());
        for c in a.coefficients() {
            coefficients.push(self.builder.rational(c)?);
        }
        self.builder.polynomial_at(&coefficients, self.root)
    }

    fn number(&self, a: &Number) -> Result<Expr, Error> {
        let mut coefficients = Vec::with_capacity(a.coefficients().len());
        for c in a.coefficients() {
            coefficients.push(self.in_root(c)?);
        }
        self.builder.polynomial_at(&coefficients, self.square_root)
    }

    /// An antiderivative, and the condition for the part of the line.
    fn piece(
        &self,
        writer: &Writer<'_, '_, '_>,
        piece: &Piece<Number>,
    ) -> Result<(Expr, Option<Expr>), Error> {
        let builder = self.builder;
        let number = |a: &Number| self.number(a);
        let y = writer.monomials[1];
        // v is in lowest terms as its determinant is not zero.
        let coordinate = builder.divide(
            writer.polynomial(&piece.coordinate.numerator, &number)?,
            writer.polynomial(&piece.coordinate.denominator, &number)?,
        )?;
        let sine = builder.multiply(&[
            coordinate,
            builder.square_root(writer.fraction(&piece.sine, &number)?)?,
        ])?;
        let amplitude = builder.function("arcsin", sine)?;
        let parameter = number(&piece.parameter)?;
        let mut kinds = Vec::new();
        for (name, coefficient) in [
            ("elliptic_integral_first_kind", &piece.first),
            ("elliptic_integral_second_kind", &piece.second),
        ] {
            if !coefficient.is_zero() {
                let value = self.call(name, &[amplitude, parameter])?;
                kinds.push(builder.multiply(&[number(coefficient)?, value])?);
            }
        }
        for (characteristic, coefficient) in &piece.third {
            let arguments = [amplitude, number(characteristic)?, parameter];
            let value = self.call("elliptic_integral_third_kind", &arguments)?;
            kinds.push(builder.multiply(&[number(coefficient)?, value])?);
        }
        let mut terms = Vec::new();
        if !kinds.is_empty() {
            let scale = builder.square_root(number(&piece.scale)?)?;
            terms.push(builder.divide(builder.add(&kinds)?, scale)?);
        }
        if !piece.exact.is_zero() {
            let factor = writer.fraction(&piece.exact, &number)?;
            terms.push(builder.multiply(&[factor, y])?);
        }
        for term in &piece.elementary {
            terms.push(self.elementary(writer, term, y)?);
        }
        let inside = match &piece.bound {
            None => None,
            Some(bound) => {
                let square = builder.multiply(&[coordinate, coordinate])?;
                let conditions = [number(bound)?, square];
                Some(builder.ctx.construct_builtin(B::Greater, &conditions)?)
            }
        };
        Ok((builder.add(&terms)?, inside))
    }

    fn elementary(
        &self,
        writer: &Writer<'_, '_, '_>,
        term: &ElementaryTerm<Number>,
        y: Expr,
    ) -> Result<Expr, Error> {
        let builder = self.builder;
        let number = |a: &Number| self.number(a);
        let scale = builder.square_root(number(&term.radicand)?)?;
        let fraction = |f: &Fraction<Number>| writer.fraction(f, &number);
        let root = builder.multiply(&[fraction(&term.root)?, y])?;
        let value = match term.kind {
            Kind::Logarithm => {
                let root = builder.multiply(&[scale, root])?;
                let argument = builder.add(&[fraction(&term.rational)?, root])?;
                builder.logarithm(argument, true)?
            }
            Kind::Arctangent => builder.function("arctan", builder.divide(root, scale)?)?,
        };
        builder.divide(
            builder.multiply(&[number(&term.coefficient)?, value])?,
            scale,
        )
    }

    fn call(&self, name: &str, arguments: &[Expr]) -> Result<Expr, Error> {
        let ctx = self.builder.ctx;
        let function = ctx
            .registry()
            .function(name)
            .ok_or_else(|| crate::internal("an elliptic integral is not registered"))?;
        ctx.construct(function, arguments)
    }
}
