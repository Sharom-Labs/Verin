//! Linear equations with rational coefficients: exponential solutions,
//! Kovacic's algorithm, and factors of the operator, whose solutions are
//! put together by variation of parameters.

use verin_kernel::{Error, Expr, Rational, Truth};

use super::{Basis, NoBasis, variation};
use crate::build;
use crate::field::{ConstantField, Field, Fraction, FunctionField, ParameterField};
use crate::kovacic::{self, Liouvillian};
use crate::operator::{
    self, Irreducibility, Operator, exponential_solutions, factor, least_common_left_multiple,
    rational_solutions,
};
use crate::polynomial::{self, Polynomial};
use crate::problem::{Method, Outcome, Solver};
use crate::reading::{self, Constant, Constants, Reader};
use crate::third_order::{self, ThirdOrder};

/// A rational solution with the right side, if there is one.
pub(super) fn particular(
    solver: &Solver<'_, '_>,
    x: Expr,
    coefficients: &[Expr],
    right: Expr,
) -> Result<Option<Expr>, Error> {
    let ctx = solver.ctx;
    let mut all = coefficients.to_vec();
    all.push(right);
    let Some(parameters) = reading::parameters(ctx, x, &all)? else {
        return Ok(None);
    };
    let k = ParameterField::new(ctx, parameters.expressions.len());
    let f = FunctionField::new(&k);
    let reader = Reader::new(&f, x, &parameters)?;
    let operator = read_operator(&reader, coefficients)?;
    let found = rational_solutions(&f, &operator, &[reader.read(right)?])?;
    for (y, multiples) in &found.basis {
        let Some(multiple) = multiples.first().filter(|c| !k.is_zero(c)) else {
            continue;
        };
        let value = f.scale(y, &k.inverse(multiple)?)?;
        return reader.fraction(&value).map(Some);
    }
    Ok(None)
}

fn read_operator(
    reader: &Reader<'_, '_, '_, '_>,
    coefficients: &[Expr],
) -> Result<Operator<Constant>, Error> {
    let coefficients = coefficients
        .iter()
        .map(|c| reader.read(*c))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(Operator::new(reader.f, coefficients))
}

pub(super) fn bases(
    solver: &Solver<'_, '_>,
    x: Expr,
    coefficients: &[Expr],
    real: bool,
) -> Result<Result<Vec<Basis>, NoBasis>, Error> {
    let ctx = solver.ctx;
    let Some(parameters) = reading::parameters(ctx, x, coefficients)? else {
        return Ok(Err(NoBasis(Outcome::NotApplicable)));
    };
    let k = ParameterField::new(ctx, parameters.expressions.len());
    k.recording.set(true);
    let f = FunctionField::new(&k);
    let reader = Reader::new(&f, x, &parameters)?;
    let operator = read_operator(&reader, coefficients)?;
    let search = Search {
        solver,
        reader: &reader,
        real: real && reader.real,
    };
    let parts = match search.solve(&operator)? {
        Ok(parts) => parts,
        // For y'' = (x² + a) y only zero is a solution in general, and
        // x exp(x²/2) is one for a = 3. The special values are not found.
        Err(Outcome::NoneExists(_)) if !parameters.expressions.is_empty() => {
            return Ok(Err(NoBasis(Outcome::NotFound(
                "there is no Liouvillian solution for general values of the parameters",
            ))));
        }
        Err(outcome) => return Ok(Err(NoBasis(outcome))),
    };
    let mut nonzero = vec![coefficients[coefficients.len() - 1]];
    nonzero.extend(reader.recorded()?);
    Ok(Ok(parts
        .into_iter()
        .map(|part| Basis {
            functions: part.functions,
            conditions: part.conditions,
            nonzero: nonzero.clone(),
            method: part.method,
        })
        .collect()))
}

/// Solutions where the conditions hold.
#[derive(Clone)]
struct Part {
    functions: Vec<Expr>,
    conditions: Vec<Expr>,
    method: Method,
}

struct Search<'s, 'a, 'w, 'f, 'b, 'c> {
    solver: &'s Solver<'a, 'w>,
    reader: &'s Reader<'f, 'b, 'c, 'w>,
    real: bool,
}

type Parts = Result<Vec<Part>, Outcome>;

impl<'b, 'c, 'w> Search<'_, '_, 'w, '_, 'b, 'c> {
    fn field(&self) -> &FunctionField<'b, Constants<'c, 'w>> {
        self.reader.f
    }

    fn solve(&self, operator: &Operator<Constant>) -> Result<Parts, Error> {
        let f = self.field();
        let k = f.constants;
        k.check()?;
        let order = operator.order();
        if order == 0 {
            return Ok(Ok(vec![Part {
                functions: Vec::new(),
                conditions: Vec::new(),
                method: Method::RationalCoefficients,
            }]));
        }
        let found = exponential_solutions(f, operator)?;
        if found.dimension() == 0 {
            return if order == 2 {
                self.kovacic(operator)
            } else {
                self.by_factors(operator)
            };
        }
        let one = k.rational(&Rational::ONE);
        let mut functions = Vec::new();
        let mut right = Operator::scalar(f, f.one());
        for space in &found.spaces {
            let scale = self.reader.exponential_of_integral(
                self.solver.services,
                &space.logarithmic_derivative,
                &one,
            )?;
            for p in &space.polynomials {
                let p = self.reader.polynomial(p)?;
                functions.push(build::multiply(self.solver.ctx, &[p, scale])?);
            }
            for w in space.logarithmic_derivatives(f)? {
                let factor = Operator::first_order(f, &w)?;
                right = least_common_left_multiple(f, &right, &factor)?;
            }
        }
        let known = vec![Part {
            functions,
            conditions: Vec::new(),
            method: Method::RationalCoefficients,
        }];
        if found.dimension() == order {
            return Ok(Ok(known));
        }
        self.extend(operator, &right, known)
    }

    /// The solutions of `operator = m · right` from those of `right`: for
    /// each solution `v` of `m`, one of `right y = v`.
    fn extend(
        &self,
        operator: &Operator<Constant>,
        right: &Operator<Constant>,
        known: Vec<Part>,
    ) -> Result<Parts, Error> {
        let f = self.field();
        let solver = self.solver;
        let (rest, remainder) = operator::divide_right(f, operator, right)?;
        if !remainder.is_zero() {
            return Err(crate::internal("solutions do not give a right factor"));
        }
        let others = match self.solve(&rest)? {
            Ok(others) => others,
            // What is known is still a family of solutions.
            Err(_) => return Ok(Ok(known)),
        };
        let lead = self.reader.fraction(&right.coefficient(f, right.order()))?;
        let mut all = Vec::new();
        for part in &known {
            for other in &others {
                let mut functions = part.functions.clone();
                for v in &other.functions {
                    let y =
                        variation::particular(solver, self.reader.x, &part.functions, lead, *v)?;
                    functions.extend(y);
                }
                let mut conditions = part.conditions.clone();
                for condition in &other.conditions {
                    build::add_condition(solver.ctx, &mut conditions, *condition)?;
                }
                all.push(Part {
                    functions,
                    conditions,
                    method: part.method,
                });
            }
        }
        Ok(Ok(all))
    }

    /// For an operator of order three or more without exponential
    /// solutions: the solutions of the factor that acts first, and with
    /// them those of the others.
    fn by_factors(&self, operator: &Operator<Constant>) -> Result<Parts, Error> {
        let f = self.field();
        let factors = factor(f, operator)?;
        let Some(last) = factors.last() else {
            return Err(crate::internal("an operator without factors"));
        };
        if factors.len() > 1 && last.operator.order() > 1 {
            return Ok(match self.solve(&last.operator)? {
                Ok(known) => return self.extend(operator, &last.operator, known),
                // Solutions of the other factors need not be found then.
                Err(_) => Err(Outcome::NotFound("a factor of the operator was not solved")),
            });
        }
        if operator.order() == 3 {
            return self.third_order(operator);
        }
        Ok(Err(Outcome::NotFound(match last.irreducible {
            Irreducibility::Proved => "the operator is irreducible, of order four or more",
            Irreducibility::NotDecided => "no factor of the operator was found",
        })))
    }

    /// An operator of order three without factors.
    fn third_order(&self, operator: &Operator<Constant>) -> Result<Parts, Error> {
        let f = self.field();
        Ok(match third_order::liouvillian_solutions(f, operator)? {
            ThirdOrder::SymmetricSquare(root) => match self.solve(&root)? {
                Ok(parts) => Ok(self.squares(parts)?),
                Err(outcome) => Err(outcome),
            },
            ThirdOrder::Imprimitive { .. } => Err(Outcome::NotFound(
                "the logarithmic derivatives of the solutions are algebraic of degree 3",
            )),
            ThirdOrder::NoneExists => Err(Outcome::NoneExists(
                "no solution but zero is Liouvillian (Singer and Ulmer)",
            )),
            ThirdOrder::Reducible => {
                return Err(crate::internal("a factor of order one was missed"));
            }
            ThirdOrder::Open(_) => Err(Outcome::NotFound(
                "the criterion for order three is undecided",
            )),
        })
    }

    /// `y₁², y₁ y₂, y₂²`, which are independent when `y₁, y₂` are.
    fn squares(&self, parts: Vec<Part>) -> Result<Vec<Part>, Error> {
        let ctx = self.solver.ctx;
        parts
            .into_iter()
            .map(|part| {
                let &[first, second] = part.functions.as_slice() else {
                    return Err(crate::internal("order two has two solutions"));
                };
                Ok(Part {
                    functions: vec![
                        build::power(ctx, first, 2)?,
                        build::multiply(ctx, &[first, second])?,
                        build::power(ctx, second, 2)?,
                    ],
                    ..part
                })
            })
            .collect()
    }

    /// An operator of order two without exponential solutions.
    fn kovacic(&self, operator: &Operator<Constant>) -> Result<Parts, Error> {
        let f = self.field();
        Ok(match kovacic::liouvillian_solutions(f, operator)? {
            Liouvillian::Product { s, p } => Ok(self.pair(&s, &p)?),
            Liouvillian::Exponential(_) => {
                return Err(crate::internal("exponential solutions were missed"));
            }
            Liouvillian::Algebraic { .. } => Err(Outcome::NotFound(
                "the solutions are algebraic over an exponential, of degree 4, 6, or 12",
            )),
            Liouvillian::NoneExists => Err(Outcome::NoneExists(
                "no solution but zero is Liouvillian (Kovacic)",
            )),
            Liouvillian::Open(_) => Err(Outcome::NotFound("Kovacic's algorithm is undecided")),
        })
    }

    /// `exp(-∫ p/2) s^(-1/4) exp(±½ ∫ √s)`, or with `cos` and `sin` where
    /// `s < 0`.
    fn pair(&self, s: &Fraction<Constant>, p: &Fraction<Constant>) -> Result<Vec<Part>, Error> {
        let f = self.field();
        let k = f.constants;
        let solver = self.solver;
        let ctx = solver.ctx;
        let minus_half = k.ratio(-1, 2)?;
        let scale = self
            .reader
            .exponential_of_integral(solver.services, p, &minus_half)?;
        let value = self.reader.fraction(s)?;
        let value = build::rewritten(ctx, "factor", value)?;
        // √s = ± outside √inside, and both signs occur in the pair.
        let (outside, inside) = split_square(f, s)?;
        let outside = self.reader.fraction(&outside)?;
        let half_integral = |inside: Expr| -> Result<Expr, Error> {
            let root = build::square_root(ctx, inside)?;
            let rate = build::multiply(ctx, &[build::ratio(ctx, 1, 2)?, outside, root])?;
            let mut guards = Vec::new();
            let integral = solver.services.integrate(ctx, rate, self.reader.x)?;
            build::unguard(ctx, integral, &mut guards)
        };
        let quarter = build::ratio(ctx, -1, 4)?;
        let plain = self.reader.polynomial(&inside)?;
        let negated = self.reader.polynomial(&polynomial::negate(k, &inside)?)?;
        let growing = |amplitude: Expr, conditions: Vec<Expr>| -> Result<Part, Error> {
            let integral = half_integral(plain)?;
            let mut functions = Vec::with_capacity(2);
            for exponent in [integral, build::negate(ctx, integral)?] {
                let factor = build::exponential(ctx, exponent)?;
                functions.push(build::multiply(ctx, &[scale, amplitude, factor])?);
            }
            Ok(Part {
                functions,
                conditions,
                method: Method::Kovacic,
            })
        };
        if !self.real {
            return Ok(vec![growing(ctx.power(value, quarter)?, Vec::new())?]);
        }
        let amplitude = ctx.power(build::magnitude(ctx, value)?, quarter)?;
        let positive = build::nonnegative(ctx, plain)?;
        let negative = build::nonnegative(ctx, negated)?;
        let mut parts = Vec::new();
        let known =
            build::decide(ctx, positive)?.where_defined("the coefficients of the equation are");
        if known != Truth::False {
            parts.push(growing(amplitude, vec![positive])?);
        }
        if known != Truth::True {
            let phase = half_integral(negated)?;
            let mut functions = Vec::with_capacity(2);
            for name in ["cos", "sin"] {
                let wave = build::call(ctx, name, &[phase])?;
                functions.push(build::multiply(ctx, &[scale, amplitude, wave])?);
            }
            parts.push(Part {
                functions,
                conditions: vec![negative],
                method: Method::Kovacic,
            });
        }
        Ok(parts)
    }
}

/// `outside` and `inside` of a square root.
type Split<E> = (Fraction<E>, Polynomial<E>);

/// `s = outside² · inside` with a square-free polynomial `inside`.
fn split_square<K: ConstantField>(
    f: &FunctionField<'_, K>,
    s: &Fraction<K::Element>,
) -> Result<Split<K::Element>, Error> {
    let k = f.constants;
    // s = n d / d²
    let product = polynomial::multiply(k, &s.numerator, &s.denominator)?;
    let mut inside = Polynomial::constant(k, product.leading_coefficient(k));
    let mut outside = Polynomial::constant(k, k.one());
    for (factor, multiplicity) in k.factor(&product)? {
        for _ in 0..multiplicity / 2 {
            outside = polynomial::multiply(k, &outside, &factor)?;
        }
        if multiplicity % 2 == 1 {
            inside = polynomial::multiply(k, &inside, &factor)?;
        }
    }
    Ok((f.fraction(&outside, &s.denominator)?, inside))
}
