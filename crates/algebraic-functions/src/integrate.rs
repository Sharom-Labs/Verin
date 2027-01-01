//! The integral of an algebraic function: each step with what it proves.

use verin_arithmetic::Integer;

use crate::certificate;
use crate::constants::{Splitting, splitting_field};
use crate::derivation::{BasisDerivatives, OrdinaryDerivation};
use crate::error::{Error, Result};
use crate::field::{AlgebraicExtension, BaseField, Field};
use crate::fraction::Fraction;
use crate::function_field::{Element, FunctionField};
use crate::hermite;
use crate::ideal::Ideal;
use crate::model::{AlgebraicIntegrand, Model, Preparation};
use crate::outcome::{
    ElementaryIntegral, IncompleteReason, Integral, Limits, LogarithmTerm, Obstruction,
};
use crate::polynomial::{self, Polynomial};
use crate::residues::{self, PolesByFactor};
use crate::torsion::{Construction, DivisorPair, Torsion, torsion};

/// Integrates an algebraic function with coefficients in the base: ℚ, or
/// `ℚ(a, b, …)` with letters that are independent of each other and of the
/// variable. What the answer says about values of the letters is another
/// question: see [`crate::parametric`].
///
/// An elementary answer has passed [`verify`](crate::verify).
pub fn integrate<K: BaseField>(
    k: &K,
    integrand: &AlgebraicIntegrand<K::Element>,
    limits: &Limits,
) -> Result<Integral<K>> {
    let needed = integrand.dimension()?;
    if needed > limits.field_degree {
        return Ok(Integral::Incomplete(IncompleteReason::FieldDegree {
            needed,
            limit: limits.field_degree,
        }));
    }
    let (rational, rest) = integrand.without_trace(k)?;
    let model = match Model::prepare(k, &rest)? {
        Preparation::Zero => None,
        Preparation::Ready(model) => Some(model),
        Preparation::Incomplete(reason) => return Ok(Integral::Incomplete(reason)),
    };
    let mut answer = ElementaryIntegral {
        constants: AlgebraicExtension::trivial(k.clone()),
        algebraic: vec![Fraction::zero(k); needed],
        rational,
        logarithms: Vec::new(),
    };
    if let Some(model) = model {
        match on_curve(&model, limits)? {
            Found::Integral {
                rational,
                constants,
                logarithms,
            } => {
                answer.algebraic = model.rational_in_monomials(&rational)?;
                for (coefficient, order, function) in logarithms {
                    answer.logarithms.push(LogarithmTerm {
                        coefficient,
                        argument: model.in_monomials(&constants, &function)?,
                        order,
                    });
                }
                answer.constants = constants;
            }
            Found::Obstruction(obstruction) => return Ok(Integral::NotElementary(obstruction)),
            Found::Incomplete(reason) => return Ok(Integral::Incomplete(reason)),
        }
    }
    if !certificate::verify(k, integrand, &answer)? {
        return Err(Error::Internal(
            "an algebraic integral does not differentiate to its integrand",
        ));
    }
    Ok(Integral::Elementary(Box::new(answer)))
}

/// A coefficient, the order of its divisor class, and a function.
type Logarithm<E> = (Polynomial<E>, usize, Element<Polynomial<E>>);

enum Found<K: Field> {
    Integral {
        rational: Element<K::Element>,
        constants: AlgebraicExtension<K>,
        logarithms: Vec<Logarithm<K::Element>>,
    },
    Obstruction(Obstruction),
    Incomplete(IncompleteReason),
}

fn on_curve<K: BaseField>(model: &Model<K>, limits: &Limits) -> Result<Found<K>> {
    let field = &model.field;
    let k = field.constants();
    if field.constant_field_degree() != 1 {
        return Err(Error::Internal("a curve in normal form is reducible"));
    }
    let reduction = hermite::reduce(
        field,
        &model.derivatives,
        &OrdinaryDerivation,
        &model.integrand,
    )?;
    // The integrand has no pole at infinity, so in `∫ = v + Σ c log u` the
    // function v has none either, and v − g is integral at finite places. In
    // the normal basis v − g has polynomial coordinates and g proper ones, so
    // a coordinate of v of negative degree is that of g, and v regular at
    // infinity forces v = g up to a constant.
    let rest = reduction.remaining;
    if field
        .degree_at_infinity(&rest)
        .is_some_and(|order| order > -2)
    {
        return Ok(Found::Obstruction(Obstruction::SecondKind));
    }
    let found = |constants, logarithms| Found::Integral {
        rational: reduction.rational,
        constants,
        logarithms,
    };
    if rest.is_zero() {
        return Ok(found(AlgebraicExtension::trivial(k.clone()), Vec::new()));
    }
    let poles = match poles_by_factor(field, &rest, limits)? {
        Ok(poles) => poles,
        Err(reason) => return Ok(Found::Incomplete(reason)),
    };
    let mut residue_factors: Vec<Polynomial<K::Element>> = Vec::new();
    for factor in poles.iter().flat_map(|found| &found.residues) {
        if !residue_factors.contains(factor) {
            residue_factors.push(factor.clone());
        }
    }
    if residue_factors.is_empty() {
        // No residue: a differential without poles, which is the
        // derivative of something elementary only if it is zero.
        return Ok(Found::Obstruction(Obstruction::FirstKind));
    }
    let splitting = match splitting_field(k, &residue_factors, limits.residue_field_degree)? {
        Ok(splitting) => splitting,
        Err(needed) => {
            return Ok(Found::Incomplete(IncompleteReason::ResidueFieldDegree {
                needed,
                limit: limits.residue_field_degree,
            }));
        }
    };
    let extended = Extended::new(model, &rest, splitting.field.clone())?;
    let residues = Residues {
        poles: &poles,
        factors: &residue_factors,
        splitting: &splitting,
    };
    for construction in [Construction::Modular, Construction::Exact] {
        let logarithms = match logarithms(model, &extended, &residues, construction, limits)? {
            Logarithms::Found(logarithms) => logarithms,
            Logarithms::Obstruction(obstruction) => return Ok(Found::Obstruction(obstruction)),
            Logarithms::Incomplete(reason) => return Ok(Found::Incomplete(reason)),
        };
        let left = extended.without(&logarithms)?;
        if left.is_zero() {
            return Ok(found(splitting.field, logarithms));
        }
        // The residues of what is left are `Σ βⱼ (Dⱼ − (uⱼ)/mⱼ)`, and the
        // `βⱼ` are linearly independent over ℚ. So it has no poles exactly
        // when every uⱼ has the divisor `mⱼ Dⱼ`, which proves the functions
        // that came from images modulo primes. Then an elementary integral
        // would have exactly these logarithms, and a differential without
        // poles is the derivative of something elementary only if it is
        // zero.
        if residues::is_without_poles(&extended.field, &left)? {
            if k.letters() > 0 {
                // For values of the letters, `left` must not vanish at every
                // root of the modulus. A coefficient is a polynomial in the
                // root of lower degree than the modulus, and asking whether
                // it is zero has recorded its leading coefficient. So it is
                // enough that the modulus keeps its roots apart, which
                // inverting its derivative records.
                let modulus = extended.field.constants().modulus();
                polynomial::inverse_modulo(k, &polynomial::derivative(k, modulus)?, modulus)?;
            }
            return Ok(Found::Obstruction(Obstruction::FirstKind));
        }
    }
    Err(Error::Internal(
        "a function does not have the divisor it was made for",
    ))
}

/// The residue values above each irreducible factor of the denominator
/// that has a nonzero one.
fn poles_by_factor<K: BaseField>(
    field: &FunctionField<K>,
    rest: &Element<K::Element>,
    limits: &Limits,
) -> Result<std::result::Result<Vec<PolesByFactor<K::Element>>, IncompleteReason>> {
    let k = field.constants();
    let mut result = Vec::new();
    if rest.denominator().is_constant() {
        return Ok(Ok(result));
    }
    for support in k.factor(rest.denominator())? {
        let needed = field.degree() * support.degree_or_zero();
        if needed > limits.pole_dimension {
            return Ok(Err(IncompleteReason::PoleDimension {
                needed,
                limit: limits.pole_dimension,
            }));
        }
        let found = residues::poles(field, rest, support)?;
        let values = residues::nonzero_factors(k, &found.minimal_polynomial)?;
        if !values.is_empty() {
            result.push(PolesByFactor {
                support: found.support,
                residues: values,
            });
        }
    }
    Ok(Ok(result))
}

/// The curve, its derivation, and the differential with simple poles over
/// the field of the residues.
struct Extended<K: Field> {
    field: FunctionField<AlgebraicExtension<K>>,
    derivatives: BasisDerivatives<Polynomial<K::Element>>,
    differential: Element<Polynomial<K::Element>>,
}

/// The residues of the differential: where they are, their irreducible
/// polynomials, and a field that contains them.
struct Residues<'a, K: Field> {
    poles: &'a [PolesByFactor<K::Element>],
    factors: &'a [Polynomial<K::Element>],
    splitting: &'a Splitting<K>,
}

impl<K: BaseField> Extended<K> {
    fn new(
        model: &Model<K>,
        rest: &Element<K::Element>,
        constants: AlgebraicExtension<K>,
    ) -> Result<Self> {
        const MISSING: Error = Error::Internal("an embedding of constants is undefined");
        let image = |value: &K::Element| -> Result<Option<Polynomial<K::Element>>> {
            Ok(Some(constants.embed(value)))
        };
        let field = model
            .field
            .with_constants(&constants, &image)?
            .ok_or(MISSING)?;
        let derivatives = model
            .derivatives
            .with_constants(&constants, &image)?
            .ok_or(MISSING)?;
        let numerators = rest
            .numerators()
            .iter()
            .map(|p| constants.embed_polynomial(p))
            .collect();
        let differential =
            field.element(numerators, constants.embed_polynomial(rest.denominator()))?;
        Ok(Extended {
            field,
            derivatives,
            differential,
        })
    }

    /// The differential minus `Σ coefficient · du/u`.
    fn without(
        &self,
        logarithms: &[Logarithm<K::Element>],
    ) -> Result<Element<Polynomial<K::Element>>> {
        let mut rest = self.differential.clone();
        for (coefficient, _, function) in logarithms {
            let derivative = self.field.logarithmic_derivative(
                &self.derivatives,
                &OrdinaryDerivation,
                function,
            )?;
            let term = self.field.scale(&derivative, coefficient)?;
            rest = self.field.subtract(&rest, &term)?;
        }
        Ok(rest)
    }
}

enum Logarithms<E> {
    Found(Vec<Logarithm<E>>),
    Obstruction(Obstruction),
    Incomplete(IncompleteReason),
}

/// The logarithms that the residues determine.
///
/// With a basis `β₁, …` over ℤ of the group of the residue values,
/// `ρ = Σ n_(ρ,j) βⱼ`, let `Dⱼ = Σ n_(ρ,j) δ_ρ`. If the integral is
/// elementary, a multiple of every `Dⱼ` is principal: the coefficients of its
/// logarithms can be taken linearly independent over ℚ and include the `βⱼ`
/// up to factors in ℚ, and then comparing residues gives the divisors.
/// Conversely `mⱼ Dⱼ = (uⱼ)` gives `Σ (βⱼ/mⱼ) log uⱼ` the residues of the
/// differential.
fn logarithms<K: BaseField>(
    model: &Model<K>,
    extended: &Extended<K>,
    residues: &Residues<'_, K>,
    construction: Construction,
    limits: &Limits,
) -> Result<Logarithms<K::Element>> {
    let field = &extended.field;
    let constants = field.constants();
    let k = constants.base();
    let mut values = Vec::new();
    let mut divisors = Vec::new();
    for (factor, roots) in residues.factors.iter().zip(&residues.splitting.roots) {
        for root in roots {
            let mut divisor = field.unit_ideal();
            for part in residues
                .poles
                .iter()
                .filter(|part| part.residues.contains(factor))
            {
                let support = constants.embed_polynomial(&part.support);
                let above = crate::residues::residue_divisor(
                    field,
                    &extended.differential,
                    &support,
                    root,
                )?;
                divisor = field.multiply_ideals(&divisor, &above)?;
            }
            divisors.push(divisor);
            values.push(
                (0..constants.degree())
                    .map(|power| root.coefficient(k, power))
                    .collect::<Vec<_>>(),
            );
        }
    }
    let relations = k.integer_relations(&values)?;
    let mut logarithms = Vec::with_capacity(relations.basis.len());
    for (index, basis) in relations.basis.iter().enumerate() {
        let multiplicities: Vec<&Integer> = relations
            .multiplicities
            .iter()
            .map(|row| &row[index])
            .collect();
        let pair = match divisor_pair(field, &divisors, &multiplicities, limits)? {
            Ok(pair) => pair,
            Err(reason) => return Ok(Logarithms::Incomplete(reason)),
        };
        match torsion(&model.field, field, &pair, construction, limits)? {
            Torsion::Principal { order, function } => {
                let order_value = k.integer(
                    i64::try_from(order).map_err(|_| Error::Internal("an order overflowed"))?,
                )?;
                let coefficient = polynomial::scale(
                    k,
                    &Polynomial::new(k, basis.clone()),
                    &k.inverse(&order_value)?,
                )?;
                logarithms.push((coefficient, order, function));
            }
            Torsion::NotTorsion(evidence) => {
                return Ok(Logarithms::Obstruction(Obstruction::NotTorsion(evidence)));
            }
            Torsion::Incomplete(reason) => return Ok(Logarithms::Incomplete(reason)),
        }
    }
    Ok(Logarithms::Found(logarithms))
}

/// `Σ multiplicities[i] · divisors[i]` as the difference of its positive
/// and its negative part.
fn divisor_pair<L: Field>(
    field: &FunctionField<L>,
    divisors: &[Ideal<L::Element>],
    multiplicities: &[&Integer],
    limits: &Limits,
) -> Result<std::result::Result<DivisorPair<L::Element>, IncompleteReason>> {
    let mut exponents = Vec::with_capacity(divisors.len());
    let mut needed: usize = 0;
    for (divisor, multiplicity) in divisors.iter().zip(multiplicities) {
        let Some(exponent) = multiplicity
            .to_i64()
            .and_then(|value| isize::try_from(value).ok())
        else {
            return Ok(Err(IncompleteReason::ResidueMultiple));
        };
        let degree = usize::try_from(divisor.degree())
            .map_err(|_| Error::Internal("a residue divisor is not integral"))?;
        if exponent > 0 {
            needed = needed.saturating_add(degree.saturating_mul(exponent.unsigned_abs()));
        }
        exponents.push(exponent);
    }
    // Before the powers are computed.
    if needed > limits.divisor_degree {
        return Ok(Err(IncompleteReason::DivisorDegree {
            needed,
            limit: limits.divisor_degree,
        }));
    }
    let mut pair = DivisorPair {
        zeros: field.unit_ideal(),
        poles: field.unit_ideal(),
    };
    for (divisor, exponent) in divisors.iter().zip(exponents) {
        let power = field.power_of_ideal(divisor, exponent.unsigned_abs())?;
        let side = if exponent > 0 {
            &mut pair.zeros
        } else {
            &mut pair.poles
        };
        *side = field.multiply_ideals(side, &power)?;
    }
    // The residues of a differential add up to zero, and the basis is
    // linearly independent, so this holds for each of its coordinates.
    if pair.zeros.degree() != pair.poles.degree() {
        return Err(Error::Internal("the residues do not add up to zero"));
    }
    Ok(Ok(pair))
}
