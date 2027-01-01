//! The integral of an algebraic function: each step with what it proves.

use crate::certificate;
use crate::confirmation::{Residual, is_confirmed};
use crate::constants::{Splitting, splitting_field};
use crate::derivation::{BasisDerivatives, OrdinaryDerivation};
use crate::error::{Error, Result};
use crate::field::{AlgebraicExtension, BaseField, Field, IntegerRelations};
use crate::fraction::Fraction;
use crate::function_field::{Element, FunctionField};
use crate::hermite;
use crate::model::{AlgebraicIntegrand, Model, Preparation};
use crate::outcome::{
    ElementaryIntegral, IncompleteReason, Integral, Limits, LogarithmTerm, Obstruction,
    TorsionEvidence,
};
use crate::polynomial::{self, Pair, Polynomial};
use crate::residues::{self, PolesByFactor};
use crate::torsion::{
    Comparison, Construction, Order, ResidueClass, ResidueData, ResidueDivisor, Torsion,
    compare_logarithms, order_at_places, principal_multiple,
};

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
        Preparation::Zero => {
            let answer = ElementaryIntegral {
                constants: AlgebraicExtension::trivial(k.clone()),
                algebraic: vec![Fraction::zero(k); needed],
                rational,
                logarithms: Vec::new(),
            };
            return checked(k, integrand, answer)?.ok_or(WRONG);
        }
        Preparation::Ready(model) => model,
        Preparation::Incomplete(reason) => return Ok(Integral::Incomplete(reason)),
    };
    // Functions from their images modulo primes need no proof of their own
    // without letters. With letters there are none.
    let constructions = match k.letters() {
        0 => &[Construction::Modular, Construction::Exact][..],
        _ => &[Construction::Exact],
    };
    for &construction in constructions {
        let answer = match on_curve(&model, construction, limits)? {
            Found::Integral {
                algebraic,
                constants,
                logarithms,
            } => in_monomials(&model, rational.clone(), &algebraic, constants, &logarithms)?,
            Found::Obstruction(obstruction, differential) => {
                let confirmed = confirmed(&rest, &model, &differential, limits)?;
                return Ok(match confirmed {
                    Ok(()) => Integral::NotElementary(obstruction),
                    Err(reason) => Integral::Incomplete(reason),
                });
            }
            Found::Incomplete(reason) => return Ok(Integral::Incomplete(reason)),
        };
        if let Some(found) = checked(k, integrand, answer)? {
            return Ok(found);
        }
    }
    Err(WRONG)
}

const WRONG: Error =
    Error::Internal("an algebraic integral does not differentiate to its integrand");

/// Confirms by the second proof that `integrand` has no elementary integral,
/// or says why not.
fn confirmed<K: BaseField>(
    integrand: &AlgebraicIntegrand<K::Element>,
    model: &Model<K>,
    differential: &Element<K::Element>,
    limits: &Limits,
) -> Result<std::result::Result<(), IncompleteReason>> {
    let limit = limits.confirmation_prime;
    let unconfirmed = IncompleteReason::Confirmation { limit };
    if limit == 0 {
        return Ok(Err(unconfirmed));
    }
    let k = model.field.constants();
    let poles = match poles_by_factor(&model.field, differential, limits)? {
        Ok(poles) => poles,
        Err(reason) => return Ok(Err(reason)),
    };
    let factors = residue_factors(&poles);
    let splitting = match splitting_field(k, &factors, limits.residue_field_degree)? {
        Ok(splitting) => splitting,
        Err(needed) => {
            return Ok(Err(IncompleteReason::ResidueFieldDegree {
                needed,
                limit: limits.residue_field_degree,
            }));
        }
    };
    let relations = residue_relations(&splitting.field, &values(&factors, &splitting))?;
    let of_vector = |basis: &Vec<K::Element>| Polynomial::new(k, basis.clone());
    let basis: Vec<Polynomial<K::Element>> = relations.basis.iter().map(of_vector).collect();
    let residual = Residual {
        curve: &model.field,
        center: model.center.as_ref(),
        constants: &splitting.field,
        basis: &basis,
    };
    let confirmed = is_confirmed(integrand, &residual, limit)?;
    Ok(confirmed.then_some(()).ok_or(unconfirmed))
}

/// The integral in the algebra of the integrand.
fn in_monomials<K: BaseField>(
    model: &Model<K>,
    rational: Fraction<K::Element>,
    algebraic: &Element<K::Element>,
    constants: AlgebraicExtension<K>,
    found: &[Logarithm<K::Element>],
) -> Result<ElementaryIntegral<K>> {
    let mut logarithms = Vec::with_capacity(found.len());
    for (coefficient, order, function) in found {
        logarithms.push(LogarithmTerm {
            coefficient: coefficient.clone(),
            argument: model.in_monomials(&constants, function)?,
            order: *order,
        });
    }
    Ok(ElementaryIntegral {
        algebraic: model.rational_in_monomials(algebraic)?,
        constants,
        rational,
        logarithms,
    })
}

/// The integral if its derivative is the integrand.
fn checked<K: BaseField>(
    k: &K,
    integrand: &AlgebraicIntegrand<K::Element>,
    answer: ElementaryIntegral<K>,
) -> Result<Option<Integral<K>>> {
    let right = certificate::verify(k, integrand, &answer)?;
    Ok(right.then(|| Integral::Elementary(Box::new(answer))))
}

/// A coefficient, the order of its divisor class, and a function.
type Logarithm<E> = (Polynomial<E>, usize, Element<Polynomial<E>>);

enum Found<K: Field> {
    Integral {
        algebraic: Element<K::Element>,
        constants: AlgebraicExtension<K>,
        logarithms: Vec<Logarithm<K::Element>>,
    },
    /// With the differential that is left after the Hermite reduction, which
    /// has the residues of the integrand.
    Obstruction(Obstruction, Element<K::Element>),
    Incomplete(IncompleteReason),
}

/// With [`Construction::Modular`] the integral is a candidate, to be checked
/// by its derivative. The obstructions and everything with
/// [`Construction::Exact`] are proved.
fn on_curve<K: BaseField>(
    model: &Model<K>,
    construction: Construction,
    limits: &Limits,
) -> Result<Found<K>> {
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
        return Ok(Found::Obstruction(Obstruction::SecondKind, rest));
    }
    let algebraic = reduction.rational;
    if rest.is_zero() {
        return Ok(Found::Integral {
            algebraic,
            constants: AlgebraicExtension::trivial(k.clone()),
            logarithms: Vec::new(),
        });
    }
    let poles = match poles_by_factor(field, &rest, limits)? {
        Ok(poles) => poles,
        Err(reason) => return Ok(Found::Incomplete(reason)),
    };
    let residue_factors = residue_factors(&poles);
    if residue_factors.is_empty() {
        // No residue: a differential without poles, which is the
        // derivative of something elementary only if it is zero.
        return Ok(Found::Obstruction(Obstruction::FirstKind, rest));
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
    let residues = ResidueData {
        differential: rest,
        poles,
        values: values(&residue_factors, &splitting),
    };
    let constants = splitting.field;
    let classes = match classes(model, &constants, &residues, limits)? {
        Ok(classes) => classes,
        Err(Refused::Obstruction(obstruction)) => {
            return Ok(Found::Obstruction(obstruction, residues.differential));
        }
        Err(Refused::Incomplete(reason)) => return Ok(Found::Incomplete(reason)),
    };
    let extended = Extended::new(model, &residues.differential, constants)?;
    if construction == Construction::Modular {
        let compared = compare_logarithms(
            field,
            &model.derivatives,
            extended.field.constants(),
            &residues,
            &classes,
        )?;
        match compared {
            Comparison::Fails => {
                return Ok(Found::Obstruction(
                    Obstruction::FirstKind,
                    residues.differential,
                ));
            }
            Comparison::NotPrincipal(index, second) => {
                let first = classes[index].order.clone();
                let evidence = TorsionEvidence::DifferentOrders {
                    first,
                    second,
                    second_order: None,
                };
                return Ok(Found::Obstruction(
                    Obstruction::NotTorsion(evidence),
                    residues.differential,
                ));
            }
            Comparison::Holds | Comparison::Nothing => {}
        }
    }
    let logarithms = match logarithms(model, &extended, &classes, construction)? {
        Ok(logarithms) => logarithms,
        Err(obstruction) => {
            return Ok(Found::Obstruction(obstruction, residues.differential));
        }
    };
    // The caller's check by the derivative proves everything at once.
    if construction == Construction::Modular {
        return Ok(Found::Integral {
            algebraic,
            constants: extended.field.constants().clone(),
            logarithms,
        });
    }
    let left = extended.without(&logarithms)?;
    if left.is_zero() {
        return Ok(Found::Integral {
            algebraic,
            constants: extended.field.constants().clone(),
            logarithms,
        });
    }
    // The residues of what is left are `Σ βⱼ (Dⱼ − (uⱼ)/mⱼ)`, and the `βⱼ`
    // are linearly independent over ℚ. So it has no poles exactly when every
    // uⱼ has the divisor `mⱼ Dⱼ`. Then an elementary integral would have
    // exactly these logarithms, and a differential without poles is the
    // derivative of something elementary only if it is zero.
    if !residues::is_without_poles(&extended.field, &left)? {
        return Err(Error::Internal(
            "a function does not have the divisor it was made for",
        ));
    }
    // For values of the letters, `left` must not vanish at every root of the
    // modulus. A coefficient is a polynomial in the root of lower degree than
    // the modulus, and asking whether it is zero has recorded its leading
    // coefficient. So it is enough that the modulus keeps its roots apart,
    // which inverting its derivative records.
    let modulus = extended.field.constants().modulus();
    polynomial::inverse_modulo(k, &polynomial::derivative(k, modulus)?, modulus)?;
    Ok(Found::Obstruction(
        Obstruction::FirstKind,
        residues.differential,
    ))
}

/// The distinct irreducible polynomials of the residues.
fn residue_factors<E: Clone + PartialEq>(poles: &[PolesByFactor<E>]) -> Vec<Polynomial<E>> {
    let mut factors: Vec<Polynomial<E>> = Vec::new();
    for factor in poles.iter().flat_map(|found| &found.residues) {
        if !factors.contains(factor) {
            factors.push(factor.clone());
        }
    }
    factors
}

/// Relations over ℤ between the residue values, as vectors over the base.
fn residue_relations<K: BaseField>(
    constants: &AlgebraicExtension<K>,
    values: &[Pair<Polynomial<K::Element>>],
) -> Result<IntegerRelations<K::Element>> {
    let k = constants.base();
    let coordinates: Vec<Vec<K::Element>> = values
        .iter()
        .map(|(_, value)| {
            (0..constants.degree())
                .map(|power| value.coefficient(k, power))
                .collect()
        })
        .collect();
    k.integer_relations(&coordinates)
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
        let has_zero = k.is_zero(&found.minimal_polynomial.coefficient(k, 0));
        let values = residues::nonzero_factors(k, &found.minimal_polynomial)?;
        if !values.is_empty() {
            result.push(PolesByFactor {
                support: found.support,
                residues: values,
                has_zero,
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

/// Each residue value with its irreducible polynomial.
fn values<K: BaseField>(
    factors: &[Polynomial<K::Element>],
    splitting: &Splitting<K>,
) -> Vec<Pair<Polynomial<K::Element>>> {
    let mut values = Vec::new();
    for (factor, roots) in factors.iter().zip(&splitting.roots) {
        values.extend(roots.iter().map(|root| (factor.clone(), root.clone())));
    }
    values
}

/// Why there are no logarithms.
enum Refused {
    Obstruction(Obstruction),
    Incomplete(IncompleteReason),
}

/// The divisor classes that the residues determine, with the only orders
/// that they can have.
///
/// With a basis `β₁, …` over ℤ of the group of the residue values,
/// `ρ = Σ n_(ρ,j) βⱼ`, let `Dⱼ = Σ n_(ρ,j) δ_ρ`. If the integral is
/// elementary, a multiple of every `Dⱼ` is principal: the coefficients of its
/// logarithms can be taken linearly independent over ℚ and include the `βⱼ`
/// up to factors in ℚ, and then comparing residues gives the divisors.
/// Conversely `mⱼ Dⱼ = (uⱼ)` gives `Σ (βⱼ/mⱼ) log uⱼ` the residues of the
/// differential.
///
/// The residues of a differential add up to zero, and the basis is linearly
/// independent, so every `Dⱼ` has degree 0.
fn classes<'a, K: BaseField>(
    model: &Model<K>,
    constants: &AlgebraicExtension<K>,
    residues: &'a ResidueData<K>,
    limits: &Limits,
) -> Result<std::result::Result<Vec<ResidueClass<'a, K>>, Refused>> {
    let k = constants.base();
    let relations = residue_relations(constants, &residues.values)?;
    let mut classes = Vec::with_capacity(relations.basis.len());
    for (index, basis) in relations.basis.iter().enumerate() {
        let row = relations.multiplicities.iter();
        let Some(multiplicities) = row.map(|row| row[index].to_i64()).collect() else {
            return Ok(Err(Refused::Incomplete(IncompleteReason::ResidueMultiple)));
        };
        let divisor = ResidueDivisor {
            residues,
            multiplicities,
        };
        match order_at_places(&model.field, constants, &divisor, limits)? {
            Order::Candidate(order) => classes.push(ResidueClass {
                coefficient: Polynomial::new(k, basis.clone()),
                divisor,
                order,
            }),
            Order::NotTorsion(evidence) => {
                return Ok(Err(Refused::Obstruction(Obstruction::NotTorsion(evidence))));
            }
            Order::Incomplete(reason) => return Ok(Err(Refused::Incomplete(reason))),
        }
    }
    Ok(Ok(classes))
}

/// The logarithms of the classes, or the reason why one has none.
fn logarithms<K: BaseField>(
    model: &Model<K>,
    extended: &Extended<K>,
    classes: &[ResidueClass<'_, K>],
    construction: Construction,
) -> Result<std::result::Result<Vec<Logarithm<K::Element>>, Obstruction>> {
    let field = &extended.field;
    let k = field.constants().base();
    let mut logarithms = Vec::with_capacity(classes.len());
    for class in classes {
        let first = class.order.clone();
        match principal_multiple(&model.field, field, &class.divisor, first, construction)? {
            Torsion::Principal { order, function } => {
                let order_value = k.integer(
                    i64::try_from(order).map_err(|_| Error::Internal("an order overflowed"))?,
                )?;
                let coefficient =
                    polynomial::scale(k, &class.coefficient, &k.inverse(&order_value)?)?;
                logarithms.push((coefficient, order, function));
            }
            Torsion::NotTorsion(evidence) => {
                return Ok(Err(Obstruction::NotTorsion(evidence)));
            }
            Torsion::Incomplete(_) => {
                return Err(Error::Internal("a known order has no answer"));
            }
        }
    }
    Ok(Ok(logarithms))
}
