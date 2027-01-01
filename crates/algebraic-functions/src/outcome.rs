//! What the integration of an algebraic function can end with.

use crate::algebra::MonomialCoordinates;
use crate::field::{AlgebraicExtension, Field};
use crate::fraction::Fraction;
use crate::polynomial::Polynomial;

/// Three different answers: an integral, a proof that there is no
/// elementary one, or a reason why neither was found.
pub enum Integral<K: Field> {
    Elementary(Box<ElementaryIntegral<K>>),
    NotElementary(Obstruction),
    Incomplete(IncompleteReason),
}

/// `Σ algebraic[i] eᵢ + ∫ rational dx + Σ (coefficient · log argument)`,
/// where the `eᵢ` are the monomials in the algebraic functions.
///
/// The derivative of this is the integrand as an identity in the input's
/// [`Algebra`](crate::Algebra) over `K(s)(x)`;
/// [`verify`](crate::verify) checks it. It carries over to functions
/// wherever the algebraic functions are differentiable and satisfy their
/// equations, and no denominator and no argument of a logarithm vanishes.
#[derive(Clone)]
pub struct ElementaryIntegral<K: Field> {
    /// The field `K(s)` of the coefficients of the logarithms. Any root of
    /// its modulus can be taken for `s`: the identity holds for each.
    pub constants: AlgebraicExtension<K>,
    pub algebraic: MonomialCoordinates<K::Element>,
    /// The integrand's trace over K(x) divided by the degree. It has an
    /// elementary integral. It is left to the integrator of rational
    /// functions.
    pub rational: Fraction<K::Element>,
    pub logarithms: Vec<LogarithmTerm<K::Element>>,
}

#[derive(Clone, Debug)]
pub struct LogarithmTerm<E> {
    pub coefficient: Polynomial<E>,
    pub argument: MonomialCoordinates<Polynomial<E>>,
    /// The order of the divisor class: the argument's divisor is this
    /// multiple of a divisor given by the residues.
    pub order: usize,
}

/// Why no elementary integral exists. Each is a proof, given Liouville's
/// theorem; `docs/design/algebraic-integration.md` has the arguments.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Obstruction {
    /// After Hermite reduction a pole remains at infinity (in the curve's
    /// coordinate) that no algebraic function can remove: a differential
    /// of the second kind that is not exact.
    SecondKind,
    /// The differential left has no poles and is not zero.
    FirstKind,
    /// Of the divisors that the residues determine, one is not a torsion
    /// point of the Jacobian variety.
    NotTorsion(TorsionEvidence),
}

/// Why no multiple of a divisor is principal. If one were, the order would
/// be the one at every place in the list.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TorsionEvidence {
    /// The orders at two places of good reduction differ: `None` for
    /// the second one means that it is not `first.order`.
    DifferentOrders {
        first: OrderModulo,
        second: Place,
        second_order: Option<usize>,
    },
    /// This multiple, the only possible one, is not principal.
    MultipleNotPrincipal { first: OrderModulo },
}

/// Where a curve is reduced: modulo a prime, with integers in place of the
/// letters, if there are any.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Place {
    pub prime: u64,
    pub letters: Vec<u64>,
}

/// The order of a divisor class on the reduced curve.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OrderModulo {
    pub place: Place,
    pub order: usize,
}

/// A bound that was reached or a case that is not supported. Says nothing
/// about the integral.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum IncompleteReason {
    /// The [`Allowance`](crate::Allowance) was used up.
    Work,
    /// The algebraic functions are of too high degree over K(x).
    FieldDegree { needed: usize, limit: usize },
    /// The equations define several curves over the complex numbers, as
    /// `y² = 4 x²` and `y² = 2 x²` do: which one is meant depends on the
    /// branches of the roots.
    CurveNotIrreducible { components: usize },
    /// The residues generate a field of too high degree.
    ResidueFieldDegree { needed: usize, limit: usize },
    /// The algebra whose elements give the residues is too large.
    PoleDimension { needed: usize, limit: usize },
    /// A residue is a large multiple of the basis of the residues.
    ResidueMultiple,
    /// A divisor to be tested has too high degree.
    DivisorDegree { needed: usize, limit: usize },
    /// The order of a divisor on a reduced curve is above the limit.
    TorsionOrder { place: Place, limit: usize },
    /// Too few primes of good reduction below the limit.
    GoodPrimes { limit: u64 },
    /// A proof that no elementary integral exists was not confirmed by the
    /// second one with primes up to the limit.
    Confirmation { limit: u64 },
}

/// Bounds on the work, each reported when it is reached. They are no part
/// of any proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Limits {
    pub field_degree: usize,
    pub residue_field_degree: usize,
    pub pole_dimension: usize,
    /// For one residue divisor times its multiple.
    pub divisor_degree: usize,
    pub torsion_order: usize,
    pub prime: u64,
    /// For the second proof that no elementary integral exists. With 0 only
    /// integrals are found, and nothing is proved.
    pub confirmation_prime: u64,
}

impl Default for Limits {
    fn default() -> Self {
        Limits {
            field_degree: 16,
            residue_field_degree: 24,
            pole_dimension: 96,
            divisor_degree: 1_000,
            torsion_order: 250,
            prime: 1_000,
            confirmation_prime: 2_000,
        }
    }
}
