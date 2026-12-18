//! Translate the wire format into the rational polynomial API. The oracle
//! only proposes cofactors; the client checks the identity in Lean.
use serde_json::Value;
use verin_arithmetic::{ArithmeticError, Integer, ParseIntegerError, Rational};
use verin_execution::{Interrupt, Run};
use verin_polynomials::{
    Monomial, MonomialOrder, MultivariateRationalPolynomial as Poly, PolynomialError,
};

use crate::{FRAME_LIMIT, protocol::Failure};

const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;
const MAX_VARIABLES: usize = 128;
const MAX_HYPOTHESES: usize = 64;
const MAX_COEFFICIENT_BYTES: usize = 4096;
// Sparse division can generate one quotient term per degree (for example
// x^N - 1 by x - 1). Bound that growth independently of the host RSS sampler.
const MAX_GOAL_DEGREE: u64 = 1 << 20;

type Powers = Vec<(usize, u32)>;
type WirePolynomial = Vec<(String, Powers)>;

pub(crate) fn solve(input: &Value, run: &Run) -> Result<Option<Vec<WirePolynomial>>, Failure> {
    run.check()?;
    let variables = unsigned(&input["variables"])?;
    if variables > MAX_VARIABLES as u64 {
        return Err(Failure::new(
            "resource_limit",
            "at most 128 variables are supported",
        ));
    }
    let variables = variables as usize;
    let hypotheses = array(&input["hypotheses"])?;
    if hypotheses.len() > MAX_HYPOTHESES {
        return Err(Failure::new(
            "resource_limit",
            "at most 64 hypotheses are supported",
        ));
    }
    let hypotheses = hypotheses
        .iter()
        .map(|p| decode(p, variables, run))
        .collect::<Result<Vec<_>, _>>()?;
    let goal = decode(&input["goal"], variables, run)?;
    if goal.terms().iter().any(|(monomial, _)| {
        monomial
            .exponents()
            .iter()
            .map(|&e| u64::from(e))
            .sum::<u64>()
            > MAX_GOAL_DEGREE
    }) {
        return Err(Failure::new(
            "resource_limit",
            format!("goal reduction is limited to total degree {MAX_GOAL_DEGREE}"),
        ));
    }
    if goal.is_zero() {
        return Ok(Some(vec![Vec::new(); hypotheses.len()]));
    }
    let basis = Poly::groebner_basis_with_cofactors(&hypotheses, run)?;
    let (quotients, remainder) = goal.reduce(&basis.basis, run)?;
    if !remainder.is_zero() {
        return Ok(None);
    }
    // g_i = sum_j c_ij h_j and goal = sum_i q_i g_i; transpose the
    // composition to return one cofactor per original hypothesis.
    let mut cofactors = vec![Poly::zero(variables, ORDER); hypotheses.len()];
    for (quotient, row) in quotients.iter().zip(basis.cofactors) {
        if !quotient.is_zero() {
            for (cofactor, entry) in cofactors.iter_mut().zip(row) {
                *cofactor = cofactor.add(&quotient.multiply(&entry, run)?, run)?;
            }
        }
    }
    let mut wire_bytes = 0;
    Ok(Some(
        cofactors
            .iter()
            .map(|p| encode(p, &mut wire_bytes, run))
            .collect::<Result<_, _>>()?,
    ))
}

fn array(value: &Value) -> Result<&[Value], Failure> {
    value
        .as_array()
        .map(Vec::as_slice)
        .ok_or_else(|| Failure::invalid("expected an array"))
}

fn unsigned(value: &Value) -> Result<u64, Failure> {
    value
        .as_u64()
        .filter(|&n| n < 1 << 53)
        .ok_or_else(|| Failure::invalid("expected a nonnegative JSON integer below 2^53"))
}

fn decode(value: &Value, variables: usize, run: &Run) -> Result<Poly, Failure> {
    let mut terms = Vec::new();
    let mut previous = None;
    for term in array(value)? {
        run.check()?;
        let [coefficient, powers] = array(term)? else {
            return Err(Failure::invalid("a term must be [coefficient, powers]"));
        };
        let coefficient = rational(coefficient, run)?;
        let mut sparse = Vec::new();
        let mut degree = 0u64;
        let mut dense = vec![0; variables];
        for power in array(powers)? {
            let [index, exponent] = array(power)? else {
                return Err(Failure::invalid("a power must be [index, exponent]"));
            };
            let index = unsigned(index)?;
            if index >= variables as u64 {
                return Err(Failure::invalid("variable index out of range"));
            }
            let index = index as usize;
            let exponent = u32::try_from(unsigned(exponent)?)
                .map_err(|_| Failure::new("resource_limit", "exponent exceeds 2^32 - 1"))?;
            if exponent == 0 || sparse.last().is_some_and(|&(last, _)| last >= index) {
                return Err(Failure::invalid(
                    "powers must have increasing indices and positive exponents",
                ));
            }
            degree += u64::from(exponent);
            if degree > u64::from(u32::MAX) {
                return Err(Failure::new(
                    "resource_limit",
                    "monomial total degree exceeds 2^32 - 1",
                ));
            }
            sparse.push((index, exponent));
            dense[index] = exponent;
        }
        if previous
            .as_ref()
            .is_some_and(|previous| previous >= &sparse)
        {
            return Err(Failure::invalid(
                "terms must be unique and sorted by sparse powers",
            ));
        }
        previous = Some(sparse);
        terms.push((Monomial::new(dense), coefficient));
    }
    Ok(Poly::new(variables, ORDER, terms, run)?)
}

fn rational(value: &Value, run: &Run) -> Result<Rational, Failure> {
    let text = value
        .as_str()
        .ok_or_else(|| Failure::invalid("coefficient must be a rational string"))?;
    if text.len() > MAX_COEFFICIENT_BYTES {
        return Err(Failure::new(
            "resource_limit",
            "coefficient exceeds 4096 bytes",
        ));
    }
    let (numerator, denominator) = text.split_once('/').unwrap_or((text, "1"));
    let parse = |digits| {
        Integer::parse_decimal(digits, run).map_err(|error| match error {
            ParseIntegerError::Interrupted(interrupt) => interrupt.into(),
            ParseIntegerError::Malformed { .. } => {
                Failure::invalid("malformed rational coefficient")
            }
        })
    };
    let value =
        Rational::new(parse(numerator)?, parse(denominator)?, run).map_err(
            |error| match error {
                ArithmeticError::Interrupted(interrupt) => interrupt.into(),
                _ => Failure::invalid("invalid rational coefficient"),
            },
        )?;
    if value.is_zero() || value.to_string() != text {
        return Err(Failure::invalid(
            "coefficient must be nonzero and in canonical form",
        ));
    }
    Ok(value)
}

fn encode(poly: &Poly, wire_bytes: &mut usize, run: &Run) -> Result<WirePolynomial, Failure> {
    let mut terms = Vec::new();
    for (monomial, coefficient) in poly.terms() {
        run.check()?;
        let powers: Powers = monomial
            .exponents()
            .iter()
            .copied()
            .enumerate()
            .filter(|&(_, power)| power > 0)
            .collect();
        let coefficient = coefficient.to_string();
        if coefficient.len() > MAX_COEFFICIENT_BYTES {
            return Err(Failure::new(
                "resource_limit",
                "coefficient exceeds 4096 bytes",
            ));
        }
        // A lower bound on the encoded term sizes, to stop accumulating
        // oversized certificates before building a JSON value. The final
        // frame writer checks exact bytes, including the envelope.
        *wire_bytes += coefficient.len() + 7 + 5 * powers.len();
        if *wire_bytes >= FRAME_LIMIT {
            return Err(Failure::new("resource_limit", "response exceeds 1 MiB"));
        }
        terms.push((coefficient, powers));
    }
    terms.sort_unstable_by(|a, b| a.1.cmp(&b.1));
    Ok(terms)
}

impl From<Interrupt> for Failure {
    fn from(error: Interrupt) -> Self {
        Self::new("resource_limit", error.to_string())
    }
}

impl From<PolynomialError> for Failure {
    fn from(error: PolynomialError) -> Self {
        match error {
            PolynomialError::Interrupted(interrupt) => interrupt.into(),
            PolynomialError::ExponentOverflow => Self::new(
                "resource_limit",
                "an exponent or total degree exceeds 2^32 - 1",
            ),
            _ => Self::new("internal", error.to_string()),
        }
    }
}
