//! Exact checkers for the algebra operations: polynomial and
//! rational-function identities, decided over the rationals with the
//! non-arithmetic parts as independent atoms.
//!
//! An identity between the two readings holds after substituting any
//! values for the atoms, so it is `CedarProved`. Definedness is proved
//! too: both sides must be undefined at the same places, which holds when
//! each polynomial that must stay nonzero on one side divides a power of
//! the product of the other side's (Hilbert's Nullstellensatz for
//! principal ideals). When a reading falls outside what this reference
//! decides (too large, a new atom, a guard that is not `a ≠ b`, or atoms
//! related to each other such as `√x` and `x`), the checker samples exact
//! points instead (`NumericallyChecked`, or `ClaimRefuted`).

pub(crate) mod arithmetic;
mod content;
mod coprime;
mod degree;
pub(super) mod euler;
mod factored;
mod gcd;
pub(crate) mod groebner;
mod nonzero;
pub(crate) mod reading;
mod remainder;
mod resultant;
mod subresultants;
mod sylvester;
mod variable;

use cedar_kernel::{BuiltinFunction, Ctx, Error, EvidenceLevel, Expr, NodeView, Value};

use super::evaluate::Evaluation;
use super::sampling::{Verdict, check_at_points};
use crate::certificate::claim;
use arithmetic::Polynomial;
use reading::{Atoms, Reading};

pub(crate) use degree::{check_degree, check_degree_payload};
pub(crate) use gcd::{check_gcd, check_gcd_payload};
pub(crate) use remainder::{check_pseudo_division_payload, check_pseudo_remainder};
pub(crate) use resultant::{
    check_discriminant, check_discriminant_payload, check_resultant, check_resultant_payload,
};
pub(crate) use subresultants::{check_subresultant_payload, check_subresultants};
pub(crate) use variable::refuted_exactly;

use super::{Checks, DEGREE_COUNT, POLYNOMIAL_IDENTITY, SYLVESTER_DETERMINANTS};
use crate::certificate::{
    DEGREE, DISCRIMINANT, EXPANSION, FACTORIZATION, GCD_COFACTORS, PSEUDO_DIVISION, RESULTANT,
    SUBRESULTANT_SEQUENCE,
};

/// The extracted order check; the adapter attests actual coefficient nonvanishing.
pub(crate) const DEGREE_CHECKS: Checks = Checks {
    verified: true,
    operations: &[("degree", DEGREE_COUNT, Some(check_degree))],
    certificates: &[(DEGREE, Some(|ctx, c| check_degree_payload(ctx, &c.payload)))],
};

/// The algebra's remaining operations and certificate kinds (Gröbner bases apart).
pub(crate) const CHECKS: Checks = Checks {
    verified: false,
    operations: &[
        ("cancel", POLYNOMIAL_IDENTITY, Some(check_cancel)),
        (
            "discriminant",
            SYLVESTER_DETERMINANTS,
            Some(check_discriminant),
        ),
        ("expand", POLYNOMIAL_IDENTITY, Some(check_expand)),
        ("factor", POLYNOMIAL_IDENTITY, Some(check_factor)),
        ("gcd", GCD_COFACTORS, Some(check_gcd)),
        (
            "pseudo_remainder",
            PSEUDO_DIVISION,
            Some(check_pseudo_remainder),
        ),
        ("resultant", SYLVESTER_DETERMINANTS, Some(check_resultant)),
        (
            "subresultants",
            SYLVESTER_DETERMINANTS,
            Some(check_subresultants),
        ),
        ("together", POLYNOMIAL_IDENTITY, Some(check_together)),
    ],
    certificates: &[
        (
            DISCRIMINANT,
            Some(|ctx, c| check_discriminant_payload(ctx, &c.payload)),
        ),
        (EXPANSION, Some(check_identity_certificate)),
        (FACTORIZATION, Some(check_factorization_certificate)),
        (
            GCD_COFACTORS,
            Some(|ctx, c| check_gcd_payload(ctx, &c.payload)),
        ),
        (
            PSEUDO_DIVISION,
            Some(|ctx, c| check_pseudo_division_payload(ctx, &c.payload)),
        ),
        (
            RESULTANT,
            Some(|ctx, c| check_resultant_payload(ctx, &c.payload)),
        ),
        (
            SUBRESULTANT_SEQUENCE,
            Some(|ctx, c| check_subresultant_payload(ctx, &c.payload)),
        ),
    ],
};

/// `expansion` and `factorization`: payload `[input, result]`, checked as
/// an identity with equal domains.
fn check_identity_certificate(
    ctx: &Ctx<'_>,
    certificate: &cedar_kernel::Certificate,
) -> Result<EvidenceLevel, Error> {
    let &[input, result] = certificate.payload.as_slice() else {
        return Ok(EvidenceLevel::Failed);
    };
    identity(ctx, input, result, || Ok(certificate.claim))
}

/// `factorization`: payload `[input, result]`, an identity whose result is
/// also factored as claimed (R3 in docs/design/checker-extraction.md).
fn check_factorization_certificate(
    ctx: &Ctx<'_>,
    certificate: &cedar_kernel::Certificate,
) -> Result<EvidenceLevel, Error> {
    let level = check_identity_certificate(ctx, certificate)?;
    let &[_, result] = certificate.payload.as_slice() else {
        return Ok(level);
    };
    structure(level, || factored::factored(ctx, result))
}

/// An exactly proved identity whose further structure (`shown`) is not
/// shown is only `Inconclusive`: the full claim is not proved.
fn structure(
    level: EvidenceLevel,
    shown: impl FnOnce() -> Result<bool, Error>,
) -> Result<EvidenceLevel, Error> {
    Ok(match level {
        EvidenceLevel::CedarProved if !shown()? => EvidenceLevel::Inconclusive,
        level => level,
    })
}

/// The claim of a call with several inputs, as the algebra's certificates
/// state it: `tuple(inputs..., output)`, lists as tuples.
pub(crate) fn tuple_claim(ctx: &Ctx<'_>, inputs: &[Value], output: &Value) -> Result<Expr, Error> {
    let mut items = Vec::with_capacity(inputs.len() + 1);
    for value in inputs.iter().chain([output]) {
        items.push(value_expression(ctx, value)?);
    }
    ctx.construct_builtin(BuiltinFunction::Tuple, &items)
}

fn value_expression(ctx: &Ctx<'_>, value: &Value) -> Result<Expr, Error> {
    match value {
        Value::Expr(e) => Ok(*e),
        Value::Integer(n) => ctx.integer(n.clone()),
        Value::List(items) => {
            let mut parts = Vec::with_capacity(items.len());
            for item in items {
                parts.push(value_expression(ctx, item)?);
            }
            ctx.construct_builtin(BuiltinFunction::Tuple, &parts)
        }
        _ => Err(Error::new(
            cedar_kernel::ErrorKind::InvalidArgument {
                parameter: "value".into(),
            },
            "a claim can only state expressions, integers, and lists of them",
        )),
    }
}

/// `expand(e) = result`: equal wherever `e` is defined, undefined where it is.
pub(crate) fn check_expand(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    check_one("expand", ctx, inputs, output)
}

/// `factor(e) = result`: the product multiplies back to `e`, and its
/// factors are primitive, irreducible in one symbol and square-free
/// otherwise (R3).
pub(crate) fn check_factor(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    let level = check_one("factor", ctx, inputs, output)?;
    let Value::Expr(result) = output else {
        return Ok(level);
    };
    structure(level, || factored::factored(ctx, *result))
}

/// `cancel(e) = result`: equal, with every cancelled zero kept as a guard,
/// and in lowest terms (R3).
pub(crate) fn check_cancel(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    let level = check_one("cancel", ctx, inputs, output)?;
    let Value::Expr(result) = output else {
        return Ok(level);
    };
    structure(level, || factored::lowest_terms(ctx, *result))
}

/// `together(e) = result`.
pub(crate) fn check_together(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    check_one("together", ctx, inputs, output)
}

fn check_one(
    operation: &str,
    ctx: &Ctx<'_>,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    let ([Value::Expr(input)], Value::Expr(result)) = (inputs, output) else {
        return Ok(EvidenceLevel::Unsupported);
    };
    identity(ctx, *input, *result, || {
        claim(ctx, operation, inputs, output)
    })
}

/// Checks `input = result` with equal domains: exactly where possible,
/// otherwise at sample points.
pub(crate) fn identity(
    ctx: &Ctx<'_>,
    input: Expr,
    result: Expr,
    claim: impl FnOnce() -> Result<Expr, Error>,
) -> Result<EvidenceLevel, Error> {
    if input == result {
        return Ok(EvidenceLevel::CedarProved);
    }
    if exact_identity(ctx, input, result)? {
        return Ok(EvidenceLevel::CedarProved);
    }
    if !crate::scalars::finite_symbols(ctx, &[input, result])? {
        return Ok(EvidenceLevel::Unsupported);
    }
    let roots = [input, result];
    let outcome = check_at_points(ctx, &roots, |evaluator| {
        Ok(match (evaluator.value(input)?, evaluator.value(result)?) {
            (Evaluation::Value(a), Evaluation::Value(b)) if a == b => Verdict::Holds,
            (Evaluation::Value(_), Evaluation::Value(_)) => Verdict::Fails,
            (Evaluation::Value(_), Evaluation::Undefined) => Verdict::Fails,
            (Evaluation::Undefined, Evaluation::Value(_)) => Verdict::Fails,
            _ => Verdict::Skip,
        })
    })?;
    super::finish(ctx, outcome, &roots, claim, "an algebraic identity")
}

/// Whether `a` and `b` read as the same rational function of the same
/// atoms (cross products equal); domains are not compared. `false` means
/// "not decided here", never "different".
pub(crate) fn same_rational_function(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Result<bool, Error> {
    let atoms = Atoms::of(ctx, &[a, b])?;
    if !crate::scalars::finite_symbols(ctx, &atoms.list)? {
        return Ok(false);
    }
    let (Some(left), Some(right)) = (atoms.read(ctx, a)?, atoms.read(ctx, b)?) else {
        return Ok(false);
    };
    if !valid_denominators(ctx, &atoms, &left)? || !valid_denominators(ctx, &atoms, &right)? {
        return Ok(false);
    }
    let (Some(cross_left), Some(cross_right)) = (
        left.numerator.multiply(&right.denominator, ctx)?,
        right.numerator.multiply(&left.denominator, ctx)?,
    ) else {
        return Ok(false);
    };
    if cross_left == cross_right {
        return Ok(true);
    }
    let difference = cross_left.add(&cross_right.negate(), ctx)?;
    Ok(reduce_relations(ctx, &atoms, difference)?.is_zero())
}

fn valid_denominators(ctx: &Ctx<'_>, atoms: &Atoms, reading: &Reading) -> Result<bool, Error> {
    for obstruction in std::iter::once(&reading.denominator).chain(&reading.nonzero) {
        if obstruction.is_zero()
            || (!obstruction.is_constant()
                && reduce_relations(ctx, atoms, obstruction.clone())?.is_zero())
        {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Reject an empty domain detectable from a rational reading, including
/// nonzero guards and poles that may disappear under differentiation.
pub(crate) fn avoids_identically_zero_poles(
    ctx: &Ctx<'_>,
    expression: Expr,
) -> Result<bool, Error> {
    let (value, guards) = split(ctx, expression)?;
    let atoms = Atoms::of(ctx, &[value])?;
    let Some(reading) = atoms.read(ctx, value)? else {
        return Ok(false);
    };
    if !valid_denominators(ctx, &atoms, &reading)? {
        return Ok(false);
    }
    for guard in guards {
        if let Some((a, b)) = not_equal(ctx, guard)?
            && same_rational_function(ctx, a, b)?
        {
            return Ok(false);
        }
    }
    Ok(true)
}

fn reduce_relations(
    ctx: &Ctx<'_>,
    atoms: &Atoms,
    mut difference: Polynomial,
) -> Result<Polynomial, Error> {
    // Rioboo can introduce constant radicals. They are not independent
    // atoms: for r = a^(1/d), r^d = a even on the principal cut. Reduce
    // the cross difference, without making any branch choice for r.
    for (index, &atom) in atoms.list.iter().enumerate() {
        let NodeView::Call {
            function,
            arguments: &[base, power],
        } = ctx.view(atom)?
        else {
            continue;
        };
        if function != BuiltinFunction::Power.id() {
            continue;
        }
        let NodeView::Rational(q) = ctx.view(power)? else {
            continue;
        };
        if q.numerator() != &cedar_kernel::Integer::ONE {
            continue;
        }
        let Some(d) = q
            .denominator()
            .to_i64()
            .and_then(|n| usize::try_from(n).ok())
        else {
            continue;
        };
        let Some(degree) = difference.degree_in(index) else {
            break;
        };
        if degree < d || degree > 4096 {
            continue;
        }
        let a = super::gaussian::Gaussian::real(match ctx.view(base)? {
            NodeView::Integer(v) => cedar_kernel::Rational::from_integer(v.clone()),
            NodeView::Rational(v) => v.clone(),
            _ => continue,
        });
        let coefficients = difference.coefficients_in(index);
        if let Some(reduced) = crate::core::radical::reduce(
            &arithmetic::ReadingPolynomials(atoms.list.len()),
            &coefficients,
            index,
            // The degree checks above bound d by 4096. Reduced rational
            // denominators are strictly positive.
            d as u32,
            &a,
            ctx.run(),
        )? {
            difference = reduced;
        }
    }
    // Antiderivative replay: reduce paired waves by C² = 1 ± S².
    // There is no square-root or sign choice, even on a complex path.
    for (i, &atom) in atoms.list.iter().enumerate() {
        let NodeView::Call {
            function,
            arguments: &[u],
        } = ctx.view(atom)?
        else {
            continue;
        };
        let circular = function == BuiltinFunction::Cos.id();
        if !circular && Some(function) != ctx.registry().function("cosh") {
            continue;
        }
        let Some(degree @ 2..=256) = difference.degree_in(i) else {
            continue;
        };
        let Some(sine) = ctx
            .registry()
            .function(if circular { "sin" } else { "sinh" })
        else {
            continue;
        };
        let s = ctx.construct(sine, &[u])?;
        let Some(j) = atoms.list.iter().position(|&v| v == s) else {
            continue;
        };
        let mut c = difference.coefficients_in(i);
        for n in (2..=degree).rev() {
            let square = c[n].shift(j, 2);
            let signed = if circular { square.negate() } else { square };
            c[n - 2] = c[n - 2].add(&c[n], ctx)?.add(&signed, ctx)?;
        }
        difference = c[0].add(&c[1].shift(i, 1), ctx)?;
    }
    Ok(difference)
}

/// Whether the identity and equal domains are proved exactly. `false`
/// means "not decided here", never "refuted".
pub(crate) fn exact_identity(ctx: &Ctx<'_>, input: Expr, result: Expr) -> Result<bool, Error> {
    let (input_value, input_guards) = split(ctx, input)?;
    let (result_value, result_guards) = split(ctx, result)?;
    let input_atoms = Atoms::of(ctx, &[input_value])?;
    let result_atoms = Atoms::of(ctx, &[result_value])?;
    let same_atoms = input_atoms.list.len() == result_atoms.list.len()
        && result_atoms
            .list
            .iter()
            .all(|atom| input_atoms.list.contains(atom));
    if !same_atoms
        || !crate::scalars::finite_symbols(ctx, &input_atoms.list)?
        || !crate::scalars::finite_symbols(ctx, &input_guards)?
        || !crate::scalars::finite_symbols(ctx, &result_guards)?
    {
        return Ok(false);
    }
    let mut guard_roots: Vec<Expr> = vec![input_value];
    let mut unshared_roots: Vec<Expr> = vec![input_value];
    for (&guard, other) in input_guards
        .iter()
        .map(|g| (g, &result_guards))
        .chain(result_guards.iter().map(|g| (g, &input_guards)))
    {
        if let Some((left, right)) = not_equal(ctx, guard)? {
            guard_roots.extend([left, right]);
            if !other.contains(&guard) {
                unshared_roots.extend([left, right]);
            }
        }
    }
    // An atom only in one side's guard (`log(y)` in
    // `x*(log(y)+1) - x*log(y) != 0`) can cancel out of the guard's
    // reading, and its own domain would go uncompared (B2 in
    // docs/design/checker-extraction.md): not decided here.
    if Atoms::of(ctx, &unshared_roots)?.list.len() != input_atoms.list.len() {
        return Ok(false);
    }
    let atoms = Atoms::of(ctx, &guard_roots)?;
    let (Some(left), Some(right)) = (
        atoms.read(ctx, input_value)?,
        atoms.read(ctx, result_value)?,
    ) else {
        return Ok(false);
    };
    let (Some(cross_left), Some(cross_right)) = (
        left.numerator.multiply(&right.denominator, ctx)?,
        right.numerator.multiply(&left.denominator, ctx)?,
    ) else {
        return Ok(false);
    };
    if cross_left != cross_right {
        return Ok(false);
    }
    let Some(left_zeros) = zeros(ctx, &atoms, &left, &input_guards, &result_guards)? else {
        return Ok(false);
    };
    let Some(right_zeros) = zeros(ctx, &atoms, &right, &result_guards, &input_guards)? else {
        return Ok(false);
    };
    Ok(vanish_together(ctx, &left_zeros, &right_zeros)?
        && vanish_together(ctx, &right_zeros, &left_zeros)?)
}

fn split(ctx: &Ctx<'_>, e: Expr) -> Result<(Expr, Vec<Expr>), Error> {
    Ok(match ctx.view(e)? {
        NodeView::Guarded { value, conditions } => (value, conditions.to_vec()),
        _ => (e, Vec::new()),
    })
}

fn not_equal(ctx: &Ctx<'_>, condition: Expr) -> Result<Option<(Expr, Expr)>, Error> {
    Ok(match ctx.view(condition)? {
        NodeView::Call {
            function,
            arguments: &[left, right],
        } if function == BuiltinFunction::NotEqual.id() => Some((left, right)),
        _ => None,
    })
}

/// The polynomials whose zeros make one side undefined: its denominator,
/// the denominators it inverted, and each of its own guards `a ≠ b` the
/// other side lacks (as `a - b`). `None` for a guard of another form.
fn zeros(
    ctx: &Ctx<'_>,
    atoms: &Atoms,
    reading: &Reading,
    own_guards: &[Expr],
    other_guards: &[Expr],
) -> Result<Option<Vec<Polynomial>>, Error> {
    let mut list = vec![reading.denominator.clone()];
    list.extend(reading.nonzero.iter().cloned());
    for &guard in own_guards {
        if other_guards.contains(&guard) {
            continue;
        }
        let Some((left, right)) = not_equal(ctx, guard)? else {
            return Ok(None);
        };
        let (Some(a), Some(b)) = (atoms.read(ctx, left)?, atoms.read(ctx, right)?) else {
            return Ok(None);
        };
        let (Some(x), Some(y)) = (
            a.numerator.multiply(&b.denominator, ctx)?,
            b.numerator.multiply(&a.denominator, ctx)?,
        ) else {
            return Ok(None);
        };
        list.push(x.add(&y.negate(), ctx)?);
        list.push(a.denominator);
        list.push(b.denominator);
        list.extend(a.nonzero);
        list.extend(b.nonzero);
    }
    // A zero obligation (a guard `a ≠ b` with `a - b` identically zero)
    // makes the side undefined everywhere; dropping it as a constant
    // would lose that (B1 in docs/design/checker-extraction.md).
    if list.iter().any(Polynomial::is_zero) {
        return Ok(None);
    }
    Ok(Some(
        list.into_iter().filter(|p| !p.is_constant()).collect(),
    ))
}

/// Whether every zero of each polynomial in `these` is a zero of the
/// product of `those`: each divides a power of the product.
fn vanish_together(
    ctx: &Ctx<'_>,
    these: &[Polynomial],
    those: &[Polynomial],
) -> Result<bool, Error> {
    if these.is_empty() {
        return Ok(true);
    }
    let Some((first, rest)) = those.split_first() else {
        return Ok(false);
    };
    let mut product = first.clone();
    for polynomial in rest {
        let Some(next) = product.multiply(polynomial, ctx)? else {
            return Ok(false);
        };
        product = next;
    }
    for polynomial in these {
        let Some(power) = product.power(polynomial.total_degree(), ctx)? else {
            return Ok(false);
        };
        if polynomial.divides(&power, ctx)? != Some(true) {
            return Ok(false);
        }
    }
    Ok(true)
}
