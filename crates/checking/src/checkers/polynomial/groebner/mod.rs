//! The `buchberger_criterion` checker and the `groebner_basis`,
//! `polynomial_reduction`, and `ideal_membership` certificates.
//!
//! A claimed reduced Gröbner basis `G` of the ideal of `F` is confirmed by:
//! the elements are normalized (a positive leading coefficient and a
//! primitive integer polynomial), sorted by decreasing leading monomial, and reduced
//! (no term of one is divisible by another's leading monomial); every
//! S-polynomial of two elements with leading monomials that share a
//! variable reduces to zero (Buchberger's criterion, with his product
//! criterion for the others: then `G` is a Gröbner basis of the ideal it
//! generates); every `f` in `F` reduces to zero (`⟨F⟩ ⊆ ⟨G⟩`). With
//! cofactors, `g = Σ c_j f_j` multiplies back (`⟨G⟩ ⊆ ⟨F⟩`). Even a
//! successful diagnostic remains inconclusive: the Rust term arithmetic,
//! pair traversal and division algorithm have not been extracted.
//!
//! `Verin.Rules.groebnerBasisCertificate` proves the basis implication of
//! these checks, including the skipped pairs; `idealMembershipCertificate`
//! also uses the multiply-back and normality tests from `check_division`.
//!
//! Only claims over the rationals are checked so far (`modulus` 0); claims
//! modulo a prime are `Unsupported`.

pub(crate) mod terms;

use verin_kernel::{
    BuiltinFunction, Certificate, Ctx, Error, EvidenceLevel, Expr, Integer, NodeView, Value,
};

use super::super::Checks;
use super::reading::Atoms;
use super::split;
use super::variable::refuted_exactly;
use terms::{Order, Terms, coprime, remainder, s_polynomial};

/// The checker's name, as the declarations spell it.
pub const BUCHBERGER_CRITERION: &str = "buchberger_criterion";

/// A Gröbner basis: payload `[tuple(polynomials), tuple(variables), order
/// code (0 lexicographic, 1 graded lexicographic, 2 graded reverse
/// lexicographic), modulus (0 for the rationals), tuple(basis)]`,
/// optionally followed by `tuple(tuple(cofactors of basis[i])...)` (version
/// 1).
pub const GROEBNER_BASIS: &str = "groebner_basis";
/// A reduction: payload `[expression, tuple(polynomials), tuple(variables),
/// order code, modulus, remainder, tuple(quotients)]` (version 1).
pub const POLYNOMIAL_REDUCTION: &str = "polynomial_reduction";
/// Ideal membership: payload `[expression, tuple(polynomials),
/// tuple(variables), order code, tuple(basis), tuple(tuple(cofactors)...),
/// remainder, tuple(quotients)]` (version 1).
pub const IDEAL_MEMBERSHIP: &str = "ideal_membership";
pub(crate) const ZERO_DIMENSIONAL: &str = "zero_dimensional";

/// The Gröbner basis operations and certificate kinds.
pub(crate) const CHECKS: Checks = Checks {
    verified: false,
    operations: &[
        (
            "groebner_basis",
            BUCHBERGER_CRITERION,
            Some(check_groebner_basis),
        ),
        (
            "is_in_ideal",
            BUCHBERGER_CRITERION,
            Some(check_through_certificate),
        ),
        (
            "is_zero_dimensional",
            BUCHBERGER_CRITERION,
            Some(check_through_certificate),
        ),
        ("reduce", BUCHBERGER_CRITERION, Some(check_reduce)),
    ],
    certificates: &[
        (
            GROEBNER_BASIS,
            Some(|ctx, c| check_groebner_payload(ctx, &c.payload)),
        ),
        (IDEAL_MEMBERSHIP, Some(check_membership_payload)),
        (ZERO_DIMENSIONAL, Some(check_dimension_payload)),
        (
            POLYNOMIAL_REDUCTION,
            Some(|ctx, c| check_reduction_payload(ctx, &c.payload)),
        ),
    ],
};

/// Polynomials read in given variables.
pub(crate) struct Reader {
    atoms: Atoms,
    /// For each variable, its atom index.
    columns: Vec<usize>,
    order: Order,
}

impl Reader {
    /// `None` when a variable is not an atom or an expression uses an atom
    /// that is not a variable.
    pub(crate) fn new(
        ctx: &Ctx<'_>,
        roots: &[Expr],
        variables: &[Expr],
        order: Order,
    ) -> Result<Option<Reader>, Error> {
        let mut all = roots.to_vec();
        all.extend_from_slice(variables);
        let atoms = Atoms::of(ctx, &all)?;
        let mut columns = Vec::with_capacity(variables.len());
        for &variable in variables {
            let Some(index) = atoms.index_of(variable) else {
                return Ok(None);
            };
            columns.push(index);
        }
        if atoms.list.len() != columns.len() {
            return Ok(None);
        }
        Ok(Some(Reader {
            atoms,
            columns,
            order,
        }))
    }

    pub(crate) fn read(&self, ctx: &Ctx<'_>, e: Expr) -> Result<Option<Terms>, Error> {
        let (value, _) = split(ctx, e)?;
        let Some(polynomial) = self.atoms.polynomial(ctx, value)? else {
            return Ok(None);
        };
        let mut terms = Vec::new();
        for (exponents, coefficient) in polynomial.terms() {
            let row = self.columns.iter().map(|&atom| exponents[atom]).collect();
            terms.push((row, coefficient.clone()));
        }
        Ok(Some(Terms::new(terms, self.order, ctx)?))
    }

    fn read_all(&self, ctx: &Ctx<'_>, items: &[Expr]) -> Result<Option<Vec<Terms>>, Error> {
        let mut result = Vec::with_capacity(items.len());
        for &item in items {
            match self.read(ctx, item)? {
                Some(terms) => result.push(terms),
                None => return Ok(None),
            }
        }
        Ok(Some(result))
    }
}

/// The items of a tuple expression.
fn tuple_items<'w>(ctx: &Ctx<'w>, e: Expr) -> Result<Option<&'w [Expr]>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if function == BuiltinFunction::Tuple.id() => Some(arguments),
        _ => None,
    })
}

fn small_integer(ctx: &Ctx<'_>, e: Expr) -> Result<Option<i64>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Integer(value) => value.to_i64(),
        _ => None,
    })
}

/// Checks `basis` as the reduced Gröbner basis of `inputs`, with optional
/// cofactors. `Err` with `ClaimRefuted` on a failure.
/// `presented`: the claim includes the elements' normalization (a
/// `groebner_basis` claim does; an ideal membership's basis may be scaled
/// freely).
fn check_basis(
    ctx: &Ctx<'_>,
    reader: &Reader,
    inputs: &[Terms],
    basis: &[Terms],
    cofactors: Option<&[Vec<Terms>]>,
    presented: bool,
    claim: &dyn Fn() -> Result<Expr, Error>,
) -> Result<(), Error> {
    let order = reader.order;
    let refute = |what: &str| -> Result<(), Error> { Err(refuted_exactly(claim()?, what)) };
    if basis.iter().any(Terms::is_zero) {
        return refute("a Gröbner basis with a zero element");
    }
    for (i, g) in basis.iter().enumerate() {
        let (lead, value) = g.leading().expect("nonzero");
        if presented && !normalized(g, value, ctx)? {
            return refute("a Gröbner basis element that is not normalized");
        }
        if i > 0 {
            let previous = &basis[i - 1].leading().expect("nonzero").0;
            if order.compare(previous, lead) != std::cmp::Ordering::Greater {
                return refute("a Gröbner basis not sorted by decreasing leading monomial");
            }
        }
        for (j, other) in basis.iter().enumerate() {
            let other_lead = &other.leading().expect("nonzero").0;
            if i != j && g.list.iter().any(|(m, _)| terms::divides(other_lead, m)) {
                return refute("a Gröbner basis that is not reduced");
            }
        }
    }
    for input in inputs {
        match remainder(input, basis, order, ctx)? {
            None => return Ok(()),
            Some(r) if !r.is_zero() => {
                return refute("a Gröbner basis that does not reduce an input to zero");
            }
            Some(_) => {}
        }
    }
    for i in 0..basis.len() {
        for j in i + 1..basis.len() {
            let (a, b) = (&basis[i], &basis[j]);
            if coprime(
                &a.leading().expect("nonzero").0,
                &b.leading().expect("nonzero").0,
            ) {
                continue;
            }
            match remainder(&s_polynomial(a, b, order, ctx)?, basis, order, ctx)? {
                None => return Ok(()),
                Some(r) if !r.is_zero() => {
                    return refute("a basis with an S-polynomial that does not reduce to zero");
                }
                Some(_) => {}
            }
        }
    }
    let Some(cofactors) = cofactors else {
        return Ok(());
    };
    if cofactors.len() != basis.len() {
        return refute("Gröbner basis cofactors of the wrong shape");
    }
    for (g, row) in basis.iter().zip(cofactors) {
        if row.len() != inputs.len() {
            return refute("Gröbner basis cofactors of the wrong shape");
        }
        let mut total = Terms { list: Vec::new() };
        for (cofactor, input) in row.iter().zip(inputs) {
            let product = cofactor.multiply(input, order, ctx)?;
            let mut combined = total.list;
            combined.extend(product.list);
            total = Terms::new(combined, order, ctx)?;
        }
        if &total != g {
            return refute("Gröbner basis cofactors that do not multiply back");
        }
    }
    Ok(())
}

/// A positive leading coefficient and a primitive integer polynomial, as
/// claimed over the rationals (the only claims checked here). A monic
/// polynomial with a fractional coefficient (`x - 1/2`) is not (R5 in
/// docs/design/checker-extraction.md).
fn normalized(
    g: &Terms,
    leading: &super::super::gaussian::Gaussian,
    ctx: &Ctx<'_>,
) -> Result<bool, Error> {
    if !leading.imaginary.is_zero() || leading.real.signum() <= 0 {
        return Ok(false);
    }
    let mut content = Integer::ZERO;
    for (_, c) in &g.list {
        ctx.check()?;
        if !c.imaginary.is_zero() || !c.real.is_integer() {
            return Ok(false);
        }
        content = content.gcd(c.real.numerator(), ctx.run())?;
    }
    Ok(content == Integer::ONE)
}

/// The parts of a `groebner_basis` payload.
struct BasisClaim<'w> {
    polynomials: &'w [Expr],
    variables: &'w [Expr],
    order: Order,
    modulus: i64,
    basis: &'w [Expr],
    cofactors: Option<&'w [Expr]>,
}

fn basis_claim<'w>(ctx: &Ctx<'w>, payload: &[Expr]) -> Result<Option<BasisClaim<'w>>, Error> {
    let (polynomials, variables, code, modulus, basis, cofactors) = match *payload {
        [p, v, c, m, b] => (p, v, c, m, b, None),
        [p, v, c, m, b, f] => (p, v, c, m, b, Some(f)),
        _ => return Ok(None),
    };
    let (Some(polynomials), Some(variables), Some(basis)) = (
        tuple_items(ctx, polynomials)?,
        tuple_items(ctx, variables)?,
        tuple_items(ctx, basis)?,
    ) else {
        return Ok(None);
    };
    let (Some(order), Some(modulus)) = (
        small_integer(ctx, code)?.and_then(Order::from_code),
        small_integer(ctx, modulus)?,
    ) else {
        return Ok(None);
    };
    let cofactors = match cofactors {
        Some(e) => match tuple_items(ctx, e)? {
            Some(items) => Some(items),
            None => return Ok(None),
        },
        None => None,
    };
    Ok(Some(BasisClaim {
        polynomials,
        variables,
        order,
        modulus,
        basis,
        cofactors,
    }))
}

/// Reads and checks a basis claim.
fn decide_basis(
    ctx: &Ctx<'_>,
    claim: &BasisClaim<'_>,
    presented: bool,
    describe: &dyn Fn() -> Result<Expr, Error>,
) -> Result<Option<(Reader, Vec<Terms>)>, Error> {
    if claim.modulus != 0 {
        return Ok(None);
    }
    let mut roots = claim.polynomials.to_vec();
    roots.extend_from_slice(claim.basis);
    let mut rows = Vec::new();
    if let Some(cofactors) = claim.cofactors {
        for &row in cofactors {
            let Some(items) = tuple_items(ctx, row)? else {
                return Ok(None);
            };
            roots.extend_from_slice(items);
            rows.push(items);
        }
    }
    let Some(reader) = Reader::new(ctx, &roots, claim.variables, claim.order)? else {
        return Ok(None);
    };
    let (Some(inputs), Some(basis)) = (
        reader.read_all(ctx, claim.polynomials)?,
        reader.read_all(ctx, claim.basis)?,
    ) else {
        return Ok(None);
    };
    let mut cofactors = Vec::with_capacity(rows.len());
    for items in rows {
        match reader.read_all(ctx, items)? {
            Some(row) => cofactors.push(row),
            None => return Ok(None),
        }
    }
    let cofactors = claim.cofactors.map(|_| cofactors.as_slice());
    check_basis(
        ctx, &reader, &inputs, &basis, cofactors, presented, describe,
    )?;
    Ok(Some((reader, basis)))
}

pub(crate) fn check_groebner_payload(
    ctx: &Ctx<'_>,
    payload: &[Expr],
) -> Result<EvidenceLevel, Error> {
    let Some(claim) = basis_claim(ctx, payload)? else {
        return Ok(EvidenceLevel::Failed);
    };
    let describe = || ctx.construct_builtin(BuiltinFunction::Tuple, payload);
    Ok(match decide_basis(ctx, &claim, true, &describe)? {
        Some(_) => EvidenceLevel::Inconclusive,
        None => EvidenceLevel::Unsupported,
    })
}

/// `groebner_basis(polynomials, variables, order, modulus) = basis`
/// without cofactors: at best `Inconclusive` (see the module notes).
pub(crate) fn check_groebner_basis(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    let (
        [
            Value::List(polynomials),
            Value::List(variables),
            Value::Text(order),
            modulus,
        ],
        Value::List(basis),
    ) = (inputs, output)
    else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let code = match order.as_str() {
        "lexicographic" => 0,
        "graded_lexicographic" => 1,
        "graded_reverse_lexicographic" => 2,
        _ => return Ok(EvidenceLevel::Unsupported),
    };
    let modulus = match modulus {
        Value::Nothing => Integer::ZERO,
        Value::Integer(m) => m.clone(),
        _ => return Ok(EvidenceLevel::Unsupported),
    };
    let tuple = |values: &[Value]| -> Result<Option<Expr>, Error> {
        let mut items = Vec::with_capacity(values.len());
        for value in values {
            let Value::Expr(e) = value else {
                return Ok(None);
            };
            items.push(*e);
        }
        Ok(Some(ctx.construct_builtin(BuiltinFunction::Tuple, &items)?))
    };
    let (Some(polynomials), Some(variables), Some(basis)) =
        (tuple(polynomials)?, tuple(variables)?, tuple(basis)?)
    else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let payload = [
        polynomials,
        variables,
        ctx.integer(Integer::from_i64(code))?,
        ctx.integer(modulus)?,
        basis,
    ];
    check_groebner_payload(ctx, &payload)
}

/// A `polynomial_reduction` payload: `expression - Σ quotients[i]
/// polynomials[i] = remainder`, and no term of the remainder is divisible
/// by a leading monomial of the polynomials.
pub(crate) fn check_reduction_payload(
    ctx: &Ctx<'_>,
    payload: &[Expr],
) -> Result<EvidenceLevel, Error> {
    let &[
        expression,
        polynomials,
        variables,
        code,
        modulus,
        result,
        quotients,
    ] = payload
    else {
        return Ok(EvidenceLevel::Failed);
    };
    let (Some(polynomials), Some(variables), Some(quotients)) = (
        tuple_items(ctx, polynomials)?,
        tuple_items(ctx, variables)?,
        tuple_items(ctx, quotients)?,
    ) else {
        return Ok(EvidenceLevel::Failed);
    };
    let (Some(order), Some(0)) = (
        small_integer(ctx, code)?.and_then(Order::from_code),
        small_integer(ctx, modulus)?,
    ) else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let describe = || ctx.construct_builtin(BuiltinFunction::Tuple, payload);
    let mut roots = vec![expression, result];
    roots.extend_from_slice(polynomials);
    roots.extend_from_slice(quotients);
    let Some(reader) = Reader::new(ctx, &roots, variables, order)? else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let (Some(f), Some(r), Some(divisors), Some(quotients)) = (
        reader.read(ctx, expression)?,
        reader.read(ctx, result)?,
        reader.read_all(ctx, polynomials)?,
        reader.read_all(ctx, quotients)?,
    ) else {
        return Ok(EvidenceLevel::Unsupported);
    };
    check_division(ctx, order, &f, &divisors, &quotients, &r, &describe)?;
    Ok(EvidenceLevel::Inconclusive)
}

/// `f = Σ quotients[i] divisors[i] + r` with `r` reduced.
fn check_division(
    ctx: &Ctx<'_>,
    order: Order,
    f: &Terms,
    divisors: &[Terms],
    quotients: &[Terms],
    r: &Terms,
    describe: &dyn Fn() -> Result<Expr, Error>,
) -> Result<(), Error> {
    if quotients.len() != divisors.len() || divisors.iter().any(Terms::is_zero) {
        return Err(refuted_exactly(
            describe()?,
            "a division of the wrong shape",
        ));
    }
    let mut total = r.list.clone();
    for (quotient, divisor) in quotients.iter().zip(divisors) {
        total.extend(quotient.multiply(divisor, order, ctx)?.list);
    }
    if &Terms::new(total, order, ctx)? != f {
        return Err(refuted_exactly(
            describe()?,
            "a division that does not multiply back",
        ));
    }
    for (monomial, _) in &r.list {
        if divisors
            .iter()
            .any(|d| terms::divides(&d.leading().expect("nonzero").0, monomial))
        {
            return Err(refuted_exactly(
                describe()?,
                "a remainder that is not reduced",
            ));
        }
    }
    Ok(())
}

/// An `ideal_membership` payload: the basis is a reduced Gröbner basis of
/// the polynomials (with cofactors) and the expression divides by it with
/// the given remainder; membership is the remainder being zero.
fn check_membership_payload(
    ctx: &Ctx<'_>,
    certificate: &Certificate,
) -> Result<EvidenceLevel, Error> {
    let payload = &certificate.payload;
    let &[
        expression,
        polynomials,
        variables,
        code,
        basis,
        cofactors,
        result,
        quotients,
    ] = payload.as_slice()
    else {
        return Ok(EvidenceLevel::Failed);
    };
    let zero = ctx.integer(Integer::ZERO)?;
    let Some(claim) = basis_claim(ctx, &[polynomials, variables, code, zero, basis, cofactors])?
    else {
        return Ok(EvidenceLevel::Failed);
    };
    let describe = || ctx.construct_builtin(BuiltinFunction::Tuple, payload);
    let Some((reader, basis)) = decide_basis(ctx, &claim, false, &describe)? else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let Some(items) = tuple_items(ctx, quotients)? else {
        return Ok(EvidenceLevel::Failed);
    };
    let (Some(f), Some(r), Some(quotients)) = (
        reader.read(ctx, expression)?,
        reader.read(ctx, result)?,
        reader.read_all(ctx, items)?,
    ) else {
        return Ok(EvidenceLevel::Unsupported);
    };
    check_division(ctx, reader.order, &f, &basis, &quotients, &r, &describe)?;
    check_boolean_claim(
        ctx,
        certificate,
        &[expression, polynomials, variables, result],
        r.is_zero(),
        "ideal membership",
    )
}

fn check_dimension_payload(
    ctx: &Ctx<'_>,
    certificate: &Certificate,
) -> Result<EvidenceLevel, Error> {
    let payload = &certificate.payload;
    let Some(claim) = basis_claim(ctx, payload)? else {
        return Ok(EvidenceLevel::Failed);
    };
    let Some((reader, basis)) = decide_basis(ctx, &claim, true, &|| Ok(certificate.claim))? else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let mut covered = vec![false; reader.columns.len()];
    let mut proper = !basis.is_empty();
    for polynomial in &basis {
        let Some((monomial, _)) = polynomial.leading() else {
            return Ok(EvidenceLevel::Failed);
        };
        let mut support = monomial.iter().enumerate().filter(|&(_, &exp)| exp != 0);
        match (support.next(), support.next()) {
            (None, _) => proper = false,
            (Some((index, _)), None) => covered[index] = true,
            _ => {}
        }
    }
    let actual = proper && covered.into_iter().all(|c| c);
    check_boolean_claim(
        ctx,
        certificate,
        &payload[..2],
        actual,
        "zero-dimensionality",
    )
}

fn check_boolean_claim(
    ctx: &Ctx<'_>,
    certificate: &Certificate,
    fields: &[Expr],
    actual: bool,
    what: &str,
) -> Result<EvidenceLevel, Error> {
    let Some(items) = tuple_items(ctx, certificate.claim)? else {
        return Ok(EvidenceLevel::Failed);
    };
    let Some((&answer, prefix)) = items.split_last() else {
        return Ok(EvidenceLevel::Failed);
    };
    if prefix != fields {
        return Ok(EvidenceLevel::Failed);
    }
    let expected = if actual {
        BuiltinFunction::True
    } else {
        BuiltinFunction::False
    };
    let opposite = if actual {
        BuiltinFunction::False
    } else {
        BuiltinFunction::True
    };
    match ctx.view(answer)? {
        NodeView::Call {
            function,
            arguments: &[],
        } if function == expected.id() => Ok(EvidenceLevel::Inconclusive),
        NodeView::Call {
            function,
            arguments: &[],
        } if function == opposite.id() => Err(refuted_exactly(certificate.claim, what)),
        _ => Ok(EvidenceLevel::Failed),
    }
}

/// The expressions of a list value.
fn list_expressions(value: &Value) -> Option<Vec<Expr>> {
    let Value::List(items) = value else {
        return None;
    };
    items
        .iter()
        .map(|item| match item {
            Value::Expr(e) => Some(*e),
            _ => None,
        })
        .collect()
}

/// `reduce(expression, polynomials, variables, order, modulus) = result`:
/// the division algorithm (terms in decreasing order, each by the first
/// divisor whose leading monomial divides it) is deterministic, so the
/// checker divides again with its own arithmetic and compares.
pub(crate) fn check_reduce(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    let (
        [
            Value::Expr(expression),
            polynomials,
            variables,
            Value::Text(order),
            Value::Nothing,
        ],
        Value::Expr(result),
    ) = (inputs, output)
    else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let order = match order.as_str() {
        "lexicographic" => Order::Lexicographic,
        "graded_lexicographic" => Order::GradedLexicographic,
        "graded_reverse_lexicographic" => Order::GradedReverseLexicographic,
        _ => return Ok(EvidenceLevel::Unsupported),
    };
    let (Some(polynomials), Some(variables)) =
        (list_expressions(polynomials), list_expressions(variables))
    else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let mut roots = vec![*expression, *result];
    roots.extend_from_slice(&polynomials);
    let Some(reader) = Reader::new(ctx, &roots, &variables, order)? else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let (Some(f), Some(r), Some(divisors)) = (
        reader.read(ctx, *expression)?,
        reader.read(ctx, *result)?,
        reader.read_all(ctx, &polynomials)?,
    ) else {
        return Ok(EvidenceLevel::Unsupported);
    };
    if divisors.iter().any(Terms::is_zero) {
        return Ok(EvidenceLevel::Unsupported);
    }
    match remainder(&f, &divisors, order, ctx)? {
        None => Ok(EvidenceLevel::Inconclusive),
        Some(expected) if expected == r => Ok(EvidenceLevel::Inconclusive),
        Some(_) => {
            let tuple = |items: &[Expr]| ctx.construct_builtin(BuiltinFunction::Tuple, items);
            let claim = tuple(&[
                *expression,
                tuple(&polynomials)?,
                tuple(&variables)?,
                *result,
            ])?;
            Err(refuted_exactly(claim, "a remainder"))
        }
    }
}

/// `is_in_ideal` and `is_zero_dimensional` rest on a Gröbner basis the
/// result does not carry: only their recorded certificates check.
pub(crate) fn check_through_certificate(
    _: &Ctx<'_>,
    _: &[Value],
    _: &Value,
) -> Result<EvidenceLevel, Error> {
    Ok(EvidenceLevel::Inconclusive)
}
