//! Exact monomial reading for a unit conversion. The adapter supplies
//! catalogue scales, axis numbers, and scalar facts; no expression is built.

use cedar_arithmetic::{ArithmeticError, Rational};
use cedar_execution::Run;

use super::gaussian::{Gaussian, PowerResult};

pub struct Node {
    pub kind: MonomialKind,
    pub nonnegative: bool,
    pub nonzero: bool,
}

pub enum MonomialKind {
    Number(Rational),
    Atom(usize),
    Product(usize, usize),
    Power(usize, Rational),
}

struct Monomial {
    coefficient: Rational,
    exponents: Vec<Rational>,
}

fn whole(q: &Rational) -> Option<i64> {
    if q.is_integer() {
        q.numerator().to_i64()
    } else {
        None
    }
}

fn scale(
    base: &Rational,
    p: &Rational,
    acc: &mut Monomial,
    run: &Run,
) -> Result<bool, ArithmeticError> {
    let Some(e) = whole(p) else { return Ok(false) };
    let factor = if e == 1 {
        base.clone()
    } else {
        let value = Gaussian {
            real: base.clone(),
            imaginary: Rational::ZERO,
        };
        let PowerResult::Value(value) = value.integer_power(e, run)? else {
            return Ok(false);
        };
        value.real
    };
    acc.coefficient = acc.coefficient.multiply(&factor, run)?;
    Ok(true)
}

fn raise_axis(
    acc: &mut Monomial,
    i: usize,
    p: &Rational,
    run: &Run,
) -> Result<(), ArithmeticError> {
    acc.exponents[i] = acc.exponents[i].add(p, run)?;
    Ok(())
}

// Separate guards keep one continuation per case in the extracted reader.
fn domain(p: &Rational, node: &Node) -> bool {
    p.signum() >= 0 || node.nonzero
}

fn product_branch(p: &Rational, left: &Node, right: &Node) -> bool {
    p.is_integer() || (left.nonnegative && right.nonnegative)
}

fn power_branch(p: &Rational, base: &Node) -> bool {
    p.is_integer() || base.nonnegative
}

fn accumulate(
    nodes: &[Node],
    root: usize,
    p: &Rational,
    fuel: usize,
    acc: &mut Monomial,
    run: &Run,
) -> Result<bool, ArithmeticError> {
    if fuel == 0 || root >= nodes.len() {
        return Ok(false);
    }
    let node = &nodes[root];
    // Preserve the possible zero-base pole, even if a later multiplication
    // of exponents (or cancellation between factors) would erase it.
    if !domain(p, node) {
        return Ok(false);
    }
    match &node.kind {
        MonomialKind::Number(x) => scale(x, p, acc, run),
        MonomialKind::Atom(i) => {
            if *i >= acc.exponents.len() {
                return Ok(false);
            }
            raise_axis(acc, *i, p, run)?;
            Ok(true)
        }
        MonomialKind::Product(left, right) => {
            if *left >= nodes.len() || *right >= nodes.len() {
                return Ok(false);
            }
            if !product_branch(p, &nodes[*left], &nodes[*right]) {
                return Ok(false);
            }
            if !accumulate(nodes, *left, p, fuel - 1, acc, run)? {
                return Ok(false);
            }
            accumulate(nodes, *right, p, fuel - 1, acc, run)
        }
        MonomialKind::Power(base, q) => {
            if *base >= nodes.len() {
                return Ok(false);
            }
            let base_node = &nodes[*base];
            if !power_branch(p, base_node) {
                return Ok(false);
            }
            if !domain(q, base_node) {
                return Ok(false);
            }
            accumulate(nodes, *base, &q.multiply(p, run)?, fuel - 1, acc, run)
        }
    }
}

fn read(
    nodes: &[Node],
    root: usize,
    width: usize,
    run: &Run,
) -> Result<Option<Monomial>, ArithmeticError> {
    let mut result = Monomial {
        coefficient: Rational::ONE,
        exponents: Vec::with_capacity(width),
    };
    let mut i = 0;
    while i < width {
        result.exponents.push(Rational::ZERO);
        i += 1;
    }
    if !accumulate(nodes, root, &Rational::ONE, 129, &mut result, run)? {
        return Ok(None);
    }
    Ok(Some(result))
}

/// Compare normal forms. `None` declines when the bounded reader cannot
/// safely distribute powers. A common axis numbering is required.
pub fn equivalent(
    nodes: &[Node],
    left: usize,
    right: usize,
    width: usize,
    run: &Run,
) -> Result<Option<bool>, ArithmeticError> {
    if width > 4096 || nodes.len() > 4096 {
        return Ok(None);
    }
    let Some(a) = read(nodes, left, width, run)? else {
        return Ok(None);
    };
    let Some(b) = read(nodes, right, width, run)? else {
        return Ok(None);
    };
    if a.coefficient != b.coefficient {
        return Ok(Some(false));
    }
    let mut i = 0;
    let mut same = true;
    while i < width && same {
        same = a.exponents[i] == b.exponents[i];
        i += 1;
    }
    Ok(Some(same))
}
