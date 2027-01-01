//! The order in which variables are removed. It changes the work, never the
//! answer.

use crate::formula::Formula;
use crate::polynomial;

/// How hard a variable is to project out, the smaller the better: its largest
/// degree, the largest total degree of a term with it, and the number of such
/// terms (Brown's rule, from his tutorial on cylindrical algebraic
/// decomposition, 2004).
fn weight(formula: &Formula, variable: usize) -> (u32, u64, usize) {
    let (mut degree, mut total, mut terms) = (0, 0, 0);
    for atom in formula.atoms() {
        for (monomial, _) in atom.polynomial().terms() {
            let exponent = monomial.exponents()[variable];
            if exponent > 0 {
                degree = degree.max(exponent);
                total = total.max(monomial.total_degree());
                terms += 1;
            }
        }
    }
    (degree, total, terms)
}

/// The variables that occur, the one to remove first at the end.
pub(crate) fn elimination_order(formula: &Formula, count: usize) -> Vec<usize> {
    let mut variables: Vec<usize> = (0..count).filter(|&v| formula.mentions(v)).collect();
    variables.sort_by_key(|&variable| std::cmp::Reverse(weight(formula, variable)));
    variables
}

/// The variables that occur, the best for virtual substitution first: low
/// degree, then few atoms that mention it.
pub(crate) fn substitution_order(formula: &Formula, count: usize) -> Vec<usize> {
    let atoms = formula.atoms();
    let mut variables: Vec<(u32, usize, usize)> = (0..count)
        .filter_map(|variable| {
            let mut degree = 0;
            let mut uses = 0;
            for atom in &atoms {
                let here = polynomial::degree_in(atom.polynomial(), variable);
                degree = degree.max(here);
                uses += usize::from(here > 0);
            }
            (uses > 0).then_some((degree, uses, variable))
        })
        .collect();
    variables.sort_unstable();
    variables
        .into_iter()
        .map(|(_, _, variable)| variable)
        .collect()
}
