//! Buchberger's algorithm with the Gebauer–Möller criteria and the sugar
//! strategy, ending in the reduced basis.

use std::cmp::Ordering;

use crate::{MonomialOrder, PolynomialError};

use super::coefficients::Coefficients;
use super::pairs::{Pair, select, update};
use super::reduction::{Divisor, Divisors, Element, normalize, reduce, reduce_inner};
use super::sparse::{Sparse, combine, compare, divides, mask, quotient_into};

/// The reduced Gröbner basis of the ideal the `inputs` generate, sorted by
/// decreasing leading monomial, each element normalized (monic over a
/// field, primitive with a positive leading coefficient over the
/// integers). With `track` (fields only), each element carries cofactors
/// expressing it in the inputs.
pub(crate) fn reduced_basis<R: Coefficients>(
    ring: &R,
    order: MonomialOrder,
    width: usize,
    inputs: &[Sparse<R::Value>],
    track: bool,
) -> Result<Vec<Element<R::Value>>, PolynomialError> {
    if !R::FIELD && order != MonomialOrder::Lexicographic {
        if let Some(basis) = attempt::<R, true>(ring, order, width, inputs, track, false)? {
            return Ok(basis);
        }
        return Ok(
            attempt::<R, false>(ring, order, width, inputs, track, true)?
                .expect("sugar-first retry has no growth limit"),
        );
    }
    Ok(
        attempt::<R, false>(ring, order, width, inputs, track, false)?
            .expect("unlimited computation never retries"),
    )
}

/// Degree-first lex reduction when converting a previously computed basis.
pub(super) fn reduced_lex_from_basis<R: Coefficients>(
    ring: &R,
    width: usize,
    basis: &[Sparse<R::Value>],
) -> Result<Vec<Element<R::Value>>, PolynomialError> {
    Ok(attempt::<R, false>(
        ring,
        MonomialOrder::Lexicographic,
        width,
        basis,
        false,
        true,
    )?
    .expect("unlimited computation never retries"))
}

fn attempt<R: Coefficients, const CHECK_GROWTH: bool>(
    ring: &R,
    order: MonomialOrder,
    width: usize,
    inputs: &[Sparse<R::Value>],
    track: bool,
    sugar_first: bool,
) -> Result<Option<Vec<Element<R::Value>>>, PolynomialError> {
    let mut computation = Computation {
        refresh_tails: sugar_first,
        ring,
        order,
        elements: Vec::new(),
        basis: Vec::new(),
        pairs: Vec::new(),
    };
    let mut sorted: Vec<usize> = (0..inputs.len())
        .filter(|&k| !inputs[k].is_zero())
        .collect();
    sorted.sort_by(|&a, &b| compare(order, inputs[a].leading(), inputs[b].leading()));
    for k in sorted {
        let mut cofactors = Vec::new();
        if track {
            for other in 0..inputs.len() {
                let mut cofactor = Sparse::zero(width);
                if other == k {
                    cofactor.push(&vec![0; width], ring.one());
                }
                cofactors.push(cofactor);
            }
        }
        let polynomial = inputs[k].clone();
        let sugar = top_degree(&polynomial);
        let element = Element {
            polynomial,
            cofactors,
            sugar,
        };
        match computation.insert::<CHECK_GROWTH>(element)? {
            Insertion::AddedOrZero => {}
            Insertion::Unit(unit) => return Ok(Some(vec![unit])),
            Insertion::Retry => return Ok(None),
        }
    }
    while let Some(pair) = select(&mut computation.pairs, order, CHECK_GROWTH, sugar_first) {
        ring.run().check()?;
        let element = computation.s_polynomial(&pair)?;
        match computation.insert::<CHECK_GROWTH>(element)? {
            Insertion::AddedOrZero => {}
            Insertion::Unit(unit) => return Ok(Some(vec![unit])),
            Insertion::Retry => return Ok(None),
        }
    }
    computation.interreduce().map(Some)
}

/// The largest total degree of a term.
fn top_degree<V: Clone>(polynomial: &Sparse<V>) -> u64 {
    let mut degree = 0;
    for index in 0..polynomial.len() {
        degree = degree.max(u64::from(polynomial.row(index)[0]));
    }
    degree
}

struct Computation<'r, R: Coefficients> {
    ring: &'r R,
    refresh_tails: bool,
    order: MonomialOrder,
    elements: Vec<Element<R::Value>>,
    basis: Vec<Divisor>,
    pairs: Vec<Pair>,
}

enum Insertion<V> {
    AddedOrZero,
    Unit(Element<V>),
    Retry,
}

impl<R: Coefficients> Computation<'_, R> {
    /// Reduces `element` by the basis and adds it when nonzero; a constant
    /// is returned instead (the ideal is the whole ring).
    fn insert<const CHECK_GROWTH: bool>(
        &mut self,
        element: Element<R::Value>,
    ) -> Result<Insertion<R::Value>, PolynomialError> {
        let divisors = Divisors {
            elements: &self.elements,
            list: &self.basis,
        };
        let Some(mut element) =
            reduce_inner::<R, CHECK_GROWTH>(self.ring, self.order, element, 0, &divisors, None)?
        else {
            return Ok(Insertion::Retry);
        };
        if element.polynomial.is_zero() {
            return Ok(Insertion::AddedOrZero);
        }
        normalize(self.ring, &mut element)?;
        if element.polynomial.is_constant() {
            return Ok(Insertion::Unit(element));
        }
        self.elements.push(element);
        let h = self.elements.len() - 1;
        update(&self.elements, &mut self.basis, &mut self.pairs, h)?;
        if self.refresh_tails {
            self.refresh_tails(h)?;
        }
        Ok(Insertion::AddedOrZero)
    }

    /// Rewrite older active tails using the new divisor so the retry does
    /// not repeatedly introduce terms that can already be eliminated.
    /// A rewrite replaces g by c*g - q*h with lm(q*h) < lm(g). This keeps
    /// the generated ideal and all leading monomials, and a standard
    /// representation using the old g can use the new g and h instead.
    fn refresh_tails(&mut self, h: usize) -> Result<(), PolynomialError> {
        let lead = self.elements[h].polynomial.leading().to_vec();
        let new_lead_is_nonunit = self
            .ring
            .leading_weight(&self.elements[h].polynomial.coefficients[0])
            > 1;
        let newest = Divisor {
            element: h,
            mask: mask(&lead),
        };
        for old in &self.basis {
            if old.element == h {
                continue;
            }
            let element = &self.elements[old.element];
            // A unit-leading row cancels terms without scaling the left
            // polynomial. Keep that cheap divisor rather than risk losing
            // its unit lead in a rewrite by a nonunit-leading row.
            if new_lead_is_nonunit
                && self
                    .ring
                    .leading_weight(&element.polynomial.coefficients[0])
                    == 1
            {
                continue;
            }
            if !(1..element.polynomial.len()).any(|i| divides(&lead, element.polynomial.row(i))) {
                continue;
            }
            let divisors = Divisors {
                elements: &self.elements,
                list: std::slice::from_ref(&newest),
            };
            let mut reduced = reduce(self.ring, self.order, element.clone(), 1, &divisors, None)?;
            normalize(self.ring, &mut reduced)?;
            self.elements[old.element] = reduced;
        }
        Ok(())
    }

    /// The S-polynomial of a pair, `s m_f f - t m_g g` with the leading
    /// terms cancelling, and its cofactors.
    fn s_polynomial(&self, pair: &Pair) -> Result<Element<R::Value>, PolynomialError> {
        let (f, g) = (&self.elements[pair.first], &self.elements[pair.second]);
        let mut shift_f = Vec::new();
        let mut shift_g = Vec::new();
        quotient_into(&pair.lcm, f.polynomial.leading(), &mut shift_f);
        quotient_into(&pair.lcm, g.polynomial.leading(), &mut shift_g);
        let (s, t) = self
            .ring
            .elimination(&f.polynomial.coefficients[0], &g.polynomial.coefficients[0])?;
        let polynomial = combine(
            self.ring,
            self.order,
            s.as_ref(),
            &f.polynomial.shifted(&shift_f)?,
            0,
            true,
            &t,
            &shift_g,
            &g.polynomial,
        )?;
        let mut cofactors = Vec::with_capacity(f.cofactors.len());
        for k in 0..f.cofactors.len() {
            cofactors.push(combine(
                self.ring,
                self.order,
                s.as_ref(),
                &f.cofactors[k].shifted(&shift_f)?,
                0,
                false,
                &t,
                &shift_g,
                &g.cofactors[k],
            )?);
        }
        Ok(Element {
            polynomial,
            cofactors,
            sugar: pair.sugar,
        })
    }

    /// The reduced basis: each basis element's tail reduced by the others
    /// (the basis is already minimal: the update removes elements whose
    /// leading monomial a newer one divides).
    fn interreduce(self) -> Result<Vec<Element<R::Value>>, PolynomialError> {
        let mut result = Vec::with_capacity(self.basis.len());
        for index in 0..self.basis.len() {
            let mut others = self.basis.clone();
            others.remove(index);
            let divisors = Divisors {
                elements: &self.elements,
                list: &others,
            };
            let element = self.elements[self.basis[index].element].clone();
            let mut element = reduce(self.ring, self.order, element, 1, &divisors, None)?;
            normalize(self.ring, &mut element)?;
            result.push(element);
        }
        let order = self.order;
        result.sort_by(|a, b| {
            match compare(order, a.polynomial.leading(), b.polynomial.leading()) {
                Ordering::Less => Ordering::Greater,
                Ordering::Greater => Ordering::Less,
                Ordering::Equal => Ordering::Equal,
            }
        });
        Ok(result)
    }
}
