//! Buchberger's algorithm with the Gebauer–Möller criteria and the sugar
//! strategy, ending in the reduced basis.

use crate::{MonomialOrder, PolynomialError};

use super::coefficients::Coefficients;
use super::pairs::{Pair, select, update};
use super::reduction::{
    Divisor, Divisors, Element, Position, Reduction, normalize, reduce, reduce_inner,
};
use super::sparse::{Sparse, combine, compare, divides, mask, quotient_into};
use super::work::Meter;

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
    Computation::new(ring, order, width, inputs, track).finish()
}

/// Sugar-first lex reduction when converting a previously computed basis.
pub(super) fn reduced_lex_from_basis<R: Coefficients>(
    ring: &R,
    width: usize,
    basis: &[Sparse<R::Value>],
) -> Result<Vec<Element<R::Value>>, PolynomialError> {
    let lexicographic = MonomialOrder::Lexicographic;
    let mut computation = Computation::new(ring, lexicographic, width, basis, false);
    computation.strategy = Strategy::SugarFirst;
    computation.finish()
}

/// The largest total degree of a term.
fn top_degree<V: Clone>(polynomial: &Sparse<V>) -> u64 {
    let mut degree = 0;
    for index in 0..polynomial.len() {
        degree = degree.max(u64::from(polynomial.row(index)[0]));
    }
    degree
}

/// How pairs are selected.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Strategy {
    /// By the least lcm.
    Normal,
    /// By the total degree, and with a limit on the coefficients: when one
    /// outgrows it, the computation starts again, sugar first.
    DegreeFirst,
    /// By the sugar; older elements are rewritten by newer ones.
    SugarFirst,
}

/// A computation of a reduced basis that can pause and go on.
pub(crate) struct Computation<'r, R: Coefficients> {
    ring: &'r R,
    order: MonomialOrder,
    width: usize,
    inputs: &'r [Sparse<R::Value>],
    track: bool,
    strategy: Strategy,
    /// The inputs that are still to be added, the next one last.
    waiting: Vec<usize>,
    elements: Vec<Element<R::Value>>,
    basis: Vec<Divisor>,
    pairs: Vec<Pair>,
    /// The element whose reduction was paused.
    paused: Option<(Element<R::Value>, Position)>,
    /// The elements of the reduced basis, once there are no pairs left.
    reduced: Option<Vec<Element<R::Value>>>,
}

enum Insertion<V> {
    AddedOrZero,
    Unit(Element<V>),
    Retry,
    Paused,
}

impl<'r, R: Coefficients> Computation<'r, R> {
    pub fn new(
        ring: &'r R,
        order: MonomialOrder,
        width: usize,
        inputs: &'r [Sparse<R::Value>],
        track: bool,
    ) -> Computation<'r, R> {
        let strategy = if !R::FIELD && order != MonomialOrder::Lexicographic {
            Strategy::DegreeFirst
        } else {
            Strategy::Normal
        };
        let mut computation = Computation {
            ring,
            order,
            width,
            inputs,
            track,
            strategy,
            waiting: Vec::new(),
            elements: Vec::new(),
            basis: Vec::new(),
            pairs: Vec::new(),
            paused: None,
            reduced: None,
        };
        computation.start(strategy);
        computation
    }

    /// Begin, or begin again, with the inputs.
    fn start(&mut self, strategy: Strategy) {
        self.strategy = strategy;
        let inputs = self.inputs;
        let order = self.order;
        self.waiting = (0..inputs.len())
            .filter(|&k| !inputs[k].is_zero())
            .collect();
        // Stable, so that of two inputs with the same leading monomial the
        // earlier one comes first when they are taken from the end.
        self.waiting.reverse();
        self.waiting
            .sort_by(|&a, &b| compare(order, inputs[b].leading(), inputs[a].leading()));
        self.elements.clear();
        self.basis.clear();
        self.pairs.clear();
        self.paused = None;
        self.reduced = None;
    }

    fn finish(mut self) -> Result<Vec<Element<R::Value>>, PolynomialError> {
        Ok(self
            .advance(&Meter::unlimited())?
            .expect("an unlimited computation finishes"))
    }

    /// Goes on until the reduced basis is there or `meter` runs out
    /// (`None`). Each call makes progress. A pause changes nothing in the
    /// steps that follow.
    pub fn advance(
        &mut self,
        meter: &Meter,
    ) -> Result<Option<Vec<Element<R::Value>>>, PolynomialError> {
        while self.reduced.is_none() {
            let (element, position) = match self.paused.take() {
                Some(paused) => paused,
                None => match self.next_element(meter)? {
                    Some(element) => (element, Position::default()),
                    None => {
                        self.reduced = Some(Vec::with_capacity(self.basis.len()));
                        break;
                    }
                },
            };
            match self.insert(element, position, meter)? {
                Insertion::AddedOrZero => {}
                Insertion::Unit(unit) => return Ok(Some(vec![unit])),
                Insertion::Retry => self.start(Strategy::SugarFirst),
                Insertion::Paused => return Ok(None),
            }
            if meter.is_exhausted() {
                return Ok(None);
            }
        }
        self.interreduce(meter)
    }

    /// The next input, or the S-polynomial of the next pair.
    fn next_element(
        &mut self,
        meter: &Meter,
    ) -> Result<Option<Element<R::Value>>, PolynomialError> {
        if let Some(k) = self.waiting.pop() {
            return Ok(Some(self.input(k)));
        }
        meter.charge(4 * self.pairs.len() as u64);
        let degree_first = self.strategy == Strategy::DegreeFirst;
        let sugar_first = self.strategy == Strategy::SugarFirst;
        let Some(pair) = select(&mut self.pairs, self.order, degree_first, sugar_first) else {
            return Ok(None);
        };
        self.ring.run().check()?;
        self.s_polynomial(&pair).map(Some)
    }

    fn input(&self, k: usize) -> Element<R::Value> {
        let mut cofactors = Vec::new();
        if self.track {
            for other in 0..self.inputs.len() {
                let mut cofactor = Sparse::zero(self.width);
                if other == k {
                    cofactor.push(&vec![0; self.width], self.ring.one());
                }
                cofactors.push(cofactor);
            }
        }
        let polynomial = self.inputs[k].clone();
        let sugar = top_degree(&polynomial);
        Element {
            polynomial,
            cofactors,
            sugar,
        }
    }

    /// Reduces `element` by the basis and adds it when nonzero; a constant
    /// is returned instead (the ideal is the whole ring).
    fn insert(
        &mut self,
        element: Element<R::Value>,
        from: Position,
        meter: &Meter,
    ) -> Result<Insertion<R::Value>, PolynomialError> {
        let divisors = Divisors {
            elements: &self.elements,
            list: &self.basis,
        };
        let (ring, order) = (self.ring, self.order);
        let reduction = if self.strategy == Strategy::DegreeFirst {
            reduce_inner::<R, true>(ring, order, element, from, &divisors, None, meter)?
        } else {
            reduce_inner::<R, false>(ring, order, element, from, &divisors, None, meter)?
        };
        let mut element = match reduction {
            Reduction::Finished(element) => element,
            Reduction::TooWide => return Ok(Insertion::Retry),
            Reduction::Paused(element, position) => {
                self.paused = Some((element, position));
                return Ok(Insertion::Paused);
            }
        };
        if element.polynomial.is_zero() {
            return Ok(Insertion::AddedOrZero);
        }
        normalize(ring, &mut element)?;
        if element.polynomial.is_constant() {
            return Ok(Insertion::Unit(element));
        }
        self.elements.push(element);
        let h = self.elements.len() - 1;
        meter.charge(16 * (self.basis.len() + self.pairs.len()) as u64);
        update(&self.elements, &mut self.basis, &mut self.pairs, h)?;
        if self.strategy == Strategy::SugarFirst {
            self.refresh_tails(h, meter)?;
        }
        Ok(Insertion::AddedOrZero)
    }

    /// Rewrite older active tails using the new divisor so the retry does
    /// not repeatedly introduce terms that can already be eliminated.
    /// A rewrite replaces g by c*g - q*h with lm(q*h) < lm(g). This keeps
    /// the generated ideal and all leading monomials, and a standard
    /// representation using the old g can use the new g and h instead.
    fn refresh_tails(&mut self, h: usize, meter: &Meter) -> Result<(), PolynomialError> {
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
            // This reduction does not pause; the meter learns of its work
            // afterwards.
            let own = Meter::unlimited();
            let (ring, order, from) = (self.ring, self.order, Position::at(1));
            let reduction = reduce_inner::<R, false>(
                ring,
                order,
                element.clone(),
                from,
                &divisors,
                None,
                &own,
            )?;
            let Reduction::Finished(mut reduced) = reduction else {
                unreachable!("an unlimited reduction finishes")
            };
            meter.charge(own.used());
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
    /// leading monomial a newer one divides). The same as [`interreduce`],
    /// with pauses.
    fn interreduce(
        &mut self,
        meter: &Meter,
    ) -> Result<Option<Vec<Element<R::Value>>>, PolynomialError> {
        let mut reduced = self.reduced.take().unwrap_or_default();
        while reduced.len() < self.basis.len() {
            let index = reduced.len();
            let (element, position) = match self.paused.take() {
                Some(paused) => paused,
                None => {
                    let element = self.elements[self.basis[index].element].clone();
                    (element, Position::at(1))
                }
            };
            let mut others = self.basis.clone();
            others.remove(index);
            let divisors = Divisors {
                elements: &self.elements,
                list: &others,
            };
            let (ring, order) = (self.ring, self.order);
            match reduce_inner::<R, false>(ring, order, element, position, &divisors, None, meter)?
            {
                Reduction::Finished(mut element) => {
                    normalize(ring, &mut element)?;
                    reduced.push(element);
                }
                Reduction::TooWide => unreachable!("there is no limit on the coefficients"),
                Reduction::Paused(element, position) => {
                    self.paused = Some((element, position));
                    self.reduced = Some(reduced);
                    return Ok(None);
                }
            }
        }
        let order = self.order;
        reduced.sort_by(|a, b| compare(order, b.polynomial.leading(), a.polynomial.leading()));
        Ok(Some(reduced))
    }
}

/// Interreduce a basis whose leading monomials are already minimal.
pub(super) fn interreduce<R: Coefficients>(
    ring: &R,
    order: MonomialOrder,
    elements: &[Element<R::Value>],
    basis: &[Divisor],
) -> Result<Vec<Element<R::Value>>, PolynomialError> {
    let mut result = Vec::with_capacity(basis.len());
    for index in 0..basis.len() {
        let mut others = basis.to_vec();
        others.remove(index);
        let divisors = Divisors {
            elements,
            list: &others,
        };
        let element = elements[basis[index].element].clone();
        let mut element = reduce(ring, order, element, 1, &divisors, None)?;
        normalize(ring, &mut element)?;
        result.push(element);
    }
    result.sort_by(|a, b| compare(order, b.polynomial.leading(), a.polynomial.leading()));
    Ok(result)
}
