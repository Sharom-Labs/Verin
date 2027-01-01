//! Letters: symbols free of the integration variable, read as constants
//! that are algebraically independent over ℚ. The constants of a tower are
//! then ℚ(letters).
//!
//! An antiderivative is an identity of rational functions, so it holds at
//! every value of the letters at which it is defined, and only its
//! denominators are conditions. A proof that there is none is different: it
//! uses that certain elements are not zero. [`Letters`] keeps every such
//! use, in three forms, because two of them have infinitely many exceptions:
//! `xᵃ eˣ` has an elementary integral for each natural `a`.
use super::linear::by_monomials;
use super::reduce::ExceptionalValues;
use super::*;
use std::cell::RefCell;

/// More letters than this make the coefficients too large.
pub(super) const MOST_LETTERS: usize = 4;
/// Exceptions beyond this number are not simplified or printed one by one.
const MOST_EXCEPTIONS: usize = 12;

/// What a proof used of the letters besides elements that don't vanish,
/// which the field records by itself.
pub(super) enum Use {
    /// The rows have no rational relations but those found.
    Independent(Vec<Vec<F>>),
    /// A polynomial in an integer `n` has no integer roots but those found.
    /// Each coefficient is given by its components.
    NoInteger(Vec<Vec<F>>),
    /// The polynomial in one generator has no factors but those found.
    Irreducible(Vec<Vec<F>>),
}

pub(super) struct Letters {
    /// The letters are the last variables of the field, from this one on.
    pub(super) first: usize,
    count: usize,
    uses: RefCell<Vec<Use>>,
}

impl Letters {
    pub(super) fn new(k: &K<'_, '_>, first: usize) -> Self {
        k.recording.set(first < k.count);
        Letters {
            first,
            count: k.count,
            uses: RefCell::new(Vec::new()),
        }
    }

    pub(super) fn any(&self) -> bool {
        self.first < self.count
    }

    /// An element of ℚ(letters). This is exact: the other variables are
    /// algebraically independent over it.
    pub(super) fn is_constant(&self, f: &F) -> bool {
        self.only_letters(&f.numerator) && self.only_letters(&f.denominator)
    }

    pub(super) fn only_letters(&self, poly: &Multi) -> bool {
        poly.terms()
            .iter()
            .all(|(m, _)| m.exponents()[..self.first].iter().all(|&n| n == 0))
    }

    /// Whether the components of an element mention a letter.
    pub(super) fn mentions_letter(&self, components: &[F]) -> bool {
        components.iter().any(|f| {
            [&f.numerator, &f.denominator].into_iter().any(|poly| {
                poly.terms()
                    .iter()
                    .any(|(m, _)| m.exponents()[self.first..].iter().any(|&n| n > 0))
            })
        })
    }

    /// Keep a use, unless no letter takes part in it.
    pub(super) fn keep(&self, used: Use) {
        if !self.any() {
            return;
        }
        let (Use::Independent(rows) | Use::NoInteger(rows) | Use::Irreducible(rows)) = &used;
        if rows.iter().any(|row| self.mentions_letter(row)) {
            self.uses.borrow_mut().push(used);
        }
    }

    /// Where a proof of this run need not hold.
    pub(super) fn exceptions(&self, k: &K<'_, '_>) -> Result<Exceptions, Error> {
        let mut found = Exceptions {
            vanishing: Vec::new(),
            independent: 0,
            integers: 0,
            irreducible: 0,
        };
        for poly in k.conditions.borrow().iter() {
            for set in self.zeros(k, poly)? {
                if !found.vanishing.contains(&set) {
                    found.vanishing.push(set);
                }
            }
        }
        for used in self.uses.borrow().iter() {
            match used {
                Use::Independent(_) => found.independent += 1,
                Use::NoInteger(_) => found.integers += 1,
                Use::Irreducible(_) => found.irreducible += 1,
            }
        }
        Ok(found)
    }

    /// Where a polynomial in all variables becomes the zero polynomial:
    /// sets of polynomials in the letters, one of which must vanish as a
    /// whole. The common factors of the coefficients come one by one.
    pub(super) fn zeros(&self, k: &K<'_, '_>, poly: &Multi) -> Result<Vec<Vec<Multi>>, Error> {
        let run = k.ctx.run();
        let coefficients: Vec<Multi> = by_monomials(k, self.first, poly)?.into_values().collect();
        if coefficients.iter().any(|c| c.total_degree() == Some(0)) {
            return Ok(Vec::new());
        }
        let mut common = Multi::zero(k.count, poly.order());
        for c in &coefficients {
            common = common.gcd(c, run).map_err(crate::polynomial_error)?.0;
        }
        let mut sets = Vec::new();
        if common.total_degree().is_some_and(|n| n > 0) {
            for (factor, _) in common.factor(run).map_err(crate::polynomial_error)?.factors {
                sets.push(vec![factor]);
            }
        }
        let rest = coefficients
            .iter()
            .map(|c| {
                c.divide_exact(&common, run)
                    .map_err(crate::polynomial_error)
            })
            .collect::<Result<Vec<_>, _>>()?;
        if !rest.iter().any(|c| c.total_degree() == Some(0)) {
            sets.push(rest);
        }
        Ok(sets)
    }
}

/// Values of the letters for which a proof says nothing. At every other
/// value, all steps of the run are the same, with the same outcome.
pub(super) struct Exceptions {
    /// The common zeros of each set.
    pub(super) vanishing: Vec<Vec<Multi>>,
    /// How many uses of the other kinds there were.
    independent: usize,
    integers: usize,
    irreducible: usize,
}

impl Exceptions {
    /// The same for a caller. The builder names the field's variables.
    pub(super) fn values(&self, b: &Builder<'_, '_>) -> Result<ExceptionalValues, Error> {
        let zeros = self
            .vanishing
            .iter()
            .map(|set| {
                set.iter()
                    .map(|c| build::parameter_polynomial(b, c))
                    .collect::<Result<Vec<_>, _>>()
            })
            .collect::<Result<Vec<_>, _>>()?;
        Ok(ExceptionalValues {
            zeros,
            arithmetic: self.independent + self.integers + self.irreducible > 0,
        })
    }

    /// A sentence for the reader, with the letters' names.
    pub(super) fn describe(&self, letters: &Letters, names: &[String]) -> String {
        let mut clauses = Vec::new();
        if self.vanishing.len() > MOST_EXCEPTIONS {
            clauses.push(format!(
                "one of {} polynomials in them vanishes",
                self.vanishing.len()
            ));
        } else {
            clauses.extend(self.vanishing.iter().map(|set| {
                let equations: Vec<_> = set
                    .iter()
                    .map(|c| format!("{} = 0", write(c, letters.first, names)))
                    .collect();
                equations.join(" and ")
            }));
        }
        for (count, clause) in [
            (
                self.independent,
                "a further rational relation between rates or residues appears",
            ),
            (
                self.integers,
                "a residue or a ratio of rates becomes an integer",
            ),
            (self.irreducible, "a denominator splits into more factors"),
        ] {
            if count > 0 {
                clauses.push(clause.to_string());
            }
        }
        let mut text = format!(
            " This is proved for algebraically independent values of {}, and for all others",
            names.join(", "),
        );
        if !clauses.is_empty() {
            text.push_str(" except where ");
            text.push_str(&clauses.join(", or "));
        }
        text.push('.');
        text
    }
}

/// A polynomial in the letters as text, such as `a^2*b - 1`.
fn write(poly: &Multi, first: usize, names: &[String]) -> String {
    let mut text = String::new();
    for (monomial, c) in poly.terms() {
        let negative = c.signum() < 0;
        text.push_str(match (text.is_empty(), negative) {
            (true, true) => "-",
            (true, false) => "",
            (false, true) => " - ",
            (false, false) => " + ",
        });
        let mut factors = Vec::new();
        let size = c.abs();
        if size != Integer::ONE || monomial.total_degree() == 0 {
            factors.push(size.to_string());
        }
        for (name, &power) in names.iter().zip(&monomial.exponents()[first..]) {
            match power {
                0 => {}
                1 => factors.push(name.clone()),
                _ => factors.push(format!("{name}^{power}")),
            }
        }
        text.push_str(&factors.join("*"));
    }
    text
}
