//! Scales of comparison functions.
//!
//! A scale is a list `b₁, …, bₙ` of positive functions of `y`, each tending
//! to `+∞` as `y → +∞`, with `log bᵢ = o(log bᵢ₊₁)`. Then `b₁ᵉ¹⋯bₙᵉⁿ` with
//! rational exponents are pairwise comparable, in the lexicographic order of
//! the exponents from the fastest function down, and a finite sum of
//! distinct ones with nonzero coefficients is not zero near `+∞`. This is
//! an *asymptotic basis* (D. Richardson, B. Salvy, J. Shackell, and J. van
//! der Hoeven, *Asymptotic expansions of exp-log functions*, ISSAC 1996,
//! section 2).
//!
//! The slow part is `…, log log y, log y, y`, each the logarithm of the
//! next. Above and between, elements `exp(h)` are added as a function needs
//! them, with `h → +∞` written in slower elements.
//!
//! Inside a computation every element but `y` is a symbol known to be
//! positive, so that construction treats it as a positive real; its
//! meaning is its [`Element::logarithm`].

use std::cmp::Ordering;

use verin_kernel::{Ctx, Error, Expr, Rational};

use super::constants;
use crate::limit::conditions::symbol_in;

/// Iterated logarithms of `y` in a new scale.
const LOGARITHMS: u32 = 5;
/// Elements `exp(h)` that one computation may add.
const LARGEST_SCALE: usize = 16;
/// Fresh symbols of scales and atoms start here; the limit's own fresh
/// symbols are below.
const FIRST_SYMBOL: u32 = 400;

/// A product of powers of scale elements, from the fastest to the slowest,
/// without zero exponents. The empty product is 1.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Monomial(pub(crate) Vec<(Expr, Rational)>);

impl Monomial {
    pub(crate) fn is_one(&self) -> bool {
        self.0.is_empty()
    }

    /// `1` when it tends to `+∞`, `-1` when to `0`, `0` for the monomial 1.
    pub(crate) fn growth(&self) -> i32 {
        self.0.first().map_or(0, |(_, e)| e.signum())
    }

    /// This monomial, in elements slower than `element`, times
    /// `element^exponent`.
    pub(crate) fn times_faster(mut self, element: Expr, exponent: &Rational) -> Monomial {
        if !exponent.is_zero() {
            self.0.insert(0, (element, exponent.clone()));
        }
        self
    }

    pub(crate) fn to_expr(&self, ctx: &Ctx<'_>) -> Result<Expr, Error> {
        let mut factors = Vec::with_capacity(self.0.len());
        for (element, exponent) in &self.0 {
            factors.push(constants::power(ctx, *element, exponent)?);
        }
        constants::multiply(ctx, &factors)
    }
}

#[derive(Clone, Debug)]
pub(crate) struct Element {
    pub(crate) symbol: Expr,
    /// `log` of the element, in slower elements; `None` for the slowest.
    pub(crate) logarithm: Option<Expr>,
    /// The leading term of the logarithm.
    pub(crate) leading: Option<(Expr, Monomial)>,
    /// Whether the logarithm is a finite sum of scale monomials, so that an
    /// independent reader needs no expansion for it.
    pub(crate) finite: bool,
}

#[derive(Clone, Debug)]
pub(crate) struct Scale {
    /// The variable, one of the elements.
    pub(crate) y: Expr,
    /// From the slowest to the fastest.
    pub(crate) elements: Vec<Element>,
    next_symbol: u32,
}

impl Scale {
    /// `…, log log y, log y, y`.
    pub(crate) fn new(ctx: &Ctx<'_>, y: Expr) -> Result<Scale, Error> {
        let one = constants::integer(ctx, 1)?;
        let mut elements = Vec::new();
        let mut slower: Option<Expr> = None;
        for depth in (0..=LOGARITHMS).rev() {
            let symbol = if depth == 0 {
                y
            } else {
                symbol_in(ctx, "PositiveReals", FIRST_SYMBOL + depth)?
            };
            elements.push(Element {
                symbol,
                logarithm: slower,
                leading: slower.map(|log| (one, Monomial(vec![(log, Rational::ONE)]))),
                finite: slower.is_some(),
            });
            slower = Some(symbol);
        }
        Ok(Scale {
            y,
            elements,
            next_symbol: FIRST_SYMBOL + LOGARITHMS + 1,
        })
    }

    /// A symbol for a new element, positive. Elements and atoms have numbers
    /// of different parity: a number names one symbol with one domain in a
    /// whole call, which several computations share.
    pub(crate) fn fresh_element(&mut self, ctx: &Ctx<'_>) -> Result<Expr, Error> {
        self.next_symbol += 2;
        symbol_in(ctx, "PositiveReals", self.next_symbol)
    }

    /// A symbol for a new atom, real.
    pub(crate) fn fresh_atom(&mut self, ctx: &Ctx<'_>) -> Result<Expr, Error> {
        self.next_symbol += 2;
        symbol_in(ctx, "Reals", self.next_symbol + 1)
    }

    pub(crate) fn position(&self, symbol: Expr) -> Option<usize> {
        self.elements.iter().position(|e| e.symbol == symbol)
    }

    pub(crate) fn is_full(&self) -> bool {
        self.elements.len() >= LARGEST_SCALE
    }

    /// Which of two monomials grows faster.
    pub(crate) fn compare(&self, a: &Monomial, b: &Monomial) -> Ordering {
        let exponent = |m: &Monomial, symbol: Expr| {
            m.0.iter()
                .find(|(s, _)| *s == symbol)
                .map_or(Rational::ZERO, |(_, e)| e.clone())
        };
        for element in self.elements.iter().rev() {
            let order = exponent(a, element.symbol).cmp(&exponent(b, element.symbol));
            if order != Ordering::Equal {
                return order;
            }
        }
        Ordering::Equal
    }

    /// Each element as an expression in `y`, from the slowest up.
    pub(crate) fn definitions(&self, ctx: &Ctx<'_>) -> Result<Vec<(Expr, Expr)>, Error> {
        // The chain y, log y, log log y, …
        let mut chain = vec![(self.y, self.y)];
        let (mut symbol, mut value) = (self.y, self.y);
        while let Some(below) = self
            .position(symbol)
            .and_then(|at| self.elements[at].logarithm)
        {
            value = constants::logarithm(ctx, value)?;
            symbol = below;
            chain.push((symbol, value));
        }
        let mut definitions: Vec<(Expr, Expr)> = Vec::with_capacity(self.elements.len());
        for element in &self.elements {
            if let Some(&known) = chain.iter().find(|(symbol, _)| *symbol == element.symbol) {
                definitions.push(known);
                continue;
            }
            let Some(log) = element.logarithm else {
                continue;
            };
            let log = self.defined(ctx, log, &definitions)?;
            definitions.push((element.symbol, constants::exponential(ctx, log)?));
        }
        Ok(definitions)
    }

    /// `e` with the elements replaced by their definitions.
    pub(crate) fn defined(
        &self,
        ctx: &Ctx<'_>,
        e: Expr,
        definitions: &[(Expr, Expr)],
    ) -> Result<Expr, Error> {
        let replacements: Vec<(Expr, Expr)> = definitions
            .iter()
            .copied()
            .filter(|(symbol, value)| symbol != value)
            .collect();
        if replacements.is_empty() {
            return Ok(e);
        }
        verin_rewriting::substitute_exact(ctx, e, &replacements)
    }
}
