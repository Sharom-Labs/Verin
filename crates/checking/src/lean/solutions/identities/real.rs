//! Real unknowns: which values are real, and quadratics without real roots.

use super::*;

impl Identities<'_, '_> {
    /// Also show which variables are real, for a real unknown.
    pub(in crate::lean::solutions) fn track_real(&mut self) {
        self.real = Some(Vec::new());
    }

    pub(in crate::lean::solutions) fn known_real(&mut self, value: &str, proof: &str) {
        if self.real.is_none() {
            return;
        }
        let name = self.fresh("real");
        self.line(&format!(
            "have {name} : (starRingEnd ℂ) {value} = {value} := {proof}"
        ));
        if value.contains('^') {
            self.line(&format!("(try simp only [{POWERS}] at {name})"));
        }
        if let Some(real) = &mut self.real {
            real.push(name);
        }
    }

    /// A tactic for `conj e = e` with `e` built from the real variables.
    fn conjugate(&self) -> String {
        conjugation(self.real.as_deref().unwrap_or_default())
    }

    /// A tactic for `e.im = 0` with `e` built from the real variables.
    pub(in crate::lean::solutions) fn is_real(&self) -> String {
        imaginary_part(&self.conjugate())
    }

    /// A condition `term > 0` or `term < 0` of this goal.
    pub(in crate::lean::solutions) fn sign(
        &mut self,
        terms: &mut Terms<'_, '_>,
        term: Expr,
        sign: Sign,
    ) -> Result<(), Error> {
        if let Some(text) = self.text(terms, term, None)?
            && let Some(q) = self.read(terms, term, None)?
        {
            self.signs.push((sign, text, q));
        }
        Ok(())
    }

    /// Adds that `a x² + b x + c` is not zero at the real unknown, as its
    /// discriminant is negative. False when that is not known.
    pub(in crate::lean::solutions) fn no_real_root(
        &mut self,
        x: &Binding,
        [a, b, c]: &[Q; 3],
    ) -> Result<bool, Error> {
        let Some(four) = self.constant(Rational::from_integer(Integer::from_i64(4)))? else {
            return Ok(false);
        };
        let (Some(square), Some(ac)) = (self.multiply(b, b)?, self.multiply(a, c)?) else {
            return Ok(false);
        };
        let Some(ac) = self.multiply(&four, &ac)? else {
            return Ok(false);
        };
        let Some(discriminant) = self.subtract(&square, &ac)? else {
            return Ok(false);
        };
        let negative = if discriminant.total_degree() == Some(0)
            && discriminant.terms()[0].1.numerator().is_negative()
        {
            "(by norm_num)".to_string()
        } else if let Some((_, text, _)) = self
            .signs
            .iter()
            .find(|(sign, _, q)| *sign == Sign::Negative && *q == discriminant)
        {
            format!(
                "(lt_of_eq_of_lt (b := {text}) (by (try simp only [{POWERS}]) <;> ring1) (by first | assumption | tauto))"
            )
        } else {
            return Ok(false);
        };
        let conj = format!("(by {})", self.conjugate());
        let name = self.fresh("quadratic");
        let texts = [a, b, c].map(|q| self.valued(q));
        self.line(&format!(
            "have {name} := Verin.Replay.noRealRoot (a := {}) (b := {}) (c := {}) (x := {})\n    {conj} {conj} {conj} (Complex.conj_eq_iff_im.mpr verin_real) {negative}",
            texts[0], texts[1], texts[2], x.text
        ));
        let (Some(a), Some(b)) = (
            self.multiply(a, &x.polynomial)?,
            self.multiply(b, &x.polynomial)?,
        ) else {
            return Ok(false);
        };
        let Some(a) = self.multiply(&a, &x.polynomial)? else {
            return Ok(false);
        };
        let Some(value) = proposal(a.add(&b, self.run()).and_then(|s| s.add(c, self.run())))?
        else {
            return Ok(false);
        };
        let text = format!(
            "({} * {x} ^ 2 + {} * {x} + {})",
            texts[0],
            texts[1],
            texts[2],
            x = x.text
        );
        let Some(index) = self.variable(Meaning::Quadratic(name.clone()), format!("{text}⁻¹"))
        else {
            return Ok(false);
        };
        let inverse = self.fresh("inverse");
        self.line(&format!("have {inverse} := mul_inv_cancel₀ {name}"));
        self.reciprocal(&inverse, &value, index, false)?;
        Ok(true)
    }

    /// `q` in Lean, with the values of its variables.
    fn valued(&self, q: &Q) -> String {
        format!("(({}) : ℂ)", print_with(q, |i| self.values[i].clone()))
    }

    /// The coefficients of `q` when it is a polynomial in `x` alone.
    pub(in crate::lean::solutions) fn dense(&self, q: &Q, x: &Binding) -> Option<Vec<Rational>> {
        let (first, _) = x.polynomial.terms().first()?;
        let variable = first.exponents().iter().position(|&d| d == 1)?;
        let mut out = Vec::new();
        for (monomial, c) in q.terms() {
            let degree = monomial.exponents()[variable] as usize;
            if monomial.total_degree() != degree as u64 {
                return None;
            }
            if out.len() <= degree {
                out.resize(degree + 1, Rational::ZERO);
            }
            out[degree] = c.clone();
        }
        Some(out)
    }

    /// The coefficients of 1, x, and x² in `q`; `None` for another degree.
    pub(in crate::lean::solutions) fn quadratic(
        &self,
        q: &Q,
        x: &Binding,
    ) -> Result<Option<[Q; 3]>, Error> {
        let Some(variable) = x
            .polynomial
            .terms()
            .first()
            .and_then(|(m, _)| m.exponents().iter().position(|&d| d == 1))
        else {
            return Ok(None);
        };
        let mut parts = [Vec::new(), Vec::new(), Vec::new()];
        for (monomial, c) in q.terms() {
            let degree = monomial.exponents()[variable] as usize;
            let Some(part) = parts.get_mut(degree) else {
                return Ok(None);
            };
            part.push((monomial.with_exponent(variable, 0), c.clone()));
        }
        let mut out = Vec::with_capacity(3);
        for part in parts {
            match proposal(Q::new(
                VARIABLES,
                MonomialOrder::GradedReverseLexicographic,
                part,
                self.run(),
            ))? {
                Some(q) => out.push(q),
                None => return Ok(None),
            }
        }
        Ok(<[Q; 3]>::try_from(out).ok().filter(|p| !p[2].is_zero()))
    }
}

/// A tactic for `conj e = e`, from hypotheses that say so of its parts.
fn conjugation(real: &[String]) -> String {
    let mut list = String::new();
    for name in real {
        list.push_str(", ");
        list.push_str(name);
    }
    format!(
        "(try simp only [{POWERS}]) <;> simp only [map_add, map_sub, map_mul, map_pow, map_inv₀, map_neg, map_div₀, map_one, map_zero, map_ofNat, Complex.conj_ofReal{list}]"
    )
}

fn imaginary_part(conjugate: &str) -> String {
    format!("(rw [← Complex.conj_eq_iff_im]; {conjugate})")
}

/// A proof that the Lean term `text` of real symbols and numbers is real.
pub(in crate::lean::solutions) fn real_term(text: &str) -> String {
    format!("(by {} : {text}.im = 0)", imaginary_part(&conjugation(&[])))
}
