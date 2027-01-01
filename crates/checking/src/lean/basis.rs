//! Replay the rational checker with explicit head cancellations. Only the
//! choice of witnesses is done in Rust. Lean checks each sparse term, order
//! comparison, multiply-back, normality test and reduction step.
use super::polynomial::{binds, tuple};
use super::terms::{require_parameter, unsupported};
use crate::checkers::polynomial::groebner::{
    GROEBNER_BASIS, POLYNOMIAL_REDUCTION, Reader,
    terms::{Order, Terms, coprime, divides, s_polynomial},
};
use std::fmt::Write;
use verin_kernel::{BuiltinFunction, Certificate, Ctx, Error, Expr, NodeView, Rational};
use verin_lean::LeanClaim;

fn exponent(d: &[u32]) -> String {
    let mut a = format!("(0 : Fin {} →₀ ℕ)", d.len());
    for (i, &e) in d.iter().enumerate() {
        if e != 0 {
            write!(a, " + Finsupp.single ({i} : Fin {}) {e}", d.len()).unwrap();
        }
    }
    format!("({a})")
}
fn rat(a: &Rational) -> String {
    format!("({} / {} : ℚ)", a.numerator(), a.denominator())
}
fn poly(p: &Terms) -> String {
    p.list
        .iter()
        .rev()
        .map(|(d, q)| format!("(MvPolynomial.monomial {} {})", exponent(d), rat(&q.real)))
        .reduce(|tail, t| format!("({t} + {tail})"))
        .unwrap_or_else(|| "0".into())
}
fn index(a: &[u32], b: &[u32]) -> usize {
    a.iter().zip(b).position(|(x, y)| x != y).unwrap_or(0)
}
const NUM: &str = "norm_num [Finsupp.single_apply, Finsupp.sup_apply, Finsupp.tsub_apply]";
fn less(o: Order, a: &[u32], b: &[u32]) -> String {
    let lex = format!(
        "exact Verin.Replay.lexLt {} (by intro j; fin_cases j <;> {NUM}) (by {NUM})",
        index(a, b)
    );
    match o {
        Order::Lexicographic => lex,
        Order::GradedLexicographic => {
            let deg = |d: &[u32]| d.iter().map(|&v| v as u64).sum::<u64>();
            let tail = if deg(a) < deg(b) {
                "left; norm_num".into()
            } else {
                format!("right; refine ⟨by norm_num, ?_⟩; apply MonomialOrder.lex_lt_iff.mp; {lex}")
            };
            format!("rw [MonomialOrder.degLex_lt_iff, Finsupp.DegLex.lt_iff]; {tail}")
        }
        Order::GradedReverseLexicographic => {
            let k = (0..a.len())
                .find(|&i| {
                    a[..a.len() - i]
                        .iter()
                        .zip(b)
                        .map(|(&x, &y)| i64::from(x) - i64::from(y))
                        .sum::<i64>()
                        != 0
                })
                .unwrap_or(0);
            let simp =
                "norm_num [Verin.Replay.prefixSum, Finset.sum_range_succ, Finsupp.single_apply]";
            format!(
                "exact Verin.Replay.grevLt {k} (by intro j; fin_cases j <;> {simp}) (by {simp})"
            )
        }
    }
}
fn head(o: Order, p: &Terms) -> String {
    let mut proof = "(Verin.Replay.single _ _ (by norm_num))".to_string();
    for w in p.list.windows(2).rev() {
        let lt = less(o, &w[1].0, &w[0].0);
        proof = format!(
            "(Verin.Replay.cons (e := {}) (b := {}) (by norm_num) {proof} (by {lt}))",
            exponent(&w[1].0),
            rat(&w[1].1.real)
        );
    }
    proof
}
fn avoid(p: &Terms, d: &[u32]) -> Result<String, Error> {
    let mut tail = None;
    for (e, _) in p.list.iter().rev() {
        let i = d
            .iter()
            .zip(e)
            .position(|(a, b)| a > b)
            .ok_or_else(|| unsupported("a reducible term"))?;
        let a = format!("(Verin.Replay.avoidSingle {i} (by {NUM}))");
        tail = Some(match tail {
            None => a,
            Some(t) => format!("(Verin.Replay.avoidAdd {a} {t})"),
        });
    }
    Ok(tail.unwrap_or_else(|| "(by simp [Verin.Replay.Avoid,r])".into()))
}
fn nested(items: Vec<String>) -> String {
    items
        .into_iter()
        .rev()
        .fold("trivial".to_string(), |t, x| format!("⟨{x}, {t}⟩"))
}
fn all(name: &str, items: Vec<String>) -> String {
    let proof = nested(items);
    format!(
        "(by simp only [{name}, Finset.forall_mem_insert, Finset.notMem_empty, IsEmpty.forall_iff, forall_const]; exact {proof})"
    )
}
fn combo(q: &[Terms], prefix: &str) -> String {
    q.iter()
        .enumerate()
        .map(|(i, t)| format!("(Verin.Replay.oneTerm {} mem{prefix}{i})", poly(t)))
        .reduce(|a, b| format!("(Verin.Replay.plus {a} {b})"))
        .unwrap()
}
const RING: &str = "simp only [MvPolynomial.monomial_add_single, MvPolynomial.monomial_zero']; apply MvPolynomial.funext; intro v; simp only [map_add, map_mul, map_sub, map_pow, map_zero, map_one, MvPolynomial.eval_C, MvPolynomial.eval_X] <;> ring1";
struct Script<'a, 'w> {
    ctx: &'a Ctx<'w>,
    order: Order,
    basis: Vec<Terms>,
    proof: String,
    unfold: String,
}
impl Script<'_, '_> {
    fn trace(&mut self, label: &str, mut p: Terms) -> Result<(), Error> {
        let mut steps = vec![];
        while let Some((d, a)) = p.leading() {
            self.ctx.check()?;
            if steps.len() >= 128 {
                return Err(unsupported("a long basis trace"));
            }
            let (i, g) = self
                .basis
                .iter()
                .enumerate()
                .find(|(_, g)| divides(&g.list[0].0, d))
                .ok_or_else(|| unsupported("nonzero remainder in basis trace"))?;
            let (e, b) = &g.list[0];
            let s: Vec<_> = d.iter().zip(e).map(|(x, y)| x - y).collect();
            let factor = a.divide(b, self.ctx.run())?.negate();
            let next = p.add_multiple(&factor, &s, g, self.order, self.ctx)?;
            steps.push((p, i, s));
            p = next;
        }
        for (j, (p, i, s)) in steps.iter().enumerate().rev() {
            let next = if j + 1 == steps.len() {
                "Verin.Theory.Groebner.ReducesToZero.done".into()
            } else {
                format!("{label}{}", j + 1)
            };
            let (d, a) = &p.list[0];
            writeln!(
                self.proof,
                "  have {label}{j} : Verin.Theory.Groebner.ReducesToZero m G {} := by
    have hp : Verin.Replay.Head m {} {} {} := {}
    exact Verin.Replay.step (s := {}) hp hg{i} memg{i}
      (by rw [Finsupp.le_def]; intro k; fin_cases k <;> {NUM})
      (by ext k; fin_cases k <;> {NUM})
      (by dsimp only [g{i}]; {RING}) {next}",
                poly(p),
                poly(p),
                exponent(d),
                rat(&a.real),
                head(self.order, p),
                exponent(s)
            )
            .unwrap();
        }
        if steps.is_empty() {
            writeln!(
                self.proof,
                "  have {label}0 : Verin.Theory.Groebner.ReducesToZero m G 0 := .done"
            )
            .unwrap();
        }
        Ok(())
    }
    fn ordered_trace(&mut self, mut p: Terms, result: &Terms) -> Result<(), Error> {
        let mut steps = Vec::new();
        while let Some((d, a)) = p.leading() {
            self.ctx.check()?;
            if steps.len() >= 128 {
                return Err(unsupported("a long ordered division trace"));
            }
            if let Some((i, g)) = self
                .basis
                .iter()
                .enumerate()
                .find(|(_, g)| divides(&g.list[0].0, d))
            {
                let (e, b) = &g.list[0];
                let s = d.iter().zip(e).map(|(x, y)| x - y).collect::<Vec<_>>();
                let factor = a.divide(b, self.ctx.run())?.negate();
                let next = p.add_multiple(&factor, &s, g, self.order, self.ctx)?;
                steps.push((p, Some((i, s))));
                p = next;
            } else {
                let next = Terms {
                    list: p.list[1..].to_vec(),
                };
                steps.push((p, None));
                p = next;
            }
        }
        let mut r = Terms { list: Vec::new() };
        let first = "Verin.Replay.OrderedRemainder";
        writeln!(
            self.proof,
            "  have ordered{} : {first} m ds 0 0 := .done",
            steps.len()
        )
        .unwrap();
        for (j, (p, step)) in steps.iter().enumerate().rev() {
            let (d, a) = &p.list[0];
            let (before, exp, coeff) = (poly(p), exponent(d), rat(&a.real));
            let next = j + 1;
            let no = |i: usize| -> Result<String, Error> {
                let w = self.basis[i].list[0]
                    .0
                    .iter()
                    .zip(d)
                    .position(|(x, y)| x > y)
                    .ok_or_else(|| unsupported("not the first divisor"))?;
                Ok(format!(
                    "(by rw [hg{i}.deg, Finsupp.le_def]; intro h; have hw := h ({w} : Fin {}); {NUM} at hw)",
                    d.len()
                ))
            };
            let tactic = if let Some((i, s)) = step {
                let mut pick = format!(
                    "(Verin.Replay.FirstDivisor.here (by simpa only [hg{i}.deg] using (show {} ≤ {exp} from Finsupp.le_def.mpr (by intro k; fin_cases k <;> {NUM}))))",
                    exponent(&self.basis[*i].list[0].0)
                );
                for prev in (0..*i).rev() {
                    pick = format!("(Verin.Replay.FirstDivisor.skip {} {pick})", no(prev)?);
                }
                format!(
                    "    exact Verin.Replay.OrderedRemainder.cancel hp hg{i} (by exact {pick})
      (show {exp} - {} = {} by apply Finsupp.ext; intro k; fin_cases k <;> {NUM})
      (by dsimp only [g{i}]; {RING}) ordered{next}",
                    exponent(&self.basis[*i].list[0].0),
                    exponent(s)
                )
            } else {
                let failures = nested((0..self.basis.len()).map(no).collect::<Result<_, _>>()?);
                r.list.insert(0, (d.clone(), a.clone()));
                format!("    exact Verin.Replay.OrderedRemainder.move hp
      (by simp only [ds, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, forall_const]; exact {failures})
      (by {RING}) (by {RING}) ordered{next}")
            };
            writeln!(
                self.proof,
                "  have ordered{j} : {first} m ds {before} {} := by
    have hp : Verin.Replay.Head m {before} {exp} {coeff} := {}
{tactic}",
                poly(&r),
                head(self.order, p)
            )
            .unwrap();
        }
        if &r != result {
            return Err(unsupported(
                "the ordered division did not yield this remainder",
            ));
        }
        Ok(())
    }
    fn basis(&mut self, inputs: &[Terms], rows: &[Vec<Terms>]) -> Result<(), Error> {
        for (i, f) in inputs.iter().enumerate() {
            self.trace(&format!("input{i}_"), f.clone())?;
        }
        let n = self.basis.len();
        let mut reduced = vec![];
        let mut pairs = vec![];
        for (i, row) in rows.iter().enumerate() {
            let mut red = vec![];
            let mut pair = vec![];
            for j in 0..n {
                if i == j {
                    red.push("(fun h => (h rfl).elim)".into());
                    pair.push("(fun h => (h rfl).elim)".into());
                    continue;
                }
                let (f, g) = (&self.basis[i], &self.basis[j]);
                let (d, e) = (&f.list[0].0, &g.list[0].0);
                red.push(format!(
                    "(by intro _; rw [hg{j}.deg]; exact {})",
                    avoid(f, e)?
                ));
                if coprime(d, e) {
                    pair.push(format!("(by rintro _ ⟨k,h,k'⟩; rw [hg{i}.deg] at h; rw [hg{j}.deg] at k'; fin_cases k <;> first | (norm_num [Finsupp.single_apply] at h; done) | norm_num [Finsupp.single_apply] at k')"));
                    continue;
                }
                if i < j {
                    let s = s_polynomial(f, g, self.order, self.ctx)?;
                    let left: Vec<_> = d.iter().zip(e).map(|(x, y)| y.saturating_sub(*x)).collect();
                    let right: Vec<_> =
                        e.iter().zip(d).map(|(x, y)| y.saturating_sub(*x)).collect();
                    let label = format!("pair{i}_{j}_");
                    self.trace(&label, s.clone())?;
                    writeln!(self.proof,"  have {label}eq : Verin.Theory.Groebner.sPolynomial m g{i} g{j} = {} := by
    rw [Verin.Replay.pair (s := {}) (t := {}) hg{i} hg{j} (by ext k; fin_cases k <;> {NUM}) (by ext k; fin_cases k <;> {NUM})]
    dsimp only [g{i},g{j}]; {RING}
  rw [← {label}eq] at {label}0",poly(&s),exponent(&left),exponent(&right)).unwrap();
                }
                let (a, b, side) = if i < j { (i, j, "inl") } else { (j, i, "inr") };
                pair.push(format!("(fun _ _ => Or.{side} pair{a}_{b}_0)"));
            }
            pairs.push(nested(pair));
            reduced.push(nested(red));
            writeln!(
                self.proof,
                "  have co{i} : Verin.Replay.Combo F g{i} := by
    have t := {}
    convert t using 1
    dsimp only [{}]; {RING}",
                combo(row, "f"),
                self.unfold
            )
            .unwrap();
        }
        let seq = |prefix: &str, suffix: &str, n: usize| {
            (0..n).map(|i| format!("{prefix}{i}{suffix}")).collect()
        };
        writeln!(
            self.proof,
            "  have basis : Verin.Rules.CheckedBasis m F G := by
    refine ⟨{}, ?_, {}, {}, {}⟩
    unfold Verin.Theory.Groebner.Reduced
    simp only [Finset.mem_coe]
    exact {}",
            all("G", seq("hg", ".nz", n)),
            all("F", seq("input", "_0", inputs.len())),
            all("G", seq("co", "", n)),
            all("G", pairs),
            all("G", reduced)
        )
        .unwrap();
        Ok(())
    }
}
fn code(ctx: &Ctx<'_>, e: Expr) -> Result<i64, Error> {
    if let NodeView::Integer(i) = ctx.view(e)?
        && let Some(k) = i.to_i64()
    {
        return Ok(k);
    }
    Err(unsupported("non-integer order or modulus"))
}
/// The theorem is about polynomials with rational coefficients, not about
/// values. It has no premise that could fail; guards are refused.
pub(super) fn claim(ctx: &Ctx<'_>, c: &Certificate) -> Result<LeanClaim, Error> {
    let kind = |k| ctx.registry().certificate_kind(k) == Some(c.kind);
    let (f, v, o, g, rows, div) = match *c.payload.as_slice() {
        [f, v, o, m, g, rows] if kind(GROEBNER_BASIS) && code(ctx, m)? == 0 => {
            binds(ctx, c, &[f, v, g])?;
            (f, v, o, g, Some(rows), None)
        }
        [p, g, v, o, m, r, q] if kind(POLYNOMIAL_REDUCTION) && code(ctx, m)? == 0 => {
            binds(ctx, c, &[p, g, v, r])?;
            (g, v, o, g, None, Some((p, r, q)))
        }
        [p, f, v, o, g, rows, r, q]
            if kind(crate::checkers::polynomial::groebner::IDEAL_MEMBERSHIP) =>
        {
            // The boolean is checked against the independently read remainder
            // below, before stating membership or nonmembership in Lean.
            (f, v, o, g, Some(rows), Some((p, r, q)))
        }
        _ => {
            return Err(unsupported(
                "expected a complete rational basis or reduction",
            ));
        }
    };
    let order = Order::from_code(code(ctx, o)?).ok_or_else(|| unsupported("monomial order"))?;
    let vars = tuple(ctx, v)?;
    let n = vars.len();
    for (i, &x) in vars.iter().enumerate() {
        require_parameter(ctx, x)?;
        if vars[..i].contains(&x) {
            return Err(unsupported("basis variables must be distinct symbols"));
        }
    }
    let reader =
        Reader::new(ctx, &[], vars, order)?.ok_or_else(|| unsupported("variable order"))?;
    let read = |e| -> Result<Terms, Error> {
        if matches!(ctx.view(e)?, NodeView::Guarded { .. }) {
            return Err(unsupported("guarded polynomial"));
        }
        let t = reader
            .read(ctx, e)?
            .ok_or_else(|| unsupported("non-polynomial term"))?;
        if t.list.iter().any(|(_, q)| !q.imaginary.is_zero()) {
            return Err(unsupported("non-rational coefficient"));
        }
        Ok(t)
    };
    let many = |e| {
        tuple(ctx, e)?
            .iter()
            .copied()
            .map(read)
            .collect::<Result<Vec<_>, Error>>()
    };
    let fs = many(f)?;
    let gs = many(g)?;
    if fs.is_empty() || gs.is_empty() || gs.iter().any(Terms::is_zero) {
        return Err(unsupported("empty inputs or zero divisor"));
    }
    let m = match order {
        Order::Lexicographic => "MonomialOrder.lex",
        Order::GradedLexicographic => "MonomialOrder.degLex",
        Order::GradedReverseLexicographic => "Verin.Replay.grevlex",
    };
    let ty = format!("MvPolynomial (Fin {n}) ℚ");
    let mut defs = vec![(
        "m".to_string(),
        format!("MonomialOrder (Fin {n})"),
        m.to_string(),
    )];
    let mut statement = String::new();

    let mut unfold = vec![];
    let mut mem = String::new();
    for (ps, prefix, set) in [(&fs, "f", "F"), (&gs, "g", "G")] {
        if rows.is_none() && prefix == "f" {
            continue;
        }
        let mut elems = String::new();
        for (i, p) in ps.iter().enumerate() {
            let name = format!("{prefix}{i}");
            defs.push((name.clone(), ty.clone(), poly(p)));
            write!(elems, "insert {name} (").unwrap();
            writeln!(mem, "  have mem{name} : {name} ∈ {set} := by simp [{set}]").unwrap();
            unfold.push(name.clone());
        }
        defs.push((
            set.into(),
            format!("Finset ({ty})"),
            format!("{elems}∅{}", ")".repeat(ps.len())),
        ));
    }
    let mut presentation = vec![];
    let mut checks = vec![];
    let mut sc = Script {
        ctx,
        order,
        basis: gs,
        proof: mem,
        unfold: unfold.join(", "),
    };
    for (i, p) in sc.basis.iter().enumerate() {
        let (d, q) = &p.list[0];
        writeln!(
            sc.proof,
            "  have hg{i} : Verin.Replay.Head m g{i} {} {} := {}",
            exponent(d),
            rat(&q.real),
            head(order, p)
        )
        .unwrap();
    }
    // Presentation is separate from the basis theorem (which is invariant
    // under scaling). Prove the ordering and normalization of these rows.
    if rows.is_some() {
        for (i, g) in sc.basis.iter().enumerate() {
            let a = &g.list[0].1.real;
            // A Gröbner basis over the rationals is claimed as primitive
            // integer polynomials: a monic one with a fractional
            // coefficient is not (R5 in docs/design/checker-extraction.md).
            // A membership certificate's basis may be scaled freely.
            if kind(GROEBNER_BASIS) && g.list.iter().any(|(_, q)| !q.real.is_integer()) {
                return Err(unsupported("nonintegral basis"));
            }
            if a == &Rational::ONE {
                presentation.push(format!("m.leadingCoeff g{i} = 1"));
                checks.push(format!("(by rw [hg{i}.lc]; norm_num)"));
            } else {
                if g.list.iter().any(|(_, q)| !q.real.is_integer()) {
                    return Err(unsupported("nonintegral nonmonic basis"));
                }
                let content = g.list.iter().fold("0".to_string(), |s, (_, q)| {
                    format!("(Nat.gcd ({} : ℤ).natAbs {s})", q.real.numerator())
                });
                presentation.push(format!("(0 < m.leadingCoeff g{i} ∧ {content} = 1)"));
                checks.push(format!("(by rw [hg{i}.lc]; constructor; norm_num; decide)"));
            }
            if i > 0 {
                let j = i - 1;
                presentation.push(format!("m.toSyn (m.degree g{i}) < m.toSyn (m.degree g{j})"));
                checks.push(format!(
                    "(by rw [hg{i}.deg,hg{j}.deg]; {})",
                    less(order, &g.list[0].0, &sc.basis[j].list[0].0)
                ));
            }
        }
    }
    let after_heads = sc.proof.len();
    if let Some(rs) = rows {
        let rows = tuple(ctx, rs)?
            .iter()
            .copied()
            .map(many)
            .collect::<Result<Vec<_>, _>>()?;
        if rows.len() != sc.basis.len() || rows.iter().any(|r| r.len() != fs.len()) {
            return Err(unsupported("wrong cofactor dimensions"));
        }
        sc.basis(&fs, &rows)?;
    }
    if let Some((p, r, q)) = div {
        let remainder = read(r)?;
        if rows.is_some() {
            let head = if remainder.is_zero() {
                BuiltinFunction::True
            } else {
                BuiltinFunction::False
            };
            let answer = ctx.claim_call(head, &[])?;
            binds(ctx, c, &[p, f, v, r, answer])?;
        }
        let (p, r, q) = (read(p)?, remainder, many(q)?);
        if q.len() != sc.basis.len() {
            return Err(unsupported("wrong quotient count"));
        }
        defs.push(("p".into(), ty.clone(), poly(&p)));
        defs.push(("r".into(), ty.clone(), poly(&r)));
        let normal = "∀ a ∈ r.support, ∀ g ∈ G, ¬ m.degree g ≤ a";
        let mut cases = vec![];
        for (i, g) in sc.basis.iter().enumerate() {
            cases.push(format!(
                "(by rw [hg{i}.deg]; exact {})",
                avoid(&r, &g.list[0].0)?
            ));
        }
        writeln!(
            sc.proof,
            "  obtain ⟨q,hq⟩ := {}
  have back : p = r + ∑ g ∈ G, q g * g := by
    rw [← hq]; dsimp only [p,r,{}]; {RING}
  have normal : {normal} := by
    have h : ∀ g ∈ G, Verin.Replay.Avoid (m.degree g) r := {}
    exact fun a ha g hg => h g hg a ha",
            combo(&q, "g"),
            sc.unfold,
            all("G", cases)
        )
        .unwrap();
        if rows.is_some() {
            statement.push_str("    (p ∈ Ideal.span (F : Set _) ↔ r = 0) ∧ ");
            sc.proof.push_str("  have iff_mem := Verin.Rules.idealMembershipCertificate m basis p r q back normal\n");
            if let Some((d, a)) = r.leading() {
                statement.push_str("p ∉ Ideal.span (F : Set _)");
                writeln!(
                    sc.proof,
                    "  have hr : Verin.Replay.Head m r {} {} := {}
  exact ⟨iff_mem,fun h => hr.nz (iff_mem.mp h)⟩",
                    exponent(d),
                    rat(&a.real),
                    head(order, &r)
                )
                .unwrap();
            } else {
                statement.push_str("p ∈ Ideal.span (F : Set _)");
                sc.proof.push_str("  exact ⟨iff_mem,iff_mem.mpr rfl⟩\n");
            }
        } else {
            let list = (0..sc.basis.len())
                .map(|i| format!("g{i}"))
                .collect::<Vec<_>>()
                .join(", ");
            defs.push(("ds".into(), format!("List ({ty})"), format!("[{list}]")));
            sc.ordered_trace(p, &r)?;
            write!(
                statement,
                "    Verin.Replay.OrderedRemainder m ds p r ∧ (∃ q : {ty} → {ty}, p = r + ∑ g ∈ G, q g * g) ∧ ({normal})"
            )
            .unwrap();
            sc.proof.push_str("  exact ⟨ordered0,⟨q,back⟩,normal⟩\n");
        }
    } else {
        statement.push_str(
            "    Ideal.span (F : Set _) = Ideal.span (G : Set _) ∧
    Verin.Theory.Groebner.IsGroebnerBasis m (G : Set _) (Ideal.span (F : Set _)) ∧
    Verin.Theory.Groebner.Reduced m (G : Set _) ∧ (∀ g ∈ G, g ≠ 0)",
        );
        sc.proof.push_str("  have h := Verin.Rules.groebnerBasisCertificate m basis\n  exact ⟨h.1,h.2.1,basis.reduced,basis.nonzero⟩\n");
    }
    if !checks.is_empty() {
        statement = format!("{} ∧ ({statement})", presentation.join(" ∧ "));
        sc.proof.insert_str(
            after_heads,
            &format!("  refine ⟨{}, ?_⟩\n", checks.join(", ")),
        );
    }
    statement = statement.replace("Set _", &format!("Set ({ty})"));
    let mut proof = "  classical\n".to_string();
    for (x, t, v) in &defs {
        writeln!(proof, "  let {x} : {t} := {v}").unwrap();
    }
    writeln!(proof, "  change {}", statement.trim()).unwrap();
    for (x, t, v) in defs.into_iter().rev() {
        statement = format!("((fun ({x} : {t}) => {statement}) ({v}))");
    }
    let statement = format!(":\n    {statement}");
    proof.push_str(&sc.proof);
    Ok(LeanClaim {
        imports: vec!["Verin.Replay.Basis".into()],
        statement,
        proof,
    })
}

/// Disjoint leading monomials prove coprimality even for a proper ideal
/// such as (x,y), where a Bézout combination giving 1 is impossible.
pub(super) fn cofactors(
    ctx: &Ctx<'_>,
    vars: &[Expr],
    payload: &[Expr],
) -> Result<LeanClaim, Error> {
    let order = Order::Lexicographic;
    let n = vars.len();
    let reader =
        Reader::new(ctx, payload, vars, order)?.ok_or_else(|| unsupported("gcd generators"))?;
    let mut ps = vec![];
    for &e in payload {
        ps.push(
            reader
                .read(ctx, e)?
                .ok_or_else(|| unsupported("non-polynomial cofactor"))?,
        );
    }
    let (u, v) = (&ps[3], &ps[4]);
    let (Some((d, a)), Some((e, b))) = (u.leading(), v.leading()) else {
        return Err(unsupported("zero cofactor"));
    };
    if !coprime(d, e) {
        return Err(unsupported(
            "no Bézout witness and overlapping cofactor heads",
        ));
    }
    let printed = ps
        .iter()
        .map(|p| format!("({} : MvPolynomial (Fin {n}) ℚ)", poly(p)))
        .collect::<Vec<_>>();
    let [x, y, g, left, right] = printed.as_slice() else {
        unreachable!()
    };
    let proof = format!(
        "  have l : {x} = {g} * {left} := by {RING}
  have r : {y} = {g} * {right} := by {RING}
  have u : Verin.Replay.Head MonomialOrder.lex {left} {} {} := {}
  have v : Verin.Replay.Head MonomialOrder.lex {right} {} {} := {}
  have prime := Verin.Replay.relativelyPrime u v (by intro i; fin_cases i <;> {NUM})
  refine ⟨⟨_, l⟩, ⟨_, r⟩, ?_⟩
  rw [l,r]
  exact Verin.Replay.greatest prime {g}\n",
        exponent(d),
        rat(&a.real),
        head(order, u),
        exponent(e),
        rat(&b.real),
        head(order, v)
    );
    Ok(LeanClaim {
        imports: vec!["Verin.Replay.Basis".into()],
        statement: format!(":\n    {g} ∣ {x} ∧ {g} ∣ {y} ∧ ∀ k, k ∣ {x} → k ∣ {y} → k ∣ {g}"),
        proof,
    })
}
