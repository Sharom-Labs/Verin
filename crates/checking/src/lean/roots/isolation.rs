//! The ordered list is certified as a complete splitting with multiplicity,
//! not just a collection of roots. Each distinct value also has an
//! independent isolating interval/rectangle proof.
use super::*;
use std::fmt::Write;
type Facts = Vec<(String, String)>;
fn sturm(ctx: &Ctx<'_>, p: &P) -> Result<String, Error> {
    let mut chain = vec![p.clone(), p.derivative(ctx.run())?];
    let mut quotients = vec![];
    while !chain.last().unwrap().is_zero() {
        let n = chain.len();
        let (quot, r) = chain[n - 2]
            .divide_with_remainder(&chain[n - 1], ctx.run())
            .map_err(|_| unsupported("Sturm division"))?;
        quotients.push(poly(&quot.negate(), "ℝ"));
        chain.push(r.negate());
    }
    chain.pop();
    let polys = chain.iter().map(|p| poly(p, "ℝ")).collect::<Vec<_>>();
    let mut out = format!(
        "have der : Polynomial.derivative {} = {} := by simp <;> ({ID})\nrw [der]\nrefine ⟨[{}],?_,?_⟩\n",
        polys[0],
        polys[1],
        polys.join(", ")
    );
    for (i, t) in polys.iter().enumerate() {
        writeln!(
            out,
            "have d{i} : {t}.degree = {} := by compute_degree!
have n{i} : {t} ≠ 0 := by intro z; rw [z,Polynomial.degree_zero] at d{i}; contradiction",
            chain[i].degree().unwrap()
        )
        .unwrap();
    }
    for (i, u) in quotients.iter().enumerate() {
        let j = i + 1;
        let k = i + 2;
        let (r, smaller) = if k == chain.len() {
            (
                "0",
                format!("rw [d{j}, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _"),
            )
        } else {
            (polys[k].as_str(), format!("rw [d{k},d{j}]; decide"))
        };
        writeln!(
            out,
            "refine .step (r := {r}) n{i} n{j} 1 zero_lt_one ⟨{u}, by {ID}⟩ (by {smaller}) ?_"
        )
        .unwrap();
    }
    writeln!(
        out,
        "exact .last n{}\nnorm_num [List.signVariations,Verin.Replay.sign] <;> decide",
        polys.len() - 1
    )
    .unwrap();
    Ok(out)
}
struct Entry {
    index: usize,
    p: P,
    area: Vec<Rational>,
    multiplicity: usize,
    value: Option<Expr>,
}
/// A payload index or count: nonnegative, else refused (never a panic).
fn natural(ctx: &Ctx<'_>, e: Expr) -> Result<usize, Error> {
    usize::try_from(integer(ctx, e)?).map_err(|_| unsupported("negative root index"))
}
fn entries(ctx: &Ctx<'_>, p: &[Expr]) -> Result<Vec<Entry>, Error> {
    let &[_, selection, values, order, ref factors @ .., _, _] = p else {
        return Err(unsupported("root isolation payload"));
    };
    let mut entries = vec![];
    for &pair in tuple(ctx, order)? {
        let &[factor, index] = tuple(ctx, pair)? else {
            return Err(unsupported("root order entry"));
        };
        let index = natural(ctx, index)?;
        let factor = factors
            .get(natural(ctx, factor)?)
            .ok_or_else(|| unsupported("root order names a missing factor"))?;
        let f = tuple(ctx, *factor)?;
        let &[lambda, multiplicity, ref boxes @ ..] = f else {
            return Err(unsupported("root factor"));
        };
        let bounds = tuple(
            ctx,
            *boxes
                .get(index)
                .ok_or_else(|| unsupported("root order names a missing box"))?,
        )?;
        let area = bounds
            .iter()
            .map(|&e| number(ctx, e)?.ok_or_else(|| unsupported("irrational endpoint")))
            .collect::<Result<_, _>>()?;
        entries.push(Entry {
            index,
            p: polynomial(ctx, lambda)?,
            area,
            multiplicity: natural(ctx, multiplicity)?,
            value: None,
        });
    }
    let choice = integer(ctx, selection)?;
    if choice < -2 {
        return Err(unsupported("root selection"));
    }
    let mut values = tuple(ctx, values)?.iter();
    let mut k = 0;
    for t in &mut entries {
        for _ in 0..t.multiplicity {
            if choice == -1 || (choice == -2 && t.area.len() == 2) || choice == k {
                let &v = values
                    .next()
                    .ok_or_else(|| unsupported("missing root value"))?;
                if t.value.is_some_and(|old| old != v) {
                    return Err(unsupported("different representatives of a repeated root"));
                }
                t.value = Some(v);
            }
            k += 1;
        }
    }
    if values.next().is_some() {
        return Err(unsupported("more root values than selected roots"));
    }
    Ok(entries)
}
fn interval(ctx: &Ctx<'_>, entry: &Entry, facts: &mut Facts) -> Result<(), Error> {
    let (a, b) = (q(&entry.area[0]), q(&entry.area[1]));
    let p = poly(&entry.p, "ℝ");
    let cond = |y: &str| format!("{y} ∈ Set.Icc ({a} : ℝ) {b} ∧ {p}.eval {y} = 0");
    let proof = if a == b {
        "left; norm_num".into()
    } else {
        format!(
            "right\nrefine ⟨by norm_num,by norm_num,by norm_num,?_⟩\n{}",
            sturm(ctx, &entry.p)?
        )
    };
    facts.push((
        format!("∃! y, {}", cond("y")),
        format!("apply Verin.Rules.realRootIsolationCertificate\n{proof}"),
    ));
    Ok(())
}
fn real(ctx: &Ctx<'_>, entry: &Entry, x: &str, v: &Values, facts: &mut Facts) -> Result<(), Error> {
    interval(ctx, entry, facts)?;
    let (a, b) = (q(&entry.area[0]), q(&entry.area[1]));
    let p = poly(&entry.p, "ℝ");
    let cond = |y: &str| format!("{y} ∈ Set.Icc ({a} : ℝ) {b} ∧ {p}.eval {y} = 0");
    facts.push((
        cond(x),
        format!("refine ⟨⟨?_,?_⟩,?_⟩\nall_goals {}", v.arithmetic()),
    ));
    Ok(())
}
fn complex(entry: &Entry, x: &str, v: &Values, facts: &mut Facts) -> Result<usize, Error> {
    if entry.p.degree() != Some(2) || entry.p.leading_coefficient() != Rational::ONE {
        return Err(unsupported(
            "winding for non-monic or higher degree factors",
        ));
    }
    let endpoints = entry.area.iter().map(q).collect::<Vec<_>>().join(" ");
    let rect = format!("(Verin.Theory.Winding.Rect.mk {endpoints} (by norm_num) (by norm_num))");
    let poly = format!(
        "(Verin.Replay.quad {} {})",
        q(&entry.p.coefficient(1)),
        q(&entry.p.coefficient(0))
    );
    facts.push((format!("∃! z, {rect}.inside z ∧ {poly}.eval z = 0"),"apply Verin.Replay.rectangle <;> norm_num [Verin.Replay.horizontal,Verin.Replay.vertical,Verin.Replay.jump]".into()));
    facts.push((
        format!("{rect}.inside {x}"),
        format!(
            "unfold Verin.Theory.Winding.Rect.inside\nrefine ⟨?_,?_,?_,?_⟩\nall_goals {}",
            v.arithmetic()
        ),
    ));
    let i = facts.len();
    facts.push((
        format!("{poly}.eval {x} = 0"),
        format!("unfold Verin.Replay.quad; {EVAL}"),
    ));
    Ok(i)
}
// For an indexed or real-only selection the payload omits some values.
// Supply the missing linear/quadratic witnesses. Their equations, boxes,
// order and the full splitting identity are checked just as for returned values.
fn witness(ctx: &Ctx<'_>, e: &Entry) -> Result<Expr, Error> {
    if let Some(x) = e.value {
        return Ok(x);
    }
    let c = |i| e.p.coefficient(i);
    let run = ctx.run();
    let num = |k| Rational::from_integer(verin_kernel::Integer::from_i64(k));
    match e.p.degree() {
        Some(1) => ctx.rational(c(0).negate().divide(&c(1), run)?),
        Some(2) => {
            let d = c(1)
                .multiply(&c(1), run)?
                .subtract(&num(4).multiply(&c(2), run)?.multiply(&c(0), run)?, run)?;
            let scale = num(if e.index == 0 { -1 } else { 1 })
                .divide(&num(2).multiply(&c(2), run)?, run)?;
            let mid = c(1).negate().divide(&num(2).multiply(&c(2), run)?, run)?;
            let sqrt = ctx.power(ctx.rational(d)?, ctx.rational(num(2).reciprocal()?)?)?;
            ctx.add(
                ctx.rational(mid)?,
                ctx.multiply(ctx.rational(scale)?, sqrt)?,
            )
        }
        _ => Err(unsupported("unselected higher-degree root")),
    }
}
/// The root index `j` of a listed formal root `root(p, j)` of `p`.
fn root_index(ctx: &Ctx<'_>, p: &P, value: Expr, count: usize) -> Result<usize, Error> {
    let NodeView::Call {
        function,
        arguments: &[lambda, j],
    } = ctx.view(value)?
    else {
        return Err(unsupported("explicit and formal root mixture"));
    };
    if Some(function) != ctx.registry().function("root") {
        return Err(unsupported("explicit and formal root mixture"));
    }
    if polynomial(ctx, lambda)? != *p {
        return Err(unsupported("a formal root of another polynomial"));
    }
    let j = natural(ctx, j)?;
    if j >= count {
        return Err(unsupported("formal root index out of range"));
    }
    Ok(j)
}
// A formal root node is the indexed member of the ordered list, not a
// free constant satisfying a polynomial equation. Every coordinate is
// pinned by a unique box; the multiset equality proves completeness. The
// listed values enter the statement by their root indices: `root(p, j)`
// is `y{j}`, and the list must be the selected part of the ascending one.
fn real_nodes(
    ctx: &Ctx<'_>,
    p: &P,
    es: &[Entry],
    choice: i64,
    input_fact: (String, String),
) -> Result<LeanClaim, Error> {
    let mut facts = vec![];
    let mut names = vec![];
    let mut conditions = vec![];
    let mut proof = String::new();
    let f = poly(p, "ℝ");
    // (position in the ascending list, root index of the listed value)
    let mut listed = vec![];
    for (i, e) in es.iter().enumerate() {
        if e.multiplicity != 1 || e.p != *p || e.index != i || e.area.len() != 2 {
            return Err(unsupported("mixed or multiple formal roots"));
        }
        if let Some(x) = e.value {
            listed.push((i, root_index(ctx, p, x, es.len())?));
        }
        interval(ctx, e, &mut facts)?;
        names.push(format!("y{i}"));
        conditions.push(format!(
            "y{i} ∈ Set.Icc ({} : ℝ) {}",
            q(&e.area[0]),
            q(&e.area[1])
        ));
        writeln!(
            proof,
            "obtain ⟨y{i},⟨box{i},z{i}⟩,_⟩ := fact{i}
have hi{i} : y{i} < {} := lt_of_le_of_ne box{i}.2 (by intro h; rw [h] at z{i}; norm_num at z{i})",
            q(&e.area[1])
        )
        .unwrap();
    }
    let list = format!("[{}]", names.join(", "));
    let asc = format!("{list}.Pairwise (· < ·)");
    writeln!(proof,"have asc : {asc} := by
  simp only [Set.mem_Icc] at *
  simp [List.pairwise_cons]; (repeat' apply And.intro) <;> linarith
have deg : {f}.natDegree = {list}.length := by simp only [List.length_cons,List.length_nil]; compute_degree!
have nz : {f} ≠ 0 := by intro h; rw [h] at deg; simp at deg
have complete := Verin.Replay.complete nz deg asc (by
  intro u hu
  simp only [List.mem_cons,List.not_mem_nil] at hu
  rcases hu with {} | h
  {}contradiction)",
        vec!["rfl";es.len()].join(" | "),
        (0..es.len()).map(|i|format!("exact z{i}; ")).collect::<String>()).unwrap();
    let mut witnesses = names.clone();
    witnesses.extend((0..es.len()).map(|i| format!("box{i}")));
    if choice >= 0 {
        let &[(position, j)] = listed.as_slice() else {
            return Err(unsupported("one selected root"));
        };
        if position as i64 != choice {
            return Err(unsupported("the selected root is not the listed one"));
        }
        conditions.push(format!("{list}[{choice}]? = some y{j}"));
    } else {
        let values: Vec<String> = listed.iter().map(|(_, j)| format!("y{j}")).collect();
        let selected: Vec<String> = listed.iter().map(|(i, _)| format!("y{i}")).collect();
        conditions.push(format!(
            "[{}] = [{}]",
            values.join(", "),
            selected.join(", ")
        ));
    }
    witnesses.push("rfl".into());
    writeln!(proof, "exact ⟨{},asc,complete⟩", witnesses.join(", ")).unwrap();
    facts.push((
        format!(
            "∃ {} : ℝ, {} ∧ {asc} ∧ ({list} : Multiset ℝ) = {f}.roots ∧ {f}.Splits",
            names.join(" "),
            conditions.join(" ∧ ")
        ),
        proof,
    ));
    facts.push(input_fact);
    Ok(script(facts))
}

// Render the actual input, not its coefficients or an expanded surrogate.
// Restrict replay to total polynomials; the exact checker separately checks
// the primitive input, and Lean checks proportionality by a ring proof.
fn polynomial_term(ctx: &Ctx<'_>, e: Expr, x: Expr) -> Result<String, Error> {
    ctx.check()?;
    if e == x {
        return Ok("z".into());
    }
    if let Some(n) = number(ctx, e)? {
        return Ok(format!("({} : ℂ)", q(&n)));
    }
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(e)?
    else {
        return Err(unsupported("non-polynomial root input"));
    };
    let is = |b: BuiltinFunction| function == b.id();
    if is(BuiltinFunction::Add) || is(BuiltinFunction::Multiply) {
        let op = if is(BuiltinFunction::Add) {
            " + "
        } else {
            " * "
        };
        let terms = arguments
            .iter()
            .map(|e| polynomial_term(ctx, *e, x))
            .collect::<Result<Vec<_>, _>>()?;
        return Ok(format!("({})", terms.join(op)));
    }
    if is(BuiltinFunction::Power)
        && let &[base, exponent] = arguments
        && let Some(p) = number(ctx, exponent)?
        && p.is_integer()
        && let Some(n) = p.numerator().to_i64()
        && n >= 0
    {
        return Ok(format!("({} ^ {n})", polynomial_term(ctx, base, x)?));
    }
    Err(unsupported("non-polynomial root input"))
}

pub(super) fn claim(ctx: &Ctx<'_>, payload: &[Expr]) -> Result<LeanClaim, Error> {
    let es = entries(ctx, payload)?;
    let p = polynomial(ctx, payload[0])?;
    let &[.., original, variable] = payload else {
        return Err(unsupported("missing root input"));
    };
    super::super::terms::require_scalar_variable(ctx, variable)?;
    let read = crate::checkers::roots::reading::read_rational_polynomial(ctx, original, variable)?
        .ok_or_else(|| unsupported("non-polynomial root input"))?;
    let scale = read
        .leading_coefficient()
        .divide(&p.leading_coefficient(), ctx.run())?;
    let term = polynomial_term(ctx, original, variable)?;
    let scale = q(&scale);
    let input_fact = (
        format!(
            "({scale} : ℂ) ≠ 0 ∧ ∀ z : ℂ, {term} = ({scale} : ℂ) * {}.eval z",
            poly(&p, "ℂ")
        ),
        format!("refine ⟨by norm_num, ?_⟩; intro z; {EVAL}"),
    );
    if es.iter().any(|e| e.p.degree() > Some(2)) {
        return real_nodes(ctx, &p, &es, integer(ctx, payload[1])?, input_fact);
    }
    let mut v = Values::default();
    let mut facts = vec![];
    let mut product = q(&p.leading_coefficient());
    let mut previous: Option<(String, Option<usize>, P)> = None;
    let mut ordered = vec![];
    let mut real_values = vec![];
    for e in &es {
        let real_box = e.area.len() == 2;
        let value = witness(ctx, e)?;
        let t = v.value(ctx, value, real_box)?;
        let (z, fact) = if real_box {
            let x = format!("({t} : ℝ)");
            real(ctx, e, &x, &v, &mut facts)?;
            (format!("({x} : ℂ)"), None)
        } else {
            let z = format!("({t} : ℂ)");
            let fact = complex(e, &z, &v, &mut facts)?;
            (z, Some(fact))
        };
        write!(product, " * (z - {z})^{}", e.multiplicity).unwrap();
        if let Some((prev, i, old)) = previous {
            let (prop, tactic) = match (i, fact) {
                (None, None) => (format!("{prev}.re < {z}.re"), v.arithmetic()),
                (None, Some(_)) => (format!("{prev}.im = 0 ∧ {z}.im ≠ 0"), v.arithmetic()),
                (Some(_), None) => return Err(unsupported("real root after complex one")),
                (Some(_), Some(_)) if old == e.p => (
                    format!("{prev}.re = {z}.re ∧ {prev}.im < 0 ∧ {prev}.im = -{z}.im"),
                    v.arithmetic(),
                ),
                (Some(i), Some(j)) if old.coefficient(1) == e.p.coefficient(1) => {
                    let sep = q(&e.area[2].abs().min(e.area[3].abs()));
                    (
                        format!("{prev}.re = {z}.re ∧ |{prev}.im| < |{z}.im|"),
                        format!(
                            "refine Verin.Replay.tie fact{i} fact{j} ?_ ?_ ⟨{sep},?_,?_⟩\nall_goals {}",
                            v.arithmetic()
                        ),
                    )
                }
                _ => (format!("{prev}.re < {z}.re"), v.arithmetic()),
            };
            facts.push((prop, tactic));
        }
        for _ in 0..e.multiplicity {
            ordered.push(z.clone());
            if real_box {
                real_values.push(z.clone())
            }
        }
        previous = Some((z, fact, e.p.clone()));
    }
    facts.push((
        format!("∀ z : ℂ, {}.eval z = {product}", poly(&p, "ℂ")),
        format!("intro z; {EVAL}"),
    ));
    let index = integer(ctx, payload[1])?;
    let list = format!("([{}] : List ℂ)", ordered.join(", "));
    if index >= 0 {
        let v = usize::try_from(index)
            .ok()
            .and_then(|i| ordered.get(i))
            .ok_or_else(|| unsupported("root index out of range"))?;
        facts.push((format!("{list}[{index}]? = some {v}"), "rfl".into()));
    } else if index == -2 {
        facts.push((
            format!(
                "{list}.filter (fun z => z.im = 0) = [{}]",
                real_values.join(", ")
            ),
            "norm_num [List.filter]".into(),
        ));
    }
    facts.push(input_fact);
    Ok(script(facts))
}
