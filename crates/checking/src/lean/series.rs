//! Local coordinate replay. `raw` is the input under the change of
//! variable, not its jet. `body * t^shift` is a proposed factorization;
//! Lean checks the identity, every domain guard and every derivative.
use super::{
    polynomial::binds,
    terms::{require_parameter, require_scalar_variable, unsupported},
};
use crate::checkers::{
    derivatives::series::{Path, expansion},
    roots::reading::number,
    witness::is_approached,
};
use verin_kernel::{
    BuiltinFunction as B, Certificate, Ctx, Error, Expr, Integer, NodeView, Rational as Q,
};
use verin_lean::LeanClaim;

mod leading;
pub(super) use leading::limit;
fn int(n: i64) -> Q {
    Q::from_integer(Integer::from_i64(n))
}
fn scalar(q: &Q) -> String {
    if q.is_integer() {
        format!("({})", q.numerator())
    } else {
        format!("({} / {})", q.numerator(), q.denominator())
    }
}
fn whole(q: &Q) -> Result<i64, Error> {
    if q.is_integer()
        && let Some(i) = q.numerator().to_i64()
        && (-64..=64).contains(&i)
    {
        return Ok(i);
    }
    Err(unsupported("nonintegral or large valuation difference"))
}
fn pow(b: &str, n: i64) -> String {
    match n {
        0 => "1".into(),
        1 => b.into(),
        -1 => format!("({b})⁻¹"),
        n if n < 0 => format!("(({b})^{})⁻¹", -n),
        _ => format!("({b})^{n}"),
    }
}
fn power(b: &str, q: &Q) -> Result<String, Error> {
    if q.is_integer() {
        Ok(pow(b, whole(q)?))
    } else {
        Ok(format!("({b})^(({} : ℝ) : ℂ)", scalar(q)))
    }
}
struct Form {
    raw: String,
    body: String,
    shift: Q,
}
impl Form {
    fn plain(raw: String) -> Self {
        Self {
            body: raw.clone(),
            raw,
            shift: Q::ZERO,
        }
    }
    fn shifted(&self, ctx: &Ctx<'_>, p: &Q) -> Result<String, Error> {
        let n = whole(&self.shift.subtract(p, ctx.run())?)?;
        if n == 0 {
            return Ok(self.body.clone());
        }
        Ok(format!("({} * {})", self.body, pow("t", n)))
    }
}
struct Script<'a, 'w> {
    ctx: &'a Ctx<'w>,
    path: &'a Path,
    params: Vec<Expr>,
    guards: Vec<String>,
    units: Vec<String>,
    splits: Vec<(String, String)>,
    budget: usize,
}
impl<'a, 'w> Script<'a, 'w> {
    fn new(ctx: &'a Ctx<'w>, path: &'a Path) -> Self {
        Self {
            ctx,
            path,
            params: vec![],
            guards: vec![],
            units: vec![],
            splits: vec![],
            budget: 512,
        }
    }
    fn guard(&mut self, u: &Form) {
        self.guards.push(format!("{} ≠ 0", u.raw));
        if u.body != "1" {
            self.units.push(u.body.clone());
        }
    }
    fn read(&mut self, e: Expr) -> Result<Form, Error> {
        if self.budget == 0 {
            return Err(unsupported("series replay size"));
        }
        self.budget -= 1;
        let ctx = self.ctx;
        if let Some(q) = number(ctx, e)? {
            return Ok(Form::plain(scalar(&q)));
        }
        if e == self.path.x {
            let s = self.path.side;
            let sign = if s < 0 { "-" } else { "" };
            if s.abs() == 2 || self.path.center.is_zero() {
                let n = if s.abs() == 2 { -1 } else { 1 };
                return Ok(Form {
                    raw: format!("({sign}{})", pow("t", n)),
                    body: format!("{sign}1"),
                    shift: int(n),
                });
            }
            return Ok(Form::plain(format!(
                "({} + {sign}t)",
                scalar(&self.path.center)
            )));
        }
        if matches!(ctx.view(e)?, NodeView::Symbol(_)) {
            require_parameter(ctx, e)?;
            let i = self.params.iter().position(|&a| a == e).unwrap_or_else(|| {
                self.params.push(e);
                self.params.len() - 1
            });
            return Ok(Form::plain(format!("b{i}")));
        }
        let NodeView::Call {
            function,
            arguments,
        } = ctx.view(e)?
        else {
            return Err(unsupported("series operand"));
        };
        if function == B::Add.id() || function == B::Multiply.id() {
            let add = function == B::Add.id();
            let us = arguments
                .iter()
                .map(|&a| self.read(a))
                .collect::<Result<Vec<_>, _>>()?;
            let sep = if add { " + " } else { " * " };
            let raw = format!(
                "({})",
                us.iter()
                    .map(|u| u.raw.as_str())
                    .collect::<Vec<_>>()
                    .join(sep)
            );
            if add
                && !self.path.center.is_zero()
                && e == ctx.add(self.path.x, ctx.rational(self.path.center.negate())?)?
            {
                return Ok(Form {
                    raw,
                    shift: Q::ONE,
                    body: if self.path.side < 0 { "-1" } else { "1" }.into(),
                });
            }
            let shift = if add {
                us.iter()
                    .map(|u| u.shift.clone())
                    .min()
                    .ok_or_else(|| unsupported("empty sum"))?
            } else {
                us.iter()
                    .try_fold(Q::ZERO, |v, u| v.add(&u.shift, ctx.run()))?
            };
            let body = us
                .iter()
                .map(|u| {
                    if add {
                        u.shifted(ctx, &shift)
                    } else {
                        Ok(u.body.clone())
                    }
                })
                .collect::<Result<Vec<_>, _>>()?
                .join(sep);
            return Ok(Form {
                raw,
                body: format!("({body})"),
                shift,
            });
        }
        if function == B::Power.id()
            && let &[a, p] = arguments
        {
            let p = number(ctx, p)?.ok_or_else(|| unsupported("variable power"))?;
            let u = self.read(a)?;
            if p.signum() <= 0 || !p.is_integer() {
                self.guard(&u);
            }
            if !p.is_integer() && !u.shift.is_zero() {
                self.split(&u, Some(&p))?;
            }
            return Ok(Form {
                raw: power(&u.raw, &p)?,
                body: power(&u.body, &p)?,
                shift: u.shift.multiply(&p, ctx.run())?,
            });
        }
        let &[a] = arguments else {
            return Err(unsupported("series function"));
        };
        let u = self.read(a)?;
        let name = if function == B::Exp.id() {
            "exp"
        } else if function == B::Sin.id() {
            "sin"
        } else if function == B::Cos.id() {
            "cos"
        } else if function == B::Log.id() {
            self.guard(&u);
            "log"
        } else {
            return Err(unsupported("series function"));
        };
        let raw = format!("(Complex.{name} ({}))", u.raw);
        let body = if name == "log" && u.shift == Q::ONE {
            self.split(&u, None)?;
            format!("(Complex.log t + Complex.log ({}))", u.body)
        } else {
            format!("(Complex.{name} ({}))", u.shifted(ctx, &Q::ZERO)?)
        };
        Ok(Form {
            raw,
            body,
            shift: Q::ZERO,
        })
    }
    fn split(&mut self, u: &Form, p: Option<&Q>) -> Result<(), Error> {
        if u.shift != Q::ONE {
            return Err(unsupported("non-unit branch valuation"));
        }
        if u.body != "1" {
            let name = format!("s{}", self.splits.len());
            let use_rule = match p {
                Some(p) => format!("{name}.2 (({}:ℝ):ℂ)", scalar(p)),
                None => format!("{name}.1"),
            };
            let fact = format!(
                "have {name} := Verin.Rules.seriesSplitNearPositiveAxis (W := fun t => {}) (by apply Verin.Replay.Series.analytic; verin_derivative) (by filter_upwards with t; norm_num) (by norm_num)\n",
                u.body
            );
            self.splits.push((
                fact,
                format!("rw [show {} = t * {} by ring, {use_rule}]", u.raw, u.body),
            ));
        }
        Ok(())
    }
}

const ANALYTIC: &str = "apply Verin.Replay.Series.analytic; verin_derivative";
const NE: &str = "(nhdsWithin (0:ℂ) {0}ᶜ)";
fn imports() -> Vec<String> {
    vec![
        "Verin.Replay.Series".into(),
        "Mathlib.Tactic.FieldSimp".into(),
    ]
}
struct Proof {
    error: String,
    domain: String,
    steps: String,
}
impl Script<'_, '_> {
    fn proof(&self, f: &Form, terms: &[(Q, String)], r: &Q, k: u32) -> Result<Proof, Error> {
        let run = self.ctx.run();
        let p = terms
            .iter()
            .map(|(q, _)| q.clone())
            .fold(f.shift.clone(), Q::min);
        let n = (0..=10)
            .find(|&n| p.add(&int(n), run).is_ok_and(|v| v >= *r))
            .ok_or_else(|| unsupported("more than ten analytic derivatives"))?;
        let mut raw = vec![f.raw.clone()];
        let mut body = vec![f.shifted(self.ctx, &p)?];
        let mut rewrites = vec![];
        for (q, c) in terms {
            let m = whole(&q.subtract(&p, run)?)?;
            let b = power("t", q)?;
            raw.push(format!("({c} * {b})"));
            body.push(format!("({c} * {})", pow("t", m)));
            if !q.is_integer() && m > 0 {
                rewrites.push(format!("rw [show {b} = {} * t^{m} by rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ ht]; congr 1; norm_num]",power("t",&p)?));
            }
        }
        let error = format!("(fun t : ℂ => {})", raw.join(" - "));
        let residual = body.join(" - ");
        let mut steps = String::new();
        let mut facts = vec!["self_mem_nhdsWithin".to_string()];
        let mut vars = vec!["ht".to_string()];
        for (i, u) in self.units.iter().enumerate() {
            steps.push_str(&format!("have unit{i} := Verin.Replay.Series.unit (a := fun t => {u}) (by {ANALYTIC}) (by norm_num)\n"));
            facts.push(format!("unit{i}"));
            vars.push(format!("h{i}"));
        }
        let domain = if self.guards.is_empty() {
            format!("Filter.Eventually (fun t : ℂ => t ≠ 0) {NE}")
        } else {
            format!(
                "Filter.Eventually (fun t : ℂ => t ≠ 0 ∧ {}) {NE}",
                self.guards.join(" ∧ ")
            )
        };
        let filter = |facts: &[String], vars: &[String]| {
            format!(
                "filter_upwards [{}] with t {}\n  change t ≠ 0 at ht\n",
                facts.join(", "),
                vars.join(" ")
            )
        };
        steps.push_str(&format!(
            "have domain : {domain} := by\n  {}  norm_num [ht] <;> grind\n",
            filter(&facts, &vars)
        ));
        for (i, (fact, rewrite)) in self.splits.iter().enumerate() {
            steps.push_str(fact);
            facts.push(format!("s{i}"));
            vars.push(format!("s{i}"));
            rewrites.push(rewrite.clone());
        }
        let norm = if residual.contains("Complex.log t") {
            "(try simp only [Complex.log_one,add_zero,mul_one,one_mul,sub_self]); (try ring_nf); "
        } else {
            ""
        };
        steps.push_str(&format!(
            "have bound : Verin.Rules.SeriesError {error} {} {k} := by\n  ",
            scalar(r)
        ));
        if k > 0 {
            steps.push_str("apply Verin.Rules.seriesWeakenLog _ (Nat.zero_le _)\n  ");
        }
        steps.push_str(&format!(
            "apply Verin.Rules.seriesLocal (n := {n}) (p := {}) (fun t => {residual})
  · {norm}{ANALYTIC}
  · {norm}verin_zeros
  · norm_num
  · {}",
            scalar(&p),
            filter(&facts, &vars).replace("\n  change", "\n    change")
        ));
        for rw in rewrites {
            steps.push_str(&format!("    {rw}\n"));
        }
        steps.push_str(
            "    norm_num [Complex.cpow_neg, Complex.cpow_ofNat] <;> field_simp <;> ring1\n",
        );
        Ok(Proof {
            error,
            domain,
            steps,
        })
    }
}
fn indent(s: &str) -> String {
    format!("  {}\n", s.trim_end().replace('\n', "\n  "))
}
/// The same as [`limit_is_approached`] for the point of an expansion.
pub(super) fn is_near_domain(ctx: &Ctx<'_>, c: &Certificate) -> Result<bool, Error> {
    Ok(match expansion(ctx, &c.payload)? {
        Some(s) => is_approached(ctx, s.path.x, &s.path.center, s.path.side)?,
        None => false,
    })
}
/// Whether the variable's declared domain has numbers on the way to the
/// point of a limit.
pub(super) fn limit_is_approached(ctx: &Ctx<'_>, c: &Certificate) -> Result<bool, Error> {
    let &[_, x, at, side, _] = c.payload.as_slice() else {
        return Ok(false);
    };
    let (center, side) = match (number(ctx, at)?, ctx.view(at)?) {
        (Some(center), _) => (center, number(ctx, side)?.map_or(0, |s| s.signum().into())),
        (None, NodeView::Call { function, .. }) if function == B::NegativeInfinity.id() => {
            (Q::ZERO, -2)
        }
        _ => (Q::ZERO, 2),
    };
    is_approached(ctx, x, &center, side)
}
pub(super) fn claim(ctx: &Ctx<'_>, c: &Certificate) -> Result<LeanClaim, Error> {
    binds(ctx, c, &c.payload)?;
    let s = expansion(ctx, &c.payload)?.ok_or_else(|| unsupported("series header or guards"))?;
    require_scalar_variable(ctx, s.path.x)?;
    let mut script = Script::new(ctx, &s.path);
    if let NodeView::Call {
        function,
        arguments: [base, exponent],
    } = ctx.view(c.payload[0])?
        && function == B::Power.id()
        && *base == s.path.x
        && *exponent == s.path.x
        && s.path.center.is_zero()
        && matches!(s.path.side, 0 | 1)
    {
        let n = whole(&s.order)?;
        if !(1..=10).contains(&n) {
            return Err(unsupported("logarithmic jet order"));
        }
        let mut raw = vec!["t ^ t".to_string()];
        let mut body = vec!["Complex.exp t".to_string()];
        for (q, c) in s.terms {
            if number(ctx, c)?.is_some_and(|a| a.is_zero()) {
                continue;
            }
            let i = whole(&q)?;
            let scalar_part =
                crate::checkers::derivatives::series::log_scalar(ctx, &s.path, c, i as u32)?
                    .ok_or_else(|| unsupported("expected a multiple of log(t)^i"))?;
            raw.push(format!("({} * t^{i})", script.read(c)?.raw));
            body.push(format!("({} * t^{i})", scalar(&scalar_part)));
        }
        let error = format!("(fun t : ℂ => {})", raw.join(" - "));
        let k = s.logs;
        let rule = if s.path.side == 0 {
            "SeriesError"
        } else {
            "SeriesRight"
        };
        let restrict = if s.path.side == 0 {
            ""
        } else {
            "apply Verin.Rules.seriesRestrict\n"
        };
        return Ok(LeanClaim {
            imports: imports(),
            statement: format!(
                ": Filter.Eventually (fun t : ℂ => t ≠ 0) {NE} ∧ Verin.Rules.{rule} {error} {n} {k}"
            ),
            proof: indent(&format!(
                "refine ⟨self_mem_nhdsWithin,?_⟩
{restrict}apply Verin.Rules.seriesLogCompose (n := {n}) (fun t => {})
· {ANALYTIC}
· verin_zeros
· norm_num
· norm_num
· filter_upwards [self_mem_nhdsWithin] with t ht
  change t ≠ 0 at ht
  rw [Verin.Rules.seriesPowerAsExponential ht]
  ring1",
                body.join(" - ")
            )),
        });
    }
    let f = script.read(c.payload[0])?;
    let mut terms = vec![];
    for (p, c) in &s.terms {
        if number(ctx, *c)?.is_some_and(|q| q.is_zero()) {
            continue;
        }
        terms.push((p.clone(), script.read(*c)?.raw));
    }
    let Proof {
        error,
        domain,
        mut steps,
    } = script.proof(&f, &terms, &s.order, s.logs)?;
    let binders = (0..script.params.len())
        .map(|i| format!("(b{i} : ℂ) "))
        .collect::<String>();
    let order = scalar(&s.order);
    let logs = s.logs;
    let tail = if s.path.side == 0 {
        steps.push_str("exact ⟨domain,bound⟩");
        format!("Verin.Rules.SeriesError {error} {order} {logs}")
    } else {
        steps.push_str("exact ⟨domain,Verin.Rules.seriesRestrict bound⟩");
        format!("Verin.Rules.SeriesRight {error} {order} {logs}")
    };
    Ok(LeanClaim {
        imports: imports(),
        statement: format!("{binders}:\n    {domain} ∧\n    {tail}"),
        proof: indent(&steps),
    })
}
