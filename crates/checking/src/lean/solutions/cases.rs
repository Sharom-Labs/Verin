//! The goals of a solution set, case by case, and their proofs.

use super::conditions::{atoms, holds, is, relations, signs};
use super::identities::{Binding, Identities, Polynomial, bridge, indented, print};
use crate::checkers::solutions::witness::proposal;
use crate::checkers::solutions::{finite_members, read_cases, set_elements, union_parts};
use crate::lean::Terms;
use crate::lean::polynomial::tuple;
use crate::lean::statement::{POWERS, conjunction};
use crate::lean::terms::unsupported;
use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, NodeView};
use verin_polynomials::RationalPolynomial;

/// One case of the answer.
pub(super) struct Case {
    pub(super) condition: Expr,
    /// The condition in Lean, and whether it is `True`.
    pub(super) text: String,
    always: bool,
    /// Conditions of the set itself. They must follow from the case's.
    guards: Vec<Expr>,
    /// The listed values, one for each unknown.
    pub(super) elements: Vec<Vec<Expr>>,
    /// The case lists every value of the unknown.
    everything: bool,
    /// Part of the set is an equation left unsolved.
    pub(super) unsolved: bool,
}

/// The equations, and what Lean says of them.
pub(super) struct Problem<'a> {
    pub(super) unknowns: &'a [Expr],
    pub(super) input: Expr,
    /// The equations with their domains, as a function of the unknowns.
    pub(super) lambda: String,
    /// The parts of the lambda's body, the equation last.
    pub(super) body: Vec<String>,
    /// The single unknown is real, which the first part of the body says.
    pub(super) real: bool,
    pub(super) guards: &'a [Expr],
}

/// The proposition of a goal, and the tactic that proves it.
pub(super) type Goal = (String, String);

pub(super) fn read(
    ctx: &Ctx<'_>,
    terms: &mut Terms<'_, '_>,
    unknowns: &[Expr],
    cases: Expr,
) -> Result<Vec<Case>, Error> {
    let mut read = Vec::new();
    for (condition, set) in read_cases(ctx, cases)? {
        let (set, guards) = match ctx.view(set)? {
            NodeView::Guarded { value, conditions } => (value, conditions.to_vec()),
            _ => (set, Vec::new()),
        };
        let mut case = Case {
            condition,
            text: holds(ctx, terms, condition)?,
            always: is(ctx, condition, BuiltinFunction::True)?,
            guards,
            elements: Vec::new(),
            everything: false,
            unsolved: false,
        };
        for part in union_parts(ctx, set)? {
            let Some(elements) = set_elements(ctx, part)? else {
                case.unsolved = true;
                continue;
            };
            // `ImageSet(x, x)` for the unknown `x` is its whole domain.
            case.everything |= finite_members(ctx, part)?.is_none() && elements == unknowns;
            for e in elements {
                let values = if unknowns.len() == 1 {
                    vec![e]
                } else {
                    tuple(ctx, e)?.to_vec()
                };
                if values.len() != unknowns.len() {
                    return Err(unsupported("solution tuple arity"));
                }
                case.elements.push(values);
            }
        }
        read.push(case);
    }
    Ok(read)
}

impl Problem<'_> {
    /// The single equation as its two sides (`None` for zero).
    fn sides(&self, ctx: &Ctx<'_>) -> Result<Option<(Expr, Option<Expr>)>, Error> {
        Ok(match ctx.view(self.input)? {
            NodeView::Call {
                function,
                arguments: &[left, right],
            } if function == BuiltinFunction::Equal.id() => Some((left, Some(right))),
            NodeView::Call { function, .. }
                if function == BuiltinFunction::Equal.id()
                    || function == BuiltinFunction::And.id() =>
            {
                None
            }
            NodeView::Guarded { .. } => None,
            _ => Some((self.input, None)),
        })
    }

    /// The variables of a goal under `case`, whose conditions are known.
    fn identities<'c, 'w>(
        &self,
        ctx: &'c Ctx<'w>,
        terms: &mut Terms<'_, '_>,
        case: &Case,
    ) -> Result<Identities<'c, 'w>, Error> {
        let mut identities = Identities::new(ctx);
        if !case.always {
            let mut parts = Vec::new();
            atoms(ctx, terms, case.condition, String::new(), &mut parts)?;
            for part in parts.iter().filter(|part| !part.path.is_empty()) {
                identities.part(&format!("verin_case{}", part.path));
            }
        }
        if self.real {
            identities.track_real();
            let mut known = Vec::new();
            signs(ctx, case.condition, &mut known)?;
            for (term, sign) in known {
                identities.sign(terms, term, sign)?;
            }
        }
        let mut relations_known = Vec::new();
        relations(ctx, case.condition, false, &mut relations_known)?;
        for &guard in self.guards {
            relations(ctx, guard, false, &mut relations_known)?;
        }
        for (left, right, equal) in relations_known {
            identities.condition(terms, left, right, equal)?;
        }
        Ok(identities)
    }

    /// `left − right` of the equation at the unknown's value.
    fn residual(
        &self,
        ctx: &Ctx<'_>,
        terms: &mut Terms<'_, '_>,
        identities: &mut Identities<'_, '_>,
        binding: &Binding,
    ) -> Result<Option<[Polynomial; 2]>, Error> {
        let Some((left, right)) = self.sides(ctx)? else {
            return Ok(None);
        };
        let Some(l) = identities.read(terms, left, Some(binding))? else {
            return Ok(None);
        };
        let r = match right {
            Some(right) => identities.read(terms, right, Some(binding))?,
            None => identities.constant(verin_kernel::Rational::ZERO)?,
        };
        Ok(r.map(|r| [l, r]))
    }

    /// Every listed value of `case` has a value and solves the equations.
    pub(super) fn listed(
        &self,
        ctx: &Ctx<'_>,
        terms: &mut Terms<'_, '_>,
        case: &Case,
    ) -> Result<Vec<Goal>, Error> {
        let mut goals = Vec::new();
        for element in &case.elements {
            let mut parts = Vec::new();
            for &guard in &case.guards {
                parts.push(terms.condition(guard)?);
            }
            let mut arguments = Vec::new();
            for &value in element {
                let side = terms.side(value)?;
                parts.extend(side.defined);
                arguments.push(side.term);
            }
            parts.push(format!("({} {})", self.lambda, arguments.join(" ")));
            let goal = format!("({} → {})", case.text, conjunction(&parts));
            let proof = match (element.as_slice(), arguments.as_slice()) {
                ([value], [text]) => {
                    self.substitution(ctx, terms, case, *value, text, parts.len() - 1)?
                }
                _ => None,
            };
            goals.push((goal, proof.unwrap_or_else(search)));
        }
        Ok(goals)
    }

    /// The proof that one value solves the equation, `before` conditions
    /// stated in front of it.
    fn substitution(
        &self,
        ctx: &Ctx<'_>,
        terms: &mut Terms<'_, '_>,
        case: &Case,
        value: Expr,
        text: &str,
        before: usize,
    ) -> Result<Option<String>, Error> {
        let mut identities = self.identities(ctx, terms, case)?;
        let Some(polynomial) = identities.read(terms, value, None)? else {
            return Ok(None);
        };
        let binding = Binding {
            unknown: self.unknowns[0],
            polynomial,
            text: format!("({text})"),
        };
        let Some([left, right]) = self.residual(ctx, terms, &mut identities, &binding)? else {
            return Ok(None);
        };
        let Some(difference) = identities.subtract(&left, &right)? else {
            return Ok(None);
        };
        let target = print(&difference);
        let Some(proof) = identities.consequence(&difference, &target, 1)? else {
            return Ok(None);
        };
        let mut out = String::from("intro verin_case\nbeta_reduce\n");
        out.push_str(&identities.lines);
        out.push_str(&proof);
        let conditions = before + self.body.len() - 1;
        if conditions > 0 {
            let holes = vec!["?_"; conditions + 1].join(", ");
            out.push_str(&format!("refine ⟨{holes}⟩\n"));
            let real = if self.real {
                format!(" | {}", identities.is_real())
            } else {
                String::new()
            };
            for _ in 0..conditions {
                out.push_str(&format!(
                    "· first | assumption{real} | tauto | (norm_num; done) | grind\n"
                ));
            }
        }
        out.push_str(&format!("exact {}\n", bridge("verin_result")));
        Ok(Some(out))
    }

    /// No other value solves the equation under `case`. `None` when there
    /// is no proof to offer.
    pub(super) fn complete(
        &self,
        ctx: &Ctx<'_>,
        terms: &mut Terms<'_, '_>,
        case: &Case,
    ) -> Result<Option<Goal>, Error> {
        if case.unsolved {
            return Ok(None);
        }
        if case.everything {
            return Ok(Some((String::new(), String::new())));
        }
        let &[unknown] = self.unknowns else {
            return Ok(None);
        };
        let x = "verin_x";
        let mut identities = self.identities(ctx, terms, case)?;
        let mut roots = Vec::new();
        let mut texts = Vec::new();
        for element in &case.elements {
            let Some(root) = identities.read(terms, element[0], None)? else {
                return Ok(None);
            };
            roots.push(root);
            texts.push(terms.side(element[0])?.term);
        }
        // What the equation says of its own domain is known here.
        for condition in &self.body[..self.body.len() - 1] {
            if let Some(term) = condition
                .strip_prefix('(')
                .and_then(|c| c.strip_suffix(" ≠ 0)"))
            {
                identities.assume_nonzero(&term.replace("verin_unknown_0", x));
            }
        }
        let Some(binding) = identities.bind(unknown, x)? else {
            return Ok(None);
        };
        let Some([left, right]) = self.residual(ctx, terms, &mut identities, &binding)? else {
            return Ok(None);
        };
        if !identities.assume("verin_equation", &left, &right)? {
            return Ok(None);
        }
        if self.real {
            self.without_real_roots(&mut identities, &binding, &left, &right)?;
        }
        let Some((product, text)) = identities.product(&binding.polynomial, &roots)? else {
            return Ok(None);
        };
        let Some(proof) = identities.consequence(&product, &text, MULTIPLICITY)? else {
            return Ok(None);
        };
        let mut out = String::new();
        if !case.always {
            out.push_str("intro verin_case\n");
        }
        out.push_str(&format!(
            "intro {x} verin_holds\nbeta_reduce at verin_holds\n"
        ));
        out.push_str(&format!(
            "have verin_equation := verin_holds{}\n",
            ".2".repeat(self.body.len() - 1)
        ));
        if self.real {
            out.push_str("have verin_real := verin_holds.1\n");
        }
        out.push_str(&identities.lines);
        out.push_str(&proof);
        for i in (1..roots.len()).rev() {
            out.push_str(
                "rcases mul_eq_zero.mp verin_result with verin_result | verin_last\nswap\n",
            );
            out.push_str(&format!(
                "· exact {}\n",
                member(i, roots.len(), &bridge("verin_last"))
            ));
        }
        let none = texts.is_empty();
        out.push_str(&if none {
            "exact absurd verin_result one_ne_zero\n".to_string()
        } else {
            format!(
                "exact {}\n",
                member(0, roots.len(), &bridge("verin_result"))
            )
        });
        let disjunction = if none {
            "False".into()
        } else {
            texts
                .iter()
                .map(|r| format!("{x} = {r}"))
                .collect::<Vec<_>>()
                .join(" ∨ ")
        };
        let premise = if case.always {
            String::new()
        } else {
            format!("{} → ", case.text)
        };
        let goal = format!("({premise}∀ {x} : ℂ, {} {x} → {disjunction})", self.lambda);
        Ok(Some((goal, out)))
    }
}

impl Problem<'_> {
    /// Adds the quadratic factors of the equation that have no real root.
    fn without_real_roots(
        &self,
        identities: &mut Identities<'_, '_>,
        x: &Binding,
        left: &Polynomial,
        right: &Polynomial,
    ) -> Result<(), Error> {
        let Some(equation) = identities.subtract(left, right)? else {
            return Ok(());
        };
        if let Some([c, b, a]) = identities.quadratic(&equation, x)? {
            identities.no_real_root(x, &[a, b, c])?;
            return Ok(());
        }
        let Some(coefficients) = identities.dense(&equation, x) else {
            return Ok(());
        };
        let run = identities.run();
        let Some(factors) = proposal(RationalPolynomial::new(coefficients).factor(run))? else {
            return Ok(());
        };
        for (factor, _) in factors.factors {
            if factor.degree() != Some(2) {
                continue;
            }
            let mut parts = Vec::with_capacity(3);
            for i in [2, 1, 0] {
                parts.extend(identities.constant(factor.coefficients()[i].clone())?);
            }
            if let Ok(parts) = <[Polynomial; 3]>::try_from(parts) {
                identities.no_real_root(x, &parts)?;
            }
        }
        Ok(())
    }
}

/// The largest multiplicity of a root the search tries.
const MULTIPLICITY: u32 = 8;

/// A proof of the `i`th of `count` alternatives.
fn member(i: usize, count: usize, proof: &str) -> String {
    let last = if i + 1 < count {
        format!("Or.inl {proof}")
    } else {
        proof.to_string()
    };
    let mut out = last;
    for _ in 0..i {
        out = format!("Or.inr ({out})");
    }
    out
}

/// Without a proof from Verin, tactics that decide simple goals.
fn search() -> String {
    format!(
        "try simp only [{POWERS}]
all_goals repeat' first | apply And.intro | intro
all_goals first | rfl | assumption | (norm_num; done) | ring1 | (field_simp; ring1) | (push_cast; field_simp; ring1) | grind
"
    )
}

/// The conjunction of `goals`, and its proof: one bullet for each.
pub(super) fn assemble(goals: &[Goal]) -> Goal {
    let propositions: Vec<String> = goals.iter().map(|(p, _)| p.clone()).collect();
    let mut proof = String::new();
    if let [(_, only)] = goals {
        proof.push_str(&indented(only, 2));
    } else {
        proof.push_str(&format!(
            "  refine ⟨{}⟩\n",
            vec!["?_"; goals.len()].join(", ")
        ));
        for (_, tactic) in goals {
            let text = indented(tactic, 4);
            proof.push_str(&format!("  · {}", text.trim_start()));
        }
    }
    (propositions.join(" ∧\n    "), proof)
}
