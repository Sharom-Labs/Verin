import Verin.Rules.Integration
import Verin.Rules.Rubi.Reductions
import Verin.Rules.Rubi.Binomial
import OSR.Integration
import OSR.FractionalPower.Catalog
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Replay uses kernel proofs of the rendered derivative statement, not a
    verdict from the matcher or the rule catalogue. -/

open Lean Meta Elab Tactic Lean.Parser.Tactic Qq Mathlib.Meta.NormNum Filter Topology

namespace Verin.OSRReplay

private theorem intValue_isInt {x : ℝ} {n : ℤ} (h : IsInt x n) :
    OSR.intValue? x = some n := (OSR.intValue?_eq x n).2 h.out

/-- Simplify a closed integral exponent, without evaluating classical choice. -/
simproc realIntValue (OSR.intValue? (_ : ℝ)) := .ofQ fun u α e => do
  match u, α, e with
  | 1, ~q(Option ℤ), ~q(OSR.intValue? ($x : ℝ)) =>
    try
      let ⟨n, h⟩ ← deriveInt x q(inferInstance)
      return .done { expr := q(some $n), proof? := some q(intValue_isInt $h) }
    catch _ => return .continue
  | _, _, _ => return .continue

private theorem rpow_isInt {p : ℝ} {n : ℤ} (x : ℝ) (h : IsInt p n) :
    x ^ p = x ^ n := by rw [h.out, Real.rpow_intCast]

/-- Put integer instances of Verin's real-power lemmas into the same
    normal form as the printer's integer powers. -/
simproc realRpowInt ((_ : ℝ) ^ (_ : ℝ)) := .ofQ fun u α e => do
  match u, α, e with
  | 1, ~q(ℝ), ~q(($x : ℝ) ^ ($p : ℝ)) =>
    try
      let ⟨n, h⟩ ← deriveInt p q(inferInstance)
      return .visit { expr := q($x ^ $n), proof? := some q(rpow_isInt $x $h) }
    catch _ => return .continue
  | _, _, _ => return .continue

/-- An integer exponent may use a nonzero negative base. -/
theorem regularOfInt {u p : ℝ} (h : u ≠ 0)
    (hp : (OSR.intValue? p).isSome = true) : Verin.Rules.Rubi.Regular u p := by
  right
  refine ⟨h, ?_⟩
  cases hn : OSR.intValue? p with
  | none => simp [hn] at hp
  | some n => exact ⟨n, (OSR.intValue?_eq p n).1 hn⟩

/-- Transport a nonzero condition to a neighbourhood of the residual point. -/
theorem eventuallyNe {u v : ℝ → ℝ} {t : ℝ}
    (cu : ContinuousAt u t) (cv : ContinuousAt v t) (h : u t ≠ v t) :
    ∀ᶠ x in 𝓝 t, u x ≠ v x := by
  have h' := (cu.sub cv).eventually_ne (sub_ne_zero.mpr h)
  filter_upwards [h'] with x hx
  exact sub_ne_zero.mp hx

/-- A small guard solver first; only use general proof search after the
    usual conjunction, sign and field side conditions have been tried. -/
macro "verin_osr_total_guard" : tactic => `(tactic|
  first
  | assumption
  | trivial
  | exact Real.cosh_pos _
  | exact (Real.cosh_pos _).ne'
  | positivity)

/-- A power under `fractional_powers/1` is defined at a positive base, or at
    a nonzero base with an integer exponent; a closed integer exponent may
    instead meet its v1 condition. Only tried on a disjunction. -/
elab "verin_osr_power_guard" : tactic => withMainContext do
  unless (← whnfR (← getMainTarget)).isAppOfArity ``Or 2 do
    throwError "guard is not a disjunction"
  evalTactic (← `(tactic| first
    | (apply Or.inl; verin_osr_total_guard; done)
    | (apply Or.inr; verin_osr_total_guard; done)
    | (apply Or.inr; apply Or.inl; verin_osr_total_guard; done)
    | (apply Or.inr
       apply Verin.OSRReplay.regularOfInt
       · verin_osr_total_guard
       · simp only [Verin.OSRReplay.realIntValue, Option.isSome_some])
    | (apply Verin.OSRReplay.regularOfInt
       · verin_osr_total_guard
       · simp only [Verin.OSRReplay.realIntValue, Option.isSome_some])))

macro "verin_osr_atomic_guard" : tactic => `(tactic|
  first
  | verin_osr_total_guard
  | verin_osr_power_guard
  | (solve | norm_num1)
  | (solve | grind only)
  | (norm_num at * <;> grind))

/-- Split only actual conjunctions; attempting `apply` on an arbitrary
    guard can force expensive definitional reduction during elaboration. -/
elab "verin_osr_split_guard" : tactic => withMainContext do
  unless (← getMainTarget).isAppOfArity ``And 2 do
    throwError "guard is not a conjunction"
  evalTactic (← `(tactic| apply And.intro))

macro "verin_osr_conditions" : tactic => `(tactic|
  first
  | verin_osr_total_guard
  | (verin_osr_split_guard
     repeat' verin_osr_split_guard
     all_goals verin_osr_atomic_guard
     done)
  | verin_osr_atomic_guard)

/-- Use exact classical field identities only, never numeric sampling. -/
macro "verin_osr_identity" : tactic => `(tactic|
  first
  | rfl
  | ac_rfl
  | (norm_num [Int.negOfNat_eq, zpow_neg_one, mul_inv_rev, div_eq_mul_inv] <;> ac_rfl)
  | ((try simp only [Real.log_abs, id_eq, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
       Pi.div_apply, Pi.neg_apply, Pi.inv_apply, Pi.pow_apply, Function.comp_apply,
       Int.negOfNat_eq, Int.ofNat_eq_natCast, zpow_neg_one, zpow_natCast, zpow_neg, zpow_negSucc,
       pow_one, pow_zero, one_mul, mul_one, zero_add, add_zero, realRpowInt]) <;>
      first
      | ac_rfl
      | ring1
      | (congr 1 <;> ring1)
      | (simp (disch := positivity) only [Real.tan_eq_sin_div_cos, Real.tanh_eq_sinh_div_cosh,
          Real.sin_sq, Real.sq_sqrt] <;>
          first | ring1 | (field_simp (disch := verin_osr_conditions) <;> ring1))
      | (field_simp (disch := verin_osr_conditions) <;> ring1)
      | (simp only [← Real.sqrt_eq_rpow, div_eq_mul_inv, mul_inv_rev] <;>
          norm_num1 <;> (try simp only [zpow_one, pow_one]) <;>
          (first | ac_rfl | ring1 | (field_simp (disch := verin_osr_conditions) <;> ring1)))
      | (ring_nf <;>
          (first | rfl | (simp only [Real.sin_neg, Real.cos_neg] <;> ring1)))
      | grind only))

/-- Logarithmic substitutions can exclude ±1 via a nonzero log guard. -/
macro "verin_osr_defined" : tactic => `(tactic|
  first | verin_osr_conditions | (norm_num <;> grind [Real.log_one, Real.log_neg_eq_log]))

macro "verin_osr_extension_guard" : tactic => `(tactic|
  first
  | (apply Or.inl; verin_osr_conditions; done)
  | (apply Verin.OSRReplay.regularOfInt
     · verin_osr_conditions
     · simp only [Verin.OSRReplay.realIntValue, Option.isSome_some])
  | verin_osr_conditions)

/-- Transport across checked construction equalities. -/
theorem transport {F G : ℝ → ℝ} {a b t : ℝ} (h : HasDerivAt G a t)
    (hf : F =ᶠ[𝓝 t] G) (hd : a = b) : HasDerivAt F b t :=
  hd ▸ h.congr_of_eventuallyEq hf

/-- The residual's syntax may have been normalized by Verin and `simp` in
    different ways. Check that both readings give the same derivative. -/
macro "verin_osr_residual " proof:term " on " h:ident : tactic => `(tactic|
  first
  | exact $proof
  | simpa only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply,
      Function.comp_apply, zpow_natCast, zpow_neg, zpow_neg_one, neg_one_mul, realRpowInt]
      using $proof
  | (apply Verin.OSRReplay.transport $proof
     · first
       | (filter_upwards [$h] with v hv; verin_osr_identity)
       | (apply Filter.Eventually.of_forall; intro v; verin_osr_identity)
     · verin_osr_identity))

private initialize citationCache : IO.Ref (Std.HashMap (Name × String) (Name × Bool)) ←
  IO.mkRef {}
private initialize catalogue : IO.Ref (Option (Std.HashMap String (Name × Option Name))) ←
  IO.mkRef none
private initialize fractionalCatalogue :
    IO.Ref (Option (Std.HashMap String (Name × Option Name))) ← IO.mkRef none

/-- Check the exact exported declaration and its real proof in the current
    Lean environment: a v1 proof (`CRule.Holds`) from OSR's Integration
    catalogue, or a proof under the extension `fractional_powers/1`
    (`CRule.HoldsF`) from its record catalogue. Each table is read once per
    process from OSR itself. Returns the rule declaration and whether the
    proof is under the extension. -/
private unsafe def checkedRule (theoremName : Name) (id : String) : MetaM (Name × Bool) := do
  if let some checked := (← citationCache.get).get? (theoremName, id) then
    return checked
  let entries ← match ← catalogue.get with
    | some es => pure es
    | none =>
      let cat ← evalConst (List OSR.Calculus.CEntry) ``OSR.Integration.catalog
      let es := cat.foldl (fun es e => es.insert e.rule.id (e.ruleDecl, e.proofs.lookup .real))
        ({} : Std.HashMap String (Name × Option Name))
      catalogue.set (some es)
      pure es
  let fractional ← match ← fractionalCatalogue.get with
    | some es => pure es
    | none =>
      let cat ← evalConst (List OSR.FractionalPower.Entry) ``OSR.FractionalPower.catalog
      let es := cat.foldl (fun es e => es.insert e.rule.id (e.ruleDecl, e.proofs.lookup .real))
        ({} : Std.HashMap String (Name × Option Name))
      fractionalCatalogue.set (some es)
      pure es
  let (rule, extended) ← match entries.get? id, fractional.get? id with
    | some (rule, some expected), _ =>
      if expected == theoremName then pure (rule, false) else
      match fractional.get? id with
      | some (rule', some expected') =>
        unless expected' == theoremName do
          throwError "OSR exports {expected} or {expected'}, not {theoremName}, for {id}"
        pure (rule', true)
      | _ => throwError "OSR exports {expected}, not {theoremName}, for {id}"
    | _, some (rule, some expected) =>
      unless expected == theoremName do
        throwError "OSR exports {expected}, not {theoremName}, for {id}"
      pure (rule, true)
    | _, _ => throwError "OSR does not export a real proof for {id}"
  let info ← getConstInfo theoremName
  let .thmInfo info := info | throwError "OSR citation is not a theorem: {theoremName}"
  let statement := if extended then ``OSR.Calculus.CRule.HoldsF else ``OSR.Calculus.CRule.Holds
  let expected := mkApp2 (mkConst statement) (mkConst rule) (mkConst ``OSR.Domain.real)
  unless info.type == expected do
    throwError "OSR citation does not have the exported {statement} type: {theoremName}"
  let used ← Lean.collectAxioms theoremName
  unless used.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "OSR citation uses a nonstandard axiom: {theoremName}"
  citationCache.modify (·.insert (theoremName, id) (rule, extended))
  return (rule, extended)

/-- Bind the named theorem and its CRule declaration, after checking the
    citation. Both names are local hypotheses in the generated proof. -/
elab "verin_osr_cite " citation:ident id:str " as " h:ident ", " r:ident : tactic =>
  withMainContext do
    let name ← realizeGlobalConstNoOverloadWithInfo citation
    let (rule, _) ← unsafe checkedRule name id.getString
    evalTactic (← `(tactic| have $h := $(mkIdent name)))
    evalTactic (← `(tactic| let $r := $(mkIdent rule)))

end Verin.OSRReplay

namespace Verin.OSRReplay

/-- Unfold the semantics of the checked rule; when a signed exponent is
    an integer numeral, `realIntValue` reduces its interpretation. -/
elab "verin_osr_reduce " citation:ident id:str loc:(location)? : tactic =>
  withMainContext do
    let name ← realizeGlobalConstNoOverloadWithInfo citation
    let (rule, extended) ← unsafe checkedRule name id.getString
    if extended then
      evalTactic (← `(tactic| simp (config := { zetaDelta := true }) [$(mkIdent rule):term,
        OSR.FractionalPower.evalF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.CondF,
        OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.substAtF,
        OSR.FractionalPower.substEnvF, OSR.Expr.closed, OSR.Interp.real, Function.update,
        OSR.Calculus.recEnv,
        OSR.Fn.sec, OSR.Fn.csc, OSR.Fn.sech, OSR.Fn.csch, OSR.Fn.coth,
        id_eq, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply,
        Function.comp_apply, zpow_natCast, zpow_neg] $[$loc]?))
    else
      evalTactic (← `(tactic| simp (config := { zetaDelta := true }) [$(mkIdent rule):term,
        OSR.eval, OSR.Defined, OSR.Cond.Holds, OSR.Interp.real, Function.update,
        OSR.Calculus.recEnv, OSR.Calculus.substEnv, OSR.Calculus.substAt,
        OSR.Fn.sec, OSR.Fn.csc, OSR.Fn.sech, OSR.Fn.csch, OSR.Fn.coth,
        id_eq, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply,
        Function.comp_apply, zpow_natCast, zpow_neg] $[$loc]?))

end Verin.OSRReplay

/-- A residual may be evaluated at a different point. At that point,
    prove strict inequalities and nonzero tests by continuity, not by
    reusing the parent neighbourhood as if the coordinates were equal. -/
macro "verin_osr_open_guard" : tactic => `(tactic|
  first
  | (apply eventually_ne_nhds; verin_osr_conditions; done)
  | (apply ContinuousAt.eventually_lt <;> first | fun_prop | verin_osr_conditions)
  | (apply Verin.OSRReplay.eventuallyNe <;> first | fun_prop | verin_osr_conditions)
  | (apply Filter.Eventually.of_forall; intro v; verin_osr_conditions))

/-- Prove the real branch of `log (cosh _)` without unifying unrelated
    neighbourhood predicates through `Eventually`. -/
elab "verin_osr_cosh_region" : tactic => withMainContext do
  let target ← getMainTarget
  let #[_, .lam _ _ body _, _] := target.getAppArgs
    | throwError "not a cosh region"
  unless target.isAppOfArity ``Filter.Eventually 3 && body.isAppOfArity ``And 2 &&
      ((body.getArg! 1).getAppArgs.back?.any (·.isAppOfArity ``Real.cosh 1)) do
    throwError "not a cosh region"
  evalTactic (← `(tactic| exact Filter.Eventually.of_forall
    (fun _ => ⟨(Real.cosh_pos _).ne', Real.cosh_pos _⟩)))

macro "verin_osr_region " h:ident : tactic => `(tactic|
  first
  | verin_osr_cosh_region
  | assumption
  | (apply Filter.Eventually.of_forall
     intro v
     repeat' verin_osr_split_guard
     all_goals verin_osr_total_guard
     done)
  | (apply Filter.Eventually.mono $h; intro v hv; verin_osr_conditions; done)
  | (repeat' apply Filter.Eventually.and
     all_goals verin_osr_open_guard))
