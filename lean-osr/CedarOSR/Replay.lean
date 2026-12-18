import Cedar.Rules.Integration
import OSR.Integration
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Replay uses kernel proofs of the rendered derivative statement, not a
    verdict from the matcher or the rule catalogue. -/

open Lean Meta Elab Tactic Lean.Parser.Tactic Qq Mathlib.Meta.NormNum Filter Topology

namespace Cedar.OSRReplay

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

/-- Transport a nonzero condition to a neighbourhood of the residual point. -/
theorem eventuallyNe {u v : ℝ → ℝ} {t : ℝ}
    (cu : ContinuousAt u t) (cv : ContinuousAt v t) (h : u t ≠ v t) :
    ∀ᶠ x in 𝓝 t, u x ≠ v x := by
  have h' := (cu.sub cv).eventually_ne (sub_ne_zero.mpr h)
  filter_upwards [h'] with x hx
  exact sub_ne_zero.mp hx

/-- Use exact classical field identities only, never numeric sampling. -/
macro "cedar_osr_identity" : tactic => `(tactic|
  first
  | rfl
  | ring1
  | ((try simp only [Real.log_abs, id_eq, Pi.add_apply, Pi.mul_apply, Function.comp_apply,
       Int.negOfNat_eq, Int.ofNat_eq_natCast, zpow_neg_one, zpow_natCast, zpow_neg, zpow_negSucc,
       pow_one, pow_zero]) <;>
      first | ring1 | (field_simp (disch := first | assumption | grind) <;> ring1)))

/-- Logarithmic substitutions can exclude ±1 via a nonzero log guard. -/
macro "cedar_osr_defined" : tactic => `(tactic|
  norm_num <;> grind [Real.log_one, Real.log_neg_eq_log])

macro "cedar_osr_conditions" : tactic => `(tactic|
  first | assumption | decide | (norm_num at * <;> grind) | positivity)

/-- Transport across checked construction equalities. -/
theorem transport {F G : ℝ → ℝ} {a b t : ℝ} (h : HasDerivAt G a t)
    (hf : F =ᶠ[𝓝 t] G) (hd : a = b) : HasDerivAt F b t :=
  hd ▸ h.congr_of_eventuallyEq hf

/-- The residual's syntax may have been normalized by Cedar and `simp` in
    different ways. Check that both readings give the same derivative. -/
macro "cedar_osr_residual " proof:term " on " h:ident : tactic => `(tactic|
  first
  | exact $proof
  | simpa only [zpow_natCast, zpow_neg, zpow_neg_one, neg_one_mul] using $proof
  | (apply Cedar.OSRReplay.transport $proof
     · first
       | (filter_upwards [$h] with v hv; cedar_osr_identity)
       | (apply Filter.Eventually.of_forall; intro v; cedar_osr_identity)
     · cedar_osr_identity))

private initialize citationCache : IO.Ref (Std.HashMap (Name × String) Name) ← IO.mkRef {}
private initialize catalogue : IO.Ref (Option (Std.HashMap String (Name × Option Name))) ←
  IO.mkRef none

/-- Check the exact exported declaration and its real proof in the current
    Lean environment. The table is read once per process from OSR itself. -/
private unsafe def checkedRule (theoremName : Name) (id : String) : MetaM Name := do
  if let some rule := (← citationCache.get).get? (theoremName, id) then
    return rule
  let entries ← match ← catalogue.get with
    | some es => pure es
    | none =>
      let cat ← evalConst (List OSR.Calculus.CEntry) ``OSR.Integration.catalog
      let es := cat.foldl (fun es e => es.insert e.rule.id (e.ruleDecl, e.proofs.lookup .real))
        ({} : Std.HashMap String (Name × Option Name))
      catalogue.set (some es)
      pure es
  let some (rule, some expected) := entries.get? id
    | throwError "OSR does not export a real proof for {id}"
  unless expected == theoremName do
    throwError "OSR exports {expected}, not {theoremName}, for {id}"
  let info ← getConstInfo theoremName
  let .thmInfo info := info | throwError "OSR citation is not a theorem: {theoremName}"
  let expected := mkApp2 (mkConst ``OSR.Calculus.CRule.Holds) (mkConst rule)
    (mkConst ``OSR.Domain.real)
  unless info.type == expected do
    throwError "OSR citation does not have the exported CRule.Holds type: {theoremName}"
  let used ← Lean.collectAxioms theoremName
  unless used.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "OSR citation uses a nonstandard axiom: {theoremName}"
  citationCache.modify (·.insert (theoremName, id) rule)
  return rule

/-- Bind the named theorem and its CRule declaration, after checking the
    citation. Both names are local hypotheses in the generated proof. -/
elab "cedar_osr_cite " citation:ident id:str " as " h:ident ", " r:ident : tactic =>
  withMainContext do
    let name ← realizeGlobalConstNoOverloadWithInfo citation
    let rule ← unsafe checkedRule name id.getString
    evalTactic (← `(tactic| have $h := $(mkIdent name)))
    evalTactic (← `(tactic| let $r := $(mkIdent rule)))

end Cedar.OSRReplay

namespace Cedar.OSRReplay

/-- Unfold the semantics of the checked rule; when a signed exponent is
    an integer numeral, `realIntValue` reduces its interpretation. -/
elab "cedar_osr_reduce " citation:ident id:str loc:(location)? : tactic =>
  withMainContext do
    let name ← realizeGlobalConstNoOverloadWithInfo citation
    let rule ← unsafe checkedRule name id.getString
    evalTactic (← `(tactic| simp (config := { zetaDelta := true }) [$(mkIdent rule):term,
      OSR.eval, OSR.Defined, OSR.Cond.Holds, OSR.Interp.real, Function.update,
      OSR.Calculus.recEnv, OSR.Calculus.substEnv, OSR.Calculus.substAt,
      OSR.Fn.sec, OSR.Fn.csc, OSR.Fn.sech, OSR.Fn.csch, OSR.Fn.coth,
      zpow_natCast, zpow_neg] $[$loc]?))

end Cedar.OSRReplay

/-- A residual may be evaluated at a different point. At that point,
    prove strict inequalities and nonzero tests by continuity, not by
    reusing the parent neighbourhood as if the coordinates were equal. -/
macro "cedar_osr_open_guard" : tactic => `(tactic|
  first
  | (apply eventually_ne_nhds; cedar_osr_conditions; done)
  | (apply ContinuousAt.eventually_lt <;> first | fun_prop | cedar_osr_conditions)
  | (apply Cedar.OSRReplay.eventuallyNe <;> first | fun_prop | cedar_osr_conditions)
  | (apply Filter.Eventually.of_forall; intro v; cedar_osr_conditions))

macro "cedar_osr_region " h:ident : tactic => `(tactic|
  first
  | assumption
  | (apply Filter.Eventually.mono $h; intro v hv; cedar_osr_conditions; done)
  | (repeat' apply Filter.Eventually.and
     all_goals cedar_osr_open_guard))
