import Cedar.Rules.Integration
import OSR.Integration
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

/-- Every condition holds near a point where a continuous real term is
    strictly positive. -/
theorem eventuallyPos {u : ℝ → ℝ} {t : ℝ} (c : ContinuousAt u t) (h : 0 < u t) :
    ∀ᶠ v in 𝓝 t, 0 < u v := c.eventually (lt_mem_nhds h)

theorem eventuallyNonzero {u : ℝ → ℝ} {t : ℝ} (c : ContinuousAt u t) (h : u t ≠ 0) :
    ∀ᶠ v in 𝓝 t, u v ≠ 0 := c.eventually (isOpen_ne.mem_nhds h)

/-- Use exact classical field identities only, never numeric sampling. -/
macro "cedar_osr_identity" : tactic => `(tactic|
  first | rfl | ring1 | (field_simp (disch := grind) <;> ring1))

/-- Transport across checked construction equalities. -/
theorem transport {F G : ℝ → ℝ} {a b t : ℝ} (h : HasDerivAt G a t)
    (hf : ∀ v, F v = G v) (hd : a = b) : HasDerivAt F b t := by
  have e : F = G := funext hf
  simpa only [e, ← hd] using h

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

/-- Entailment between two neighbourhood guards at the same point. -/
macro "cedar_osr_region " h:ident : tactic => `(tactic|
  first
  | assumption
  | (filter_upwards [$h] with v hv; first | trivial | norm_num at * <;> grind)
  | (apply Filter.Eventually.of_forall; intro v; norm_num <;> grind))
