module
public import Verin.Verified.Checking.Solutions.Horner
import all Verin.Verified.Checking.Gaussian

@[expose] public noncomputable section
open Aeneas Std Result verin_checking.core.solutions verin_checking.core.closed
open verin_checking.core.gaussian verin_checking.core.identity
namespace Verin.Verified.Checking.Solutions
open Returned Claim
variable {env : Environment} {run : Poly.Exec} {lits : LitTable} {e r : ClosedKind}

/-- On the variety each generator is defined and zero. The adapter uses
    total polynomial cofactors and a literal zero padded with total atoms.
    In particular there is no assumption on the residual denominator. -/
def OnCase (env : Environment) : Combination → Prop
  | .Zero _ => True
  | .Pad i rest => (∃ x, env.atom i = some x) ∧ OnCase env rest
  | .Plus g q rest => Valid g ∧ Valid q ∧ source env g = .number 0 ∧
      (∃ v, source env q = .number v) ∧ OnCase env rest

theorem combination_zero {c : Combination} (table : Table env lits) (hc : OnCase env c)
    (h : verin_checking.core.solutions.combine c lits = ok (.Ok r)) :
    Valid r ∧ source env r = .number 0 := by
  induction c generalizing r with
  | Zero i =>
    rw [verin_checking.core.solutions.combine] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    pair_return g,hg from h
    obtain ⟨ng,eg⟩ := coefficient_ok table hg
    rw [zeroEq g ng,bind_ok] at h
    split at h
    · rename_i hz
      simp at h; subst r
      exact ⟨trivial,by simp [source,← eg,of_decide_eq_true hz]⟩
    · simp at h
  | Pad i rest ih =>
    obtain ⟨⟨x,hx⟩,hr⟩ := hc
    rw [verin_checking.core.solutions.combine] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch,verin_checking.core.solutions.binary,bind_ok] at h
    pair_return s,hs from h
    simp at h; subst r
    obtain ⟨vs,es⟩ := ih hr hs
    exact ⟨⟨trivial,trivial,vs⟩,by simp [source,hx,es,Checking.combine,interpret]⟩
  | Plus g q rest ih =>
    obtain ⟨vg,vq,hg,⟨x,hq⟩,hr⟩ := hc
    rw [verin_checking.core.solutions.combine] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch,verin_checking.core.solutions.binary,bind_ok] at h
    pair_return s,hs from h
    simp at h; subst r
    obtain ⟨vs,es⟩ := ih hr hs
    exact ⟨⟨trivial,⟨trivial,vg,vq⟩,vs⟩, by simp [source,hg,hq,es,Checking.combine,interpret]⟩

/-- Multiply-back *as partial expressions*. A zero numerator cannot
    certify an undefined solution, even on the case variety. -/
theorem residual_sound {c : Combination} {w : Usize} {v : Values}
    (table : Table env lits) (he : Valid e) (hv : ∀ y ∈ v.val, Valid y)
    (values : ∀ y ∈ v.val, ∃ x, source env y = .number x)
    (hs : substitute e v = ok r) (hc : OnCase env c)
    (h : residual w r c lits run = ok (.Ok true)) :
    sourceDenotation (assign env v) e = some 0 := by
  simp only [verin_checking.core.solutions.residual,core.result.Result.Insts.CoreOpsTry.branch] at h
  pair_return s,hs' from h
  obtain ⟨vs,es⟩ := combination_zero table hc hs'
  have vr : Valid r := by
    rw [substitute_ok] at hs; simp at hs; subst r; exact valid_subst he hv
  rw [sourceDenotation,← substitute_sound hs values]
  exact (expand_sound (l := .Value r) (r := .Value s) table vr vs h 0).mpr (show sourceDenotation env s = some 0 by
    rw [sourceDenotation,es,numeric])
