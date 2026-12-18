module
public import Cedar.Verified.Checking.Solutions.Substitution
import all Cedar.Verified.Checking.Gaussian

@[expose] public noncomputable section
open Aeneas Std Result cedar_checking.core.solutions cedar_checking.core.closed
open cedar_checking.core.gaussian cedar_checking.core.identity
namespace Cedar.Verified.Checking.Solutions
open Returned Claim
variable {env : Environment} {run : Poly.Exec} {lits : LitTable} {e r : ClosedKind}

/-- On the variety each generator is defined and zero. The adapter uses
    total polynomial cofactors and a literal zero padded with total atoms.
    In particular there is no assumption on the residual denominator. -/
def OnCase (env : Environment) : Combination → Prop
  | .Zero z => Valid z ∧ source env z = .number 0
  | .Plus g q rest => Valid g ∧ Valid q ∧ source env g = .number 0 ∧
      (∃ v, source env q = .number v) ∧ OnCase env rest

theorem combination_zero {c : Combination} (hc : OnCase env c)
    (h : cedar_checking.core.solutions.combine c = ok r) :
    Valid r ∧ source env r = .number 0 := by
  induction c generalizing r with
  | Zero z => rw [cedar_checking.core.solutions.combine] at h; simp at h; subst r; exact hc
  | Plus g q rest ih =>
    obtain ⟨vg,vq,hg,⟨x,hq⟩,hr⟩ := hc
    rw [cedar_checking.core.solutions.combine] at h
    simp only [cedar_checking.core.solutions.binary,bind_ok] at h
    obtain ⟨s,hs,h⟩ := splitBind h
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
  unfold cedar_checking.core.solutions.residual at h
  obtain ⟨s,hs',h⟩ := splitBind h
  obtain ⟨vs,es⟩ := combination_zero hc hs'
  have vr : Valid r := by
    rw [substitute_ok] at hs; simp at hs; subst r; exact valid_subst he hv
  rw [sourceDenotation,← substitute_sound hs values]
  exact (expand_sound (l := .Value r) (r := .Value s) table vr vs h 0).mpr (show sourceDenotation env s = some 0 by
    rw [sourceDenotation,es,numeric])
