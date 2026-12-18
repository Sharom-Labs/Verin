module
public import Cedar.Verified.Checking.Identity.Reader

/-! Evaluate polynomial indeterminates at the corresponding partial atoms.
    Zero is just a placeholder; strictness is checked separately. -/
@[expose] public noncomputable section
open Aeneas Std Result cedar_checking.core.identity cedar_checking.core.gaussian
namespace Cedar.Verified.Checking.Claim
open Identity Reading MvPolynomial

variable (w : Usize) (env : Environment)

def index (j : Fin w.val) : Usize := ⟨j.val,by have := w.hmax; omega⟩

def point : GPoly w.val →+* ℂ :=
  eval₂Hom Dense.QI.subtype (fun j => atomValue env (index w j))

def evalPair (p : GaussianPolynomial) := point w env (poly w.val p)

theorem evalConstant (g : Gaussian) :
    point w env (Identity.combine (C (ratValue g.real)) (C (ratValue g.imaginary))) = denote g := by
  simp [point,Identity.combine,extend,unitI,denote,Complex.ext_iff]

theorem evalVariable {i : Usize} (h : i.val < w.val) :
    point w env (Identity.combine (X ⟨i.val,h⟩) 0) = atomValue env i := by
  simp [point,Identity.combine,extend,index]
  rfl
