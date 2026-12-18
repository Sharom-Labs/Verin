module
public import Cedar.Verified.Checking.Derivative.Terms
import all Cedar.Verified.Checking.Gaussian

@[expose] public noncomputable section
open Aeneas Std Result cedar_checking.core.derivative
open cedar_checking.core.euler (Term Linear Side)
open cedar_checking.core.gaussian
namespace Cedar.Verified.Checking.Derivative
open Euler Returned
variable {ρ : ℕ → ℂ} {e : Input} {x : Linear} {t : Term}
variable {args : ℕ → ℂ}

theorem needs_ok {n : Needs} (v : valid ρ args e) (h : needs e = ok n)
    (d : discharged args n) : offCut ρ e := by
  induction e generalizing n with
  | Constant _ | Symbol _ | Wave _ _ => trivial
  | Chain _ _ _ ih => rw [needs] at h; exact ih v.1 h d
  | Power _ _ ih => rw [needs] at h; exact ih v h d
  | Log i a ih =>
    rw [needs] at h
    obtain ⟨k,hk,h⟩ := splitBind h
    simp at h; subst n
    exact ⟨v.2.1 ▸ d.1,ih v.1 hk d.2⟩
  | Add a b ia ib | Product a b ia ib | Quotient a b ia ib =>
    rw [needs] at h
    obtain ⟨l,hl,h⟩ := splitBind h
    obtain ⟨r,hr,h⟩ := splitBind h
    simp at h; subst n
    exact ⟨ia v.1 hl d.1,ib v.2 hr d.2⟩

theorem oscillation_ok {f : Oscillation} (ρ : ℕ → ℂ) (v : legal x)
    (h : cedar_checking.core.derivative.wave f x = ok t) :
    Rep ρ t (applyWave f (affine ρ x)) := by
  cases f <;> simp [cedar_checking.core.derivative.wave] at h <;> subst t <;> exact ⟨v,rfl⟩

theorem wave_slope_ok {f : Oscillation} (ρ : ℕ → ℂ) (v : legal x)
    (h : wave_slope f x = ok t) : Rep ρ t (waveSlope f (affine ρ x)) := by
  cases f <;> simp [wave_slope,neg,coeff_mk,mul] at h <;> subst t
  · exact ⟨v,rfl⟩
  · exact ⟨v,rfl⟩
  · exact (show Rep ρ (.Wave .Sin x) (Complex.sin (affine ρ x)) from ⟨v,rfl⟩).neg

theorem value_ok (v : valid ρ args e) (d : domain ρ e)
    (h : cedar_checking.core.derivative.value e = ok t) : Rep ρ t (eval ρ e) := by
  induction e generalizing t with
  | Constant c =>
    rw [cedar_checking.core.derivative.value] at h
    simp [Gaussian.Insts.CoreCloneClone.clone,ratClone] at h; subst t
    exact ⟨v,rfl⟩
  | Symbol i => rw [cedar_checking.core.derivative.value] at h; simp at h; subst t; exact ⟨trivial,rfl⟩
  | Log i a _ =>
    rw [cedar_checking.core.derivative.value] at h; simp at h; subst t
    exact ⟨trivial,by rw [meaning,eval,v.2.2,v.2.1]⟩
  | Wave f x =>
    rw [cedar_checking.core.derivative.value] at h
    simp only [copy_ok,bind_ok] at h
    exact oscillation_ok ρ v h
  | Chain f i a _ =>
    rw [cedar_checking.core.derivative.value] at h
    rw [eval,← v.2]
    exact oscillation_ok ρ (x := .Basis i) trivial h
  | Add a b ia ib | Product a b ia ib | Quotient a b ia ib =>
    rw [cedar_checking.core.derivative.value] at h
    obtain ⟨l,hl,h⟩ := splitBind h
    obtain ⟨r,hr,h⟩ := splitBind h
    simp [add,mul,cedar_checking.core.derivative.div,pow] at h; subst t
    have left := ia v.1 d.1 hl
    first
    | exact left.add (ib v.2 d.2 hr)
    | exact left.mul (ib v.2 d.2 hr)
    | exact left.div (ib v.2 d.2.1 hr) d.2.2
  | Power a n ia =>
    rw [cedar_checking.core.derivative.value] at h
    obtain ⟨l,hl,h⟩ := splitBind h
    simp [pow] at h; subst t
    exact (ia v d.1 hl).pow n d.2
