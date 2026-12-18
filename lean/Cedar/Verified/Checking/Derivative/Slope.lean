module
public import Cedar.Verified.Checking.Derivative.Value
import all Cedar.Verified.Checking.Gaussian

@[expose] public noncomputable section
open Aeneas Std Result cedar_checking.core.derivative
open cedar_checking.core.euler (Term Linear Side)
open cedar_checking.core.gaussian
namespace Cedar.Verified.Checking.Derivative
open Euler Returned
variable {ρ : ℕ → ℂ} {e : Input} {x : Linear} {t : Term}
variable {args : ℕ → ℂ}

private theorem decrement {n k : I64} (h : (n - 1#i64 : Result I64) = ok k) :
    k.val = n.val - 1 := by
  have r := IScalar.sub_equiv n 1#i64
  rw [h] at r; simpa using r.2.1

private theorem square {a : ℂ} (v : Rep ρ t a) : Rep ρ (.Power t 2#i64) (a ^ 2) := by
  simpa using v.pow 2#i64 (.inr (by decide))

set_option maxHeartbeats 800000 in
/-- The *returned* Euler tree computes the analytic tangent. In particular
    none of its denominators can be zero on the indicated source domain. -/
theorem slope_ok (v : valid ρ args e) (d : domain ρ e)
    (h : slope e = ok t) : Rep ρ t (tangent ρ e) := by
  induction e generalizing t with
  | Constant c =>
    rw [cedar_checking.core.derivative.slope] at h; simp [zero_mk] at h; subst t
    exact zero_ok ρ
  | Symbol i => rw [cedar_checking.core.derivative.slope] at h; exact seed_ok ρ h
  | Wave f x =>
    rw [cedar_checking.core.derivative.slope] at h
    simp only [copy_ok,bind_ok] at h
    obtain ⟨l,hl,h⟩ := splitBind h
    obtain ⟨r,hr,h⟩ := splitBind h
    simp [mul] at h; subst t
    exact (wave_slope_ok ρ v hl).mul (rate_ok ρ v hr)
  | Chain f i a ia =>
    rw [cedar_checking.core.derivative.slope] at h
    obtain ⟨l,hl,h⟩ := splitBind h
    obtain ⟨r,hr,h⟩ := splitBind h
    simp [mul] at h; subst t
    rw [tangent,← v.2]
    exact (wave_slope_ok ρ (x := .Basis i) trivial hl).mul (ia v.1 d hr)
  | Log i a ia =>
    rw [cedar_checking.core.derivative.slope] at h
    obtain ⟨l,hl,h⟩ := splitBind h
    obtain ⟨r,hr,h⟩ := splitBind h
    simp [cedar_checking.core.derivative.div,pow,mul] at h; subst t
    exact (ia v.1 d.1 hl).div (value_ok v.1 d.1 hr) d.2
  | Add a b ia ib =>
    rw [cedar_checking.core.derivative.slope] at h
    obtain ⟨l,hl,h⟩ := splitBind h
    obtain ⟨r,hr,h⟩ := splitBind h
    simp [add] at h; subst t
    exact (ia v.1 d.1 hl).add (ib v.2 d.2 hr)
  | Product a b ia ib | Quotient a b ia ib =>
    rw [cedar_checking.core.derivative.slope] at h
    simp only [mul,add,neg,coeff_mk,cedar_checking.core.derivative.div,pow,bind_ok] at h
    obtain ⟨da,hda,h⟩ := splitBind h
    obtain ⟨y,hy,h⟩ := splitBind h
    obtain ⟨x,hx,h⟩ := splitBind h
    obtain ⟨db,hdb,h⟩ := splitBind h
    simp at h; subst t
    have dx := ia v.1 d.1 hda
    have vx := value_ok v.1 d.1 hx
    first
    | exact (dx.mul (value_ok v.2 d.2 hy)).add (vx.mul (ib v.2 d.2 hdb))
    |
      have vy := value_ok v.2 d.2.1 hy
      have dy := ib v.2 d.2.1 hdb
      rw [tangent,sub_eq_add_neg]
      exact ((dx.mul vy).add (vx.mul dy).neg).div (square vy) (pow_ne_zero _ d.2.2)
  | Power a n ia =>
    rw [cedar_checking.core.derivative.slope] at h
    split at h
    · rename_i hn; subst n
      simp [zero_mk] at h; subst t
      simpa [tangent] using! zero_ok ρ
    rename_i hn
    simp only [coeff_mk,mul,pow,bind_ok] at h
    obtain ⟨x,hx,h⟩ := splitBind h
    obtain ⟨k,hk,h⟩ := splitBind h
    obtain ⟨da,hda,h⟩ := splitBind h
    simp at h; subst t
    have sub := decrement hk
    have okPow : eval ρ a ≠ 0 ∨ 0 ≤ k.val := by
      rcases d.2 with hz|hp
      · exact .inl hz
      · right; have nn : n.val ≠ 0 := by scalar_tac
        omega
    rw [tangent,← sub]
    exact ((coeff_ok ρ n).mul ((value_ok (e := a) v d.1 hx).pow k okPow)).mul (ia v d.1 hda)
