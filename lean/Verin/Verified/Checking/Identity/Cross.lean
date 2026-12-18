module
public import Verin.Verified.Checking.Identity.Domains

@[expose] public noncomputable section
open Aeneas Std Result verin_checking.core.identity
open verin_polynomials.multivariate
namespace Verin.Verified.Checking.Identity
open Poly (Exec)
open Poly.Multivariate Returned
variable {n : ℕ} {o : Order} {run : Exec}
variable {a b c d z : GaussianPolynomial}

theorem crossDifference (ha : Valid n o a) (hb : Valid n o b) (hc : Valid n o c) (hd : Valid n o d)
    (h : cross_difference a b c d run = ok (.Ok z)) :
    Represents n o z (poly n a * poly n d - poly n c * poly n b) := by
  simp only [cross_difference,core.result.Result.Insts.CoreOpsTry.branch] at h
  pair_return l,hl from h
  pair_return r,hr from h
  have left := multiply ha hd hl
  have right := multiply hc hb hr
  rw [← left.2,← right.2]; exact subtract left.1 right.1 h

theorem crossProducts (ha : Valid n o a) (hb : Valid n o b) (hc : Valid n o c) (hd : Valid n o d)
    (h : cross_products a b c d run = ok (.Ok true)) :
    poly n b ≠ 0 ∧ poly n d ≠ 0 ∧ poly n a * poly n d = poly n c * poly n b := by
  simp only [cross_products,pairZero hb,pairZero hd,bind_ok,decide_eq_true_eq,
    core.result.Result.Insts.CoreOpsTry.branch] at h
  split at h
  · simp at h
  split at h
  · simp at h
  pair_return v,hv from h
  have r := crossDifference ha hb hc hd hv
  simp [pairZero r.1,r.2,sub_eq_zero] at h
  exact ⟨by assumption,by assumption,h⟩

/-- Lowering a not-equal guard is valid only where both arguments are defined. -/
theorem differenceNonzero (ha : Valid n o a) (hb : Valid n o b) (hc : Valid n o c) (hd : Valid n o d)
    (h : cross_difference a b c d run = ok (.Ok z)) (φ : GPoly n →+* ℂ)
    (l : φ (poly n b) ≠ 0) (r : φ (poly n d) ≠ 0) :
    φ (poly n z) ≠ 0 ↔ φ (poly n a) / φ (poly n b) ≠ φ (poly n c) / φ (poly n d) := by
  rw [(crossDifference ha hb hc hd h).2,map_sub,map_mul,map_mul,Ne,Ne,sub_eq_zero,div_eq_div_iff l r]

/-- The two obstruction lists include both denominators, inherited restrictions
    and unshared guards. Common definedness (including partial atoms) is external. -/
theorem identity_sound {s t : Guards} (ha : Valid n o a) (hb : Valid n o b)
    (hc : Valid n o c) (hd : Valid n o d) (hs : WellFormed n o s) (ht : WellFormed n o t)
    (cross : cross_products a b c d run = ok (.Ok true))
    (lr : vanish_together s t run = ok (.Ok true)) (rl : vanish_together t s run = ok (.Ok true))
    (φ : GPoly n →+* ℂ) :
    (Avoids φ s ↔ Avoids φ t) ∧ (φ (poly n b) ≠ 0 → φ (poly n d) ≠ 0 →
      φ (poly n a) / φ (poly n b) = φ (poly n c) / φ (poly n d)) := by
  refine ⟨⟨vanishTogether ht hs rl,vanishTogether hs ht lr⟩,fun l r => ?_⟩
  rw [div_eq_div_iff l r,← map_mul,← map_mul,(crossProducts ha hb hc hd cross).2.2]
