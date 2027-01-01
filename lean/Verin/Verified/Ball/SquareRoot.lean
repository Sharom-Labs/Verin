module
public import Verin.Verified.Ball.Scale
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer dyadic scaled rounding
namespace Verin.Verified.Enclosure

/-- The exact endpoint computations must have room to align their exponents. -/
def endpointBudget (a : B) := close (widen a.midpoint) (widen a.radius) ∨ real a.radius = 0 ∨ real a.midpoint = 0

theorem add_or_zero (a b : Scaled) (ha : Light a) (hb : Light b)
    (safe : close a b ∨ scaledValue b = 0 ∨ scaledValue a = 0) : Scaled.add a b ⦃ Sum a b ⦄ := by
  by_cases h : close a b
  · exact scaled_add a b ha hb h
  simp [h,scaledValue,(unit_pos _).ne'] at safe
  simp only [Scaled.add,zero_eq _ ha.good,zero_eq _ hb.good,bind_ok,scaled_clone,decide_eq_true_eq]
  split
  · rename_i z; simp only [spec_ok]
    exact ⟨hb.good,hb.cap,by have := hb.upper; omega,by simp [scaledValue,z],by intros; contradiction,.inr rfl⟩
  · have z : value b.mantissa = 0 := by tauto
    rw [ite_eq_left z]; simp only [spec_ok]
    exact ⟨ha.good,ha.cap,by have := ha.upper; omega,by simp [scaledValue,z],by intros; contradiction,.inl rfl⟩

set_option maxHeartbeats 1900000 in
theorem sqrt_ball {a x} (h : Holds x a) (safe : endpointBudget a) (p : U64) (hp : p.val ≤ limit)
    (run : Exec) (hr : ready (some run)) : ball.functions.Ball.square_root a p run
    ⦃ success (fun z => 0 ≤ x ∧ Holds (Real.sqrt x) z) ⦄ := by
  have mem := abs_le.mp h.mem; have rp0 := h.rad.pos
  unfold ball.functions.Ball.square_root
  apply spec_bind (far h.mid h.rad.bd); rintro (_|_) -
  swap
  · simp
  simp only [Bool.false_eq_true,ite_false,of_eq,bind_ok]
  apply spec_bind (add_or_zero _ _ h.mid.light h.rad.bd.light (by simpa [endpointBudget] using safe))
  intro s hs; apply spec_bind (scaled_sign _ hs.good); intro i hi
  apply spec_bind (scaled_neg _ h.rad.bd.light); rintro neg ⟨hn,en,vn⟩
  apply spec_bind (add_or_zero _ _ h.mid.light hn (by simpa [close,en,vn,endpointBudget] using safe))
  intro t ht; apply spec_bind (scaled_sign _ ht.good); intro j hj
  rw [ht.eq,vn,widen_real,widen_real,← sub_eq_add_neg] at hj
  split
  · simp
  split
  · simp
  have jn : ¬ j.val < 0 := by scalar_tac
  have le := mt hj.1.mpr jn
  have px : 0 ≤ x := by linarith
  rw [show (fun z => 0 ≤ x ∧ Holds (Real.sqrt x) z) = Holds (Real.sqrt x) by funext; simp [px]]
  split
  · have eq := hj.2.1.mp (by scalar_tac)
    rw [is_zero h.mid,bind_ok]; split
    · rename_i z; simp only [decide_eq_true_eq] at z
      rw [zero_def,bind_ok]; apply spec_bind (point _ zero_bound); intro u hu
      simp only [spec_ok,success_ok]; rw [show x = 0 by linarith,Real.sqrt_zero,← zero_val]; exact hu
    take_ok (add_round _ _ h.mid h.rad.bd p hp .TowardPositiveInfinity) with pair add
    obtain ⟨d,o⟩ := pair; simp
    have bd : Bounded d := add.bounded hp
    have high : x ≤ real d := (show x ≤ real a.midpoint+real a.radius by linarith).trans (add.upper bd.cap)
    take_ok (root_round d bd p hp .TowardPositiveInfinity run hr) with pair root
    obtain ⟨u,o⟩ := pair; simp
    have bu : Bounded u := root.bounded hp
    have up : Real.sqrt x ≤ real u := (Real.sqrt_le_sqrt high).trans (root.upper bu.cap)
    take_ok (shift_dyadic u bu (-1)#i64) with m hm
    have e := hm.2.1
    rw [show unit ((-1)#i64 : I64).val = 2⁻¹ by change unit (-1) = _; simp [unit]] at e
    have mp : 0 ≤ real m := by linarith [Real.sqrt_nonneg x]
    take_ok (upper_round m hm.1 mp) with r hrad
    simp only [spec_ok,success_ok]; refine ⟨hm.1,hrad.toRadius,?_⟩
    simp only [contains,abs_le]; constructor <;> linarith [hrad.bound,Real.sqrt_nonneg x]
  · rename_i ne; have nj : j.val ≠ 0 := fun e => ne (IScalar.eq_of_val_eq e)
    have gap := sub_pos.mp (hj.2.2.mp (by omega))
    take_ok (root_round _ h.mid p hp .Nearest run hr) with pair root
    obtain ⟨d,o⟩ := pair; simp
    have bd : Bounded d := root.bounded hp
    take_ok (rounding_bound root hp) with e he
    have err : |real d-Real.sqrt (real a.midpoint)| ≤ real e := he.bound
    rw [is_zero h.rad.bd,bind_ok]; split
    · rename_i z; simp only [decide_eq_true_eq] at z
      simp only [spec_ok,success_ok]; refine ⟨bd,he.toRadius,?_⟩
      simp only [contains,show x = real a.midpoint by linarith,abs_sub_comm _ (real d)]; exact err
    take_ok (lower_sub _ _ h.mid h.rad.bd gap) with l hl
    take_ok (root_round _ hl.bd rp rp_le .TowardNegativeInfinity run hr) with pair down
    obtain ⟨u,o⟩ := pair; simp
    have lower : Lower (Real.sqrt (real l)) u := lower_of down (Real.sqrt_pos.mpr hl.positive)
    take_ok (twice u lower.toRadius) with v hv
    take_ok (upper_div _ _ h.rad hv.1 run hr) with t ht
    take_ok (upper_add _ _ he.toRadius ht.toRadius) with r hr'
    have de := sqrt_error h.mem gap lower.positive (lower.bound.trans (Real.sqrt_le_sqrt hl.bound))
    rw [← hv.2] at de
    simp only [spec_ok,success_ok]; refine ⟨bd,hr'.toRadius,?_⟩
    have ex := abs_le.mp (de.trans ht.bound); have em := abs_le.mp err
    simp only [contains,abs_le]; constructor <;> linarith [hr'.bound]
end Verin.Verified.Enclosure
