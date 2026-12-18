module
public import Verin.Verified.Ball.FromRat
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer dyadic scaled rounding
namespace Verin.Verified.Enclosure

open rational

def exponentFit (d : D) := |d.exponent.val| ≤ 4*(limit:ℤ)

def Regular (a : B) := exponentFit a.midpoint ∧ exponentFit a.radius

theorem near {a b : Scaled} (ha : |a.exponent.val| ≤ 4*(limit:ℤ)) (hb : |b.exponent.val| ≤ 4*(limit:ℤ)) : close a b := by
  rw [abs_le] at ha hb; unfold close; omega

theorem scale_bound {s : Scaled} {n : Nat} (h : |scaledValue s| < unit (s.exponent.val+n)) :
    (value s.mantissa).natAbs < 2^n := by
  rw [scaledValue,abs_mul,abs_of_pos (unit_pos _),unit_add,unit_nat,mul_comm (unit _)] at h
  have l := (mul_lt_mul_iff_left₀ (unit_pos _)).mp h
  exact_mod_cast (show ((value s.mantissa).natAbs:ℝ) < 2^n by simpa)

structure Work (s : Scaled) : Prop where
  light : Light s
  exp : |s.exponent.val| ≤ 4*(limit:ℤ)
  fit : (value s.mantissa).natAbs < 2^(10*limit)

theorem Work.rat {s : Scaled} (h : Work s) : Scaled.to_rational s
    ⦃ r => Fits r (2*(10*limit)+1) ∧ (ratValue r:ℝ) = scaledValue s ⦄ :=
  scaled_rat s h.light.good _ (by rw [limit_eq]; decide) (by omega) h.fit (by have := h.exp; omega)

theorem word_budget {x : Integer} {n : Nat} (h : valid x) (b : (value x).natAbs < 2^(10*n)) : limbs x ≤ n :=
  limbs_le h (b.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

theorem dyadic_sum {a b : D} (ha : Bounded a) (hb : Bounded b) (fa : exponentFit a) (fb : exponentFit b)
    (t : Scaled) (ht : Light t) (et : t.exponent = (widen b).exponent) (vt : |scaledValue t| = |real b|) :
    Scaled.add (widen a) t ⦃ z => Work z ∧ scaledValue z = real a + scaledValue t ⦄ := by
  have ea : |(widen a).exponent.val| ≤ 4*(limit:ℤ) := by rw [widen_exp]; exact fa
  have eb : |t.exponent.val| ≤ 4*(limit:ℤ) := by rw [et,widen_exp]; exact fb
  apply spec_mono (scaled_add _ _ ha.light ht (near ea eb)); intro z hz
  have ez : |z.exponent.val| ≤ 4*(limit:ℤ) := by rcases hz.source with h|h <;> rw [h] <;> assumption
  have eq := hz.eq; rw [widen_real] at eq
  have small : (value z.mantissa).natAbs < 2^(10*limit) := by
    apply scale_bound
    have l := real_upper ha.fit; have r := real_upper hb.fit
    unfold exponentFit at fa fb; rw [abs_le] at fa fb ez
    have u := l.trans_le (unit_mono.mpr (show a.exponent.val+limit ≤ 5*(limit:ℤ) by omega))
    have v := r.trans_le (unit_mono.mpr (show b.exponent.val+limit ≤ 5*(limit:ℤ) by omega))
    rw [eq]; apply (abs_add_le _ _).trans_lt; rw [vt]
    apply _root_.lt_of_lt_of_le _ (unit_mono.mpr (show 5*(limit:ℤ)+1 ≤ z.exponent.val+↑(10*limit) by have := limit_eq; omega))
    rw [unit_add,show unit 1 = 2 by simp [unit]]; linarith
  have size := word_budget hz.good small
  have eb' := abs_le.mp ez; have := limit_eq
  exact ⟨⟨⟨hz.good,size,by omega,by omega⟩,ez,small⟩,eq⟩

theorem enclosure {x a} (h : Holds x a) (f : Regular a) : ball.Ball.enclosure a
    ⦃ p => Fits p.1 (2*(10*limit)+1) ∧ Fits p.2 (2*(10*limit)+1) ∧
      (ratValue p.1:ℝ) = real a.midpoint-real a.radius ∧ (ratValue p.2:ℝ) = real a.midpoint+real a.radius ⦄ := by
  simp only [ball.Ball.enclosure,of_eq,bind_ok]
  apply spec_bind (scaled_neg _ h.rad.bd.light); rintro t ⟨ht,et,vt⟩
  apply spec_bind (dyadic_sum h.mid h.rad.bd f.1 f.2 t ht et (by simp [vt])); rintro u ⟨hu,eu⟩
  apply spec_bind hu.rat; rintro l ⟨hl,el⟩
  apply spec_bind (dyadic_sum h.mid h.rad.bd f.1 f.2 _ h.rad.bd.light rfl (by simp)); rintro v ⟨hv,ev⟩
  apply spec_bind hv.rat; rintro r ⟨hr,er⟩; simp [hl,hr,el,er,eu,ev,vt,sub_eq_add_neg]
end Verin.Verified.Enclosure
