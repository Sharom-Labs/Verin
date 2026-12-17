module
public import Cedar.Verified.Log.Output
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer cedar_elementary_functions.enclosure
namespace Cedar.Verified.Log
open Enclosure Exp Real

open logarithm

theorem finish {cache plan run} (env : Environment cache plan run) (hr : ready (some run))
    {x y k z m e} {w : U64} (hw : w.val ≤ 1048576) (hy : Normal x y k)
    (hz : Transformed (real y) w.val z) (he : Estimate w.val (ratio (reduced z w.val)) m e) :
    logarithm.finish cache m e k w run ⦃ success (fun v => Output (log x) v.1 v.2.1 v.2.2) ⦄ := by
  have sp := space; have lim := limit_eq
  unfold logarithm.finish
  step as ⟨i,hi⟩; step as ⟨j,hj⟩
  apply spec_bind (perturb k); intro d hd; have sk : k.val.natAbs ≤ 2^63 := by scalar_tac
  step as ⟨b,hb⟩; step as ⟨u,hu⟩; split
  · simp
  have up : u.val = 2^64-1 := by rw [hu]; rfl
  have bound (r : U64) (h : r.val = b.val) : (r.val:ℝ) = e.val + 5 + 3*|(k.val:ℝ)| := by
    have : r.val = e.val + 5 + 3*k.val.natAbs := by scalar_tac
    rw [this]; push_cast; simp
  split
  · take_ok (cached_two env w hw) with l hl
    simp only [Integer.from_i64,Integer.small,bind_ok]
    let a : Integer := ⟨.Small k⟩
    have ka : limbs a ≤ 1 := by simp [limbs,a]; split <;> omega
    have sl := hl.size (by norm_num); have ll := bits_le hl.good sl
    apply spec_bind (multiply_spec l a hl.good trivial run hr (by omega))
    rintro _ ⟨v,rfl,hv,ev⟩; simp only [bind_ok]
    have lv := product_limbs hv ev; have lm := bits_le he.good he.fit
    apply spec_bind (integer_add_spec _ _ he.good hv (has_room (by omega)) (has_room (by omega)))
    rintro t ⟨ht,et⟩
    apply spec_bind (UScalar.cast_inBounds_spec .U64 b (by scalar_tac)); intro r er
    simp only [spec_ok,success_ok]; refine ⟨hw,ht,?_,finish_error hy hz he hl.close ?_ (bound r er)⟩
    · have fit : (value v).natAbs < 2^(w.val+128) := by
        rw [ev,Int.natAbs_mul,show value a = k.val by rfl]
        have ck := Nat.mul_lt_mul_of_lt_of_le sl sk (by positivity : 0 < 2^63)
        rw [← pow_add] at ck; exact ck.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      rw [et,show w.val+129 = w.val+128+1 by omega,pow_succ]
      apply Nat.lt_of_le_of_lt (Int.natAbs_add_le _ _); have := he.fit; omega
    · rw [et,ev,show value a = k.val by rfl]; push_cast; rfl
  · have eq : k.val = 0 := by scalar_tac
    apply spec_bind (UScalar.cast_inBounds_spec .U64 b (by scalar_tac)); intro r er
    simp only [spec_ok,success_ok]
    exact ⟨hw,he.good,he.fit.trans_le (Nat.pow_le_pow_right (by decide) (by omega)),
      finish_error hy hz he (a := 2^w.val*log 2) (by simp) (by simp [eq]) (bound r er)⟩

theorem point_spec {cache plan run} (env : Environment cache plan run) (hr : ready (some run))
    (m : D) (hm : Bounded m) (em : -1048576 ≤ m.exponent.val ∧ m.exponent.val ≤ 1048576)
    (pos : 0 < real m) (p : U64) : logarithm.point cache plan m p run
    ⦃ success (fun v => Output (log (real m)) v.1 v.2.1 v.2.2) ⦄ := by
  have := limit_eq
  unfold logarithm.point
  take_ok (Log.normalize m hm em pos) with d hd
  obtain ⟨y,k⟩ := d; simp only at hd; simp
  take_ok (env.tuning y k p) with w _hw
  split
  · simp
  split
  · simp
  have hw : w.val ≤ 1048576 := by scalar_tac
  have pw : 8 ≤ w.val := by scalar_tac
  take_ok (Log.transform y hd.bd hd.lo hd.hi w (by omega) pw run hr) with z hz
  take_ok (atanh z hz.good w (by omega) pw hz.small run hr) with t ht
  obtain ⟨m',e⟩ := t; exact Log.finish env hr hw hd hz ht
end Cedar.Verified.Log
