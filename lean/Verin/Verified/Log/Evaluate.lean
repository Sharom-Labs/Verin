module
public import Verin.Verified.Log.Atanh
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Log
open Enclosure Exp Real

open logarithm

theorem stop {w b : Nat} (h : 0 < b) : w+1 ≤ b*(2*((w+b)/b/2)+1) := by
  have lt := Nat.lt_mul_div_succ (w+b) h
  have le : (w+b)/b ≤ 2*((w+b)/b/2)+1 := by omega
  have := Nat.mul_le_mul_left b le
  rw [Nat.mul_add,Nat.mul_one] at lt; omega

theorem atanh (z : Integer) (hz : valid z) (w : U64) (hw : w.val ≤ limit) (pw : 8 ≤ w.val)
    (small : |reduced z w.val| ≤ 1/4) (run : Exec) (hr : ready (some run)) :
    twice_inverse_hyperbolic_tangent z w run
    ⦃ success (fun v => Estimate w.val (ratio (reduced z w.val)) v.1 v.2) ⦄ := by
  have lim := limit_eq; have sp := space
  simp only [twice_inverse_hyperbolic_tangent,zero_eq _ hz,bind_ok,decide_eq_true_eq]
  split
  · rename_i eq; simp [Integer.ZERO,Integer.small]; exact ⟨trivial,by simp [value],by unfold reduced; rw [eq]; simp [ratio,value]⟩
  have fit : (value z).natAbs < 2^(w.val-1) := by
    have u := small; rw [reduced,abs_div,abs_of_pos (by positivity : (0:ℝ)<2^w.val),div_le_iff₀ (by positivity)] at u
    rw [show w.val = w.val-1+1 by omega,pow_succ] at u
    have t : ((value z).natAbs:ℝ) < 2^(w.val-1) := by
      rw [Nat.cast_natAbs,Int.cast_abs]; linarith [show (0:ℝ)<2^(w.val-1) by positivity]
    exact_mod_cast t
  have sz := bits_le hz fit
  have len : fixed.bits z ⦃ b => Span (value z).natAbs b.val ⦄ := length _ hz (by unfold workspace; omega)
  cases e : fixed.bits z <;> simp [e] at len
  rename_i b; have lt := len.le fit
  simp only [bind_ok]; step as ⟨d,hd⟩; step as ⟨i,hi⟩; step as ⟨j,hj⟩; step as ⟨n,hn⟩
  have ns : n.val ≤ 2*limit := by have := Nat.div_le_self i.val d.val; omega
  have st : w.val+1 ≤ d.val*(2*n.val+1) := by rw [hn,hj,hi]; exact stop (by omega)
  have tailBound := tail (abs_nonneg _) small (b := d.val) (by
    rw [hd]; simpa using small_u (x := z) (w := w.val) (s := 0) len.1 (by omega)) st
  apply spec_bind (Exp.width w (by omega)); intro m hm
  take_ok (from_int z hz (has_room (by omega)) m) with a ha
  simp only [limbs.Magnitude.Insts.CoreCloneClone.clone,Aeneas.Std.bind_assoc]
  apply spec_bind (clone_spec _); rintro v rfl; simp only [bind_ok]
  have la := ha.1
  apply spec_bind (multiply_shift_spec a a w _ rfl (by omega)); rintro ⟨r,q,p⟩ h; cases r with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok _ =>
    obtain ⟨lq,eq⟩ := h rfl; simp only at lq eq
    simp [negative_eq z hz]
    apply atanh_loop a q p w n _ run hr hw ns (by omega) lq small _ _ eq tailBound
    · simp [reduced,abs_div,ha.2]; field_simp
    · simp [reduced,div_lt_iff₀ (by positivity : (0:ℝ)<2^w.val)]
end Verin.Verified.Log
