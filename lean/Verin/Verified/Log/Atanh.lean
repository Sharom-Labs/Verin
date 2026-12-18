module
public import Verin.Verified.Log.Series
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Log
open Enclosure Exp Real

open logarithm

structure Estimate (w : Nat) (x : ℝ) (m : Integer) (e : U64) : Prop where
  good : valid m
  fit : (value m).natAbs < 2^(w+128)
  error : |(value m:ℝ)-2^w*x| ≤ e.val

theorem signed_int (m : M) (b : Bool) : limbs.Magnitude.to_integer m b
    ⦃ z => valid z ∧ value z = signed b (number m) ⦄ := by
  simp only [limbs.Magnitude.to_integer,Integer.from_sign_and_limbs]
  apply spec_bind (clone_spec _); rintro v rfl
  simpa [number,digits,signed] using pack_all b m.limbs

theorem signed_size {m : M} {b : Bool} {z : Integer} (e : value z = signed b (number m)) :
    (value z).natAbs < weight (count m) := by
  have h : number m < weight (count m) := mag_bound _
  cases b <;> simpa [e,signed] using h

set_option maxHeartbeats 1600000 in
theorem atanh_loop (p q : M) (buf : Words) (w n : U64) (neg : Bool) (run : Exec) (hr : ready (some run))
    (small : w.val ≤ limit) (ln : n.val ≤ 2*limit) (l : count p = (w.val+4)/64+1) (lq : count q = count p)
    {z : ℝ} (hz : |z| ≤ 1/4) (ep : (number p:ℝ) = 2^w.val*|z|) (hn : neg = decide (z < 0))
    (eq : number q = number p * number p / 2^w.val)
    (tailBound : |2^w.val*series |z| n.val-2^w.val*(1/2*ratio |z|)| ≤ 1) :
    atanh_sum p q buf w n neg run ⦃ success (fun v => Estimate w.val (ratio z) v.1 v.2) ⦄ := by
  have lim := limit_eq; have sp := space
  have sq : (number p:ℝ)*number p/2^w.val = 2^w.val*|z|^2 := by rw [ep]; field_simp
  have hq := floor_error (number p*number p) (2^w.val) (by positivity)
  rw [← eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,sq] at hq
  have lo : (number q:ℝ) ≤ 2^w.val*|z|^2 := by
    rw [← sq,le_div_iff₀ (by positivity),eq]; exact_mod_cast Nat.div_mul_le_self _ _
  unfold atanh_sum atanh_sum_loop
  apply spec_bind (Exp.width w (by omega)); intro m hm
  apply spec_bind (empty m); rintro u ⟨lu,eu⟩
  apply loop.spec_decr_nat (fun (_,_,_,_,j) => n.val-j.val) (fun (a,_,b,c,j) =>
    j.val ≤ n.val ∧ count a = count p ∧ count b = count p ∧ count c = count p ∧
    |(number a:ℝ)-2^w.val*|z|^(2*j.val+1)| ≤ 3 ∧ |(number c:ℝ)-2^w.val*series |z| j.val| ≤ 4*j.val)
  · rintro ⟨a,f,b,c,j⟩ ⟨le,la,lb,lc,ea,ec⟩; simp only [atanh_sum_loop.body]; split
    · have lt : j.val < n.val := by scalar_tac
      apply spec_bind (log_term_spec c b a j run hr (by omega) (by omega) (by omega))
      rintro ⟨r,d,t⟩ hd; cases r with
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      | Ok _ =>
        obtain ⟨ld,lt',ed⟩ := hd rfl; simp only at ld lt' ed; simp [core.result.Result.Insts.CoreOpsTry.branch]
        apply spec_bind (multiply_shift_spec a q w f (by omega) (by omega)); rintro ⟨r,y,g⟩ hy
        cases r with
        | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        | Ok _ =>
          obtain ⟨ly,ey⟩ := hy rfl; simp only at ly ey; simp
          step as ⟨k,hk⟩
          refine ⟨by omega,by omega,by omega,by omega,?_,?_,by omega⟩ <;> rw [hk]
          · exact next_power (abs_nonneg _) hz hq lo ea ey
          · exact next_sum ec ea ed
    · have ej : j.val = n.val := by scalar_tac
      rw [ej] at ec
      apply spec_bind (signed_int c neg); rintro v ⟨hv,ev⟩
      have sz := signed_size ev; have len := limbs_le hv sz
      apply spec_bind (integer_add_spec v v hv hv (has_room (by omega)) (has_room (by omega)))
      rintro x ⟨hx,ex⟩; step as ⟨i,hi⟩; step as ⟨e,he⟩
      simp only [success_ok]; refine ⟨hx,?_,?_⟩
      · rw [ex]; apply Nat.lt_of_le_of_lt (Int.natAbs_add_le _ _)
        apply _root_.lt_of_lt_of_le (b := 2^(64*count c+1))
        · rw [pow_succ]; unfold weight at sz; omega
        · exact Nat.pow_le_pow_right (by decide) (by omega)
      · rw [ex,ev,Int.cast_add,he,hi]; push_cast; exact signed_result ec tailBound hn
  · simp [ep,eu,series,lu,hm,l]
end Verin.Verified.Log
