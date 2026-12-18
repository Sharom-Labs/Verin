module
public import Verin.Verified.Ball.RootMath
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer dyadic scaled rounding
namespace Verin.Verified.Enclosure

theorem root_shift (w l : I128) (hw : 0 ≤ w.val ∧ w.val ≤ 2^80) (hl : 0 ≤ l.val) :
    (if l < w then do
      let d ← w - l
      let s ← d + 1#i128
      s / 2#i128
    else ok 0#i128) ⦃ k => 0 ≤ k.val ∧ w.val ≤ l.val + 2*k.val ∧ k.val ≤ w.val ⦄ := by
  split
  · step as ⟨d,hd⟩; step as ⟨s,hs⟩; step as ⟨k,hk⟩
    rw [Int.tdiv_eq_ediv_of_nonneg (by scalar_tac)] at hk; scalar_tac
  · simp only [spec_ok]; scalar_tac

theorem shifted_fit {m n : ℤ} {b c k : Nat} (en : n = m*2^k) (fm : m.natAbs < 2^b)
    (le : b+k ≤ c) : n.natAbs < 2^c := by
  rw [en,Int.natAbs_mul,Int.natAbs_pow]
  apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) le)
  rw [pow_add]; exact Nat.mul_lt_mul_of_pos_right fm (Nat.two_pow_pos _)

set_option maxHeartbeats 2000000 in
theorem root_round (a : D) (ha : Bounded a) (p : U64) (hp : p.val ≤ limit) (mode : Rounding)
    (run : Exec) (hr : ready (some run)) :
    rounded.Dyadic.square_root_rounded a p mode run ⦃ success (Rounded (Real.sqrt (real a)) p.val mode) ⦄ := by
  simp only [rounded.Dyadic.square_root_rounded,dyadic.Dyadic.is_negative,negative_eq _ ha.mant,
    is_zero ha,bind_ok,decide_eq_true_eq,zero_def,dyadic.Dyadic.impl.mantissa,integer_clone,
    dyadic.Dyadic.impl.exponent]
  split
  · simp
  split
  · simp
  rename_i nonneg; split
  · rename_i z; simp only [spec_ok,success_ok]
    exact rounded_exact zero_good (zero_short _) (by simp [z]) mode
  rename_i nz
  have pos : 0 < real a := by have := mt (real_lt a).mp nonneg; exact _root_.lt_of_le_of_ne (_root_.le_of_not_gt this) (Ne.symm nz)
  signed_cast e he; step as ⟨r,hr'⟩
  apply spec_bind (even_exponent a ha e r he hr')
  rintro ⟨m,f⟩ ⟨hm,fm,em,even,safe⟩; simp only at hm fm em even safe
  have mp : 0 < value m := by
    rw [em] at pos; have := pos_of_mul_pos_left pos (unit_pos _).le; exact_mod_cast this
  have sz := space; have lim := limit_eq.le; have lp : 10 ≤ limit := by rw [limit_eq]; decide
  wide_cast v hv; step as ⟨d,hd⟩; step as ⟨w,hw⟩
  apply spec_bind (length _ hm (cap_of hm fm (capacity (by omega)))); intro i hi
  have li := hi.le fm; wide_cast l hl
  apply spec_bind (root_shift w l (by omega) (by omega)); rintro s ⟨ps,ge,us⟩
  step as ⟨t,ht⟩; step as ⟨total,htotal⟩; step as ⟨mx,hmx⟩
  split
  · simp
  apply spec_bind (IScalar.hcast_inBounds_spec .U64 t (by scalar_tac)); intro k hk
  have lm := bits_le hm fm
  apply spec_bind (left m hm k (by omega)); rintro n ⟨hn,en⟩
  have np : 0 < value n := by rw [en]; positivity
  have fn' : (value n).natAbs < 2^(8*limit) := by
    exact shifted_fit en fm (by omega)
  apply spec_bind (floor_root n hn np fn' run hr)
  rintro _ ⟨q,b,rfl,hq,eq,eb⟩; simp [core.result.Result.Insts.CoreOpsTry.branch]
  step as ⟨g,hg⟩; step as ⟨j,hj⟩
  have ej : 2*j.val = f.val-k.val := by
    have dv : 2 ∣ g.val := by omega
    rw [hj]; have := Int.tdiv_mul_cancel dv; omega
  have large : 2^p.val ≤ (value q).natAbs := by
    rw [eq,Int.natAbs_natCast,en]; exact square_size mp hi (by omega)
  have cap : workspace (limbs q) := by
    apply (cap_of hn fn' (capacity (by omega))).down (limbs_mono hq _)
    rw [eq,Int.natAbs_natCast]; exact Nat.sqrt_le_self _
  apply scaled_round _ hq cap (by simp only; rw [abs_le] at safe; omega)
  have mat : real a = value n * unit (2*j.val) := by
    rw [em,en,show f.val = 2*j.val+k.val by omega,unit_add,unit_nat]; push_cast; ring
  rw [mat]; exact sqrt_input _ _ _ np eq eb large
end Verin.Verified.Enclosure
