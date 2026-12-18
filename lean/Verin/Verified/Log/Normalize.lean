module
import all Aeneas.Std.Scalar.CheckedOps.Add
import all Aeneas.Std.Primitives
public import Verin.Verified.Log.Transform
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Log
open Enclosure Exp Real

structure Normal (x : ℝ) (y : D) (k : I64) : Prop where
  bd : Bounded y
  lo : 3/4 ≤ real y
  hi : real y ≤ 3/2
  eq : log x = log (real y) + k.val * log 2

theorem normal_of {x y k} (pos : 0 < x) (hy : Bounded y) (lo : 3/4 ≤ real y) (hi : real y ≤ 3/2)
    (eq : real y = x / unit k.val) : Normal x y k := by
  refine ⟨hy,lo,hi,?_⟩; rw [eq,log_div pos.ne' (unit_pos _).ne',unit,log_zpow]; ring

theorem threshold : dyadic.Dyadic.from_parts ⟨.Small 3#i64⟩ (-2)#i64
    ⦃ success (fun d => Bounded d ∧ real d = 3/4) ⦄ := by
  have fit : (3:Nat) < 2^limit := (by decide : 3 < 2^2).trans_le
    (Nat.pow_le_pow_right (by decide) (by rw [limit_eq]; decide))
  apply spec_mono (from_parts ⟨.Small 3#i64⟩ trivial fit (-2)#i64); intro r hr d ed
  obtain ⟨hd,e⟩ := hr d ed; exact ⟨hd,by norm_num [e,value,unit]⟩

set_option maxHeartbeats 1200000 in
theorem normalize (m : D) (hm : Bounded m) (em : -1048576 ≤ m.exponent.val ∧ m.exponent.val ≤ 1048576)
    (pos : 0 < real m) : logarithm.normalize m ⦃ success (fun p => Normal (real m) p.1 p.2) ⦄ := by
  have lim := limit_eq
  simp only [logarithm.normalize,dyadic.Dyadic.impl.exponent,dyadic.Dyadic.impl.mantissa,bind_ok]
  apply spec_bind (length _ hm.mant hm.cap); intro n hn; have sn := hn.le hm.fit
  apply spec_bind (UScalar.hcast_inBounds_spec .I64 n (by scalar_tac)); intro i hi
  have add := IScalar.add_spec (x := m.exponent) (y := i) (by scalar_tac) (by scalar_tac)
  cases e : m.exponent + i <;> simp [e] at add
  rename_i k
  have ht : Top m k.val := ⟨n.val,by omega,hn⟩
  have up := ht.upper; have low := ht.lower (mt (real_zero m).mpr pos.ne')
  rw [abs_of_pos pos] at up low
  simp only [I64.checked_add,core.num.checked_add_IScalar,e,lift,bind_ok]
  have opt : Aeneas.Std.Option.ofResult (ok k) = some k := by rfl
  simp only [opt,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  step as ⟨j,hj⟩
  take_ok (shift_dyadic m hm j) with a ha
  have ea : real a = real m/unit k.val := by rw [ha.2.1,hj,unit,unit,zpow_neg,div_eq_mul_inv]
  have l : 1/2 ≤ real a := by rw [ea,le_div_iff₀ (unit_pos _)]; linarith
  have u : real a < 1 := by rw [ea,div_lt_iff₀ (unit_pos _)]; linarith
  simp only [Integer.from_i64,Integer.small,bind_ok]
  take_ok threshold with d hd
  simp only [core.cmp.PartialOrd.lt.trait_default,core.cmp.PartialOrd.lt.default,core.cmp.PartialOrd.lt_body,
    dyadic.Dyadic.Insts.CoreCmpPartialOrdDyadic.partial_cmp]
  have cmp := cmp_pos a d ha.1 hd.1 (by linarith) (by rw [hd.2]; norm_num)
  cases cmpEq : dyadic.Dyadic.Insts.CoreCmpOrd.cmp a d <;> simp [cmpEq] at cmp
  simp [cmp,hd.2,compare_lt_iff_lt]; split
  · take_ok (shift_dyadic a ha.1 1#i64) with b hb
    step as ⟨t,hf⟩
    have eb : real b = real a * 2 := by rw [hb.2.1]; simp [unit]
    simp only [success_ok]
    apply normal_of pos hb.1 (by linarith) (by linarith)
    rw [eb,ea,hf]; simp [unit,zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0)]; field_simp
  · simp; exact normal_of pos ha.1 (by linarith) (by linarith) ea
end Verin.Verified.Log
