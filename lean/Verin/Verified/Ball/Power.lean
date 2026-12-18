module
public import Verin.Verified.Ball.Division
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer dyadic scaled rounding
namespace Verin.Verified.Enclosure

open ball.functions

abbrev one : D := ⟨⟨.Small 1#i64⟩,0#i64⟩
@[simp] theorem one_eq : dyadic.Dyadic.ONE = ok one := by simp [dyadic.Dyadic.ONE,Integer.ONE,Integer.small,one]
@[simp] theorem one_val : real one = 1 := by simp [real,value,unit]

theorem one_bd : Bounded one := by
  refine ⟨⟨trivial,.inr rfl⟩,?_⟩
  exact precision.mono (n := 1) (by simp [precision,value]) (by rw [limit_eq]; decide)

theorem one_ball : ball.Ball.from_dyadic one ⦃ Holds 1 ⦄ := by simpa using point one one_bd

theorem reciprocal {a x} (h : Holds x a) (p : U64) (hp : p.val ≤ limit) (run : Exec) (hr : ready (some run)) :
    (do let u ← ball.Ball.from_dyadic one
        ball.arithmetic.Ball.divide u a p run) ⦃ success (fun z => x ≠ 0 ∧ Holds x⁻¹ z) ⦄ := by
  apply spec_bind one_ball; intro u hu
  simpa only [one_div] using div_ball hu h p hp run hr

theorem and_bit (v d : U64) (h : d.val = (v &&& 1#u64).val) : d.val = v.val % 2 := by
  rw [h,← Nat.and_one_is_mod]
  change (v.bv &&& (1 : BitVec 64)).toNat = _; rw [BitVec.toNat_and]; rfl

theorem scan (m : U64) (nz : 0 < m.val) : Ball.power_loop0 m 63#i32
    ⦃ i => 0 ≤ i.val ∧ i.val < 64 ∧ m.val/2^i.val.toNat = 1 ⦄ := by
  unfold Ball.power_loop0
  apply loop.spec_decr_nat (fun i => i.val.toNat) (fun i => 0 ≤ i.val ∧ i.val < 64 ∧ m.val/2^i.val.toNat < 2)
  · rintro i ⟨lo,hi,h⟩; simp only [Ball.power_loop0.body]
    step as ⟨w,hw⟩; step as ⟨d,hd⟩
    have bit := and_bit w d hd; rw [Nat.shiftRight_eq_div_pow] at hw
    split
    · have z : m.val / 2^i.val.toNat = 0 := by scalar_tac
      have pos : 0 < i.val := by by_contra! e; rw [show i.val.toNat = 0 by omega,pow_zero,Nat.div_one] at z; omega
      step as ⟨j,hj⟩
      rw [show i.val.toNat = j.val.toNat+1 by omega,pow_succ,← Nat.div_div_eq_div_mul] at z
      exact ⟨by omega,by omega,by omega,by omega⟩
    · simp only [spec_ok]; exact ⟨lo,hi,by scalar_tac⟩
  · change 0 ≤ (63:ℤ) ∧ (63:ℤ) < 64 ∧ m.val/2^63 < 2; scalar_tac

theorem exponent_abs (e : I64) :
    (if e ≥ 0#i64 then ok (IScalar.hcast .U64 e) else do
       let i ← lift (IScalar.cast .I128 e)
       let j ← -. i
       ok (IScalar.hcast .U64 j)) ⦃ m => m.val = e.val.natAbs ⦄ := by
  split
  · have h := IScalar.hcast_inBounds_spec .U64 e (by scalar_tac)
    simp only [lift,spec_ok] at h; simp only [spec_ok]; omega
  · signed_cast i hi; step as ⟨j,hj⟩
    have h := IScalar.hcast_inBounds_spec .U64 j (by scalar_tac)
    simp only [lift,spec_ok] at h; omega

theorem power_loop {a x} (h : Holds x a) (e : I64) (ne : e.val ≠ 0) (p : U64) (hp : p.val ≤ limit)
    (run : Exec) (hr : ready (some run)) (m : U64) (em : m.val = e.val.natAbs)
    (i : I32) (lo : 0 ≤ i.val) (hi : i.val < 64) (start : m.val / 2^i.val.toNat = 1) :
    Ball.power_loop1 a e p run m i a ⦃ success (fun z => (e.val < 0 → x ≠ 0) ∧ Holds (x^e.val) z) ⦄ := by
  unfold Ball.power_loop1
  apply loop.spec_decr_nat (fun (j,_) => j.val.toNat) (fun (j,b) =>
    0 ≤ j.val ∧ j.val < 64 ∧ Holds (x^(m.val/2^j.val.toNat)) b)
  · rintro ⟨j,b⟩ ⟨lj,hj,hb⟩
    have check := hr; change verin_execution.run.Run.check run = ok (.Ok ()) at check
    simp only [Ball.power_loop1.body,check,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    split
    · have pos : 0 < j.val := by scalar_tac
      step as ⟨k,hk⟩
      take_ok (mul_ball hb hb p hp run hr) with c hc
      step as ⟨w,hw⟩; step as ⟨d,hd⟩
      have bit := and_bit w d hd; rw [Nat.shiftRight_eq_div_pow] at hw
      have eq : m.val/2^k.val.toNat = m.val/2^j.val.toNat + m.val/2^j.val.toNat + d.val := by
        rw [show j.val.toNat = k.val.toNat+1 by omega,pow_succ,← Nat.div_div_eq_div_mul]; omega
      split
      · take_ok (mul_ball hc h p hp run hr) with u hu
        simp only [spec_ok]
        exact ⟨by omega,by omega,by rw [eq,show d.val = 1 by rename_i z; rw [z]; rfl,pow_add,pow_one,pow_add]; exact hu,by omega⟩
      · simp only [spec_ok]
        exact ⟨by omega,by omega,by rw [eq,show d.val = 0 by rename_i z; have ne : d.val ≠ 1 := fun h => z (UScalar.eq_of_val_eq h); omega,add_zero,pow_add]; exact hc,by omega⟩
    · have z : j.val.toNat = 0 := by scalar_tac
      rw [z,pow_zero,Nat.div_one,em] at hb
      split
      · have ep : 0 < e.val := by scalar_tac
        simp only [spec_ok,success_ok]; refine ⟨by omega,?_⟩
        rw [← zpow_natCast,Int.natCast_natAbs,abs_of_pos ep] at hb; exact hb
      · have en : e.val < 0 := by scalar_tac
        rw [one_eq,bind_ok]
        apply spec_bind one_ball; intro u hu
        apply spec_bind (div_ball hu hb p hp run hr); intro r hr'
        simp only [spec_ok]; intro v ev
        obtain ⟨nz,hv⟩ := hr' v ev
        refine ⟨fun _ => by intro eq; rw [eq,zero_pow (by omega : e.val.natAbs ≠ 0)] at nz; contradiction,?_⟩
        rw [one_div,← zpow_natCast,Int.natCast_natAbs,abs_of_neg en,zpow_neg,inv_inv] at hv; exact hv
  · exact ⟨lo,hi,by simpa [start]⟩

theorem power_ball {a x} (h : Holds x a) (e : I64) (p : U64) (hp : p.val ≤ limit)
    (run : Exec) (hr : ready (some run)) :
    Ball.power a e p run ⦃ success (fun z => (e.val < 0 → x ≠ 0) ∧ Holds (x^e.val) z) ⦄ := by
  unfold Ball.power; split
  · rename_i ez; subst e; rw [one_eq,bind_ok]; apply spec_bind one_ball; intro u hu; simp [hu]
  · have ne : e.val ≠ 0 := by scalar_tac
    apply spec_bind (exponent_abs e); intro m em
    apply spec_bind (scan m (by omega)); rintro i ⟨lo,hi,start⟩
    simpa [ball.Ball.Insts.CoreCloneClone.clone] using power_loop h e ne p hp run hr m em i lo hi start

end Verin.Verified.Enclosure
