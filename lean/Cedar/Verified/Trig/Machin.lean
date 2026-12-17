module
public import Cedar.Verified.Trig.Atan
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer cedar_elementary_functions.enclosure
namespace Cedar.Verified.Trig
open Enclosure Exp Real

open constants

theorem sum_size {a : S} {n : Nat} (h : Sized n a) {v : Integer} (e : value v = difference a) :
    (value v).natAbs < weight n := by
  have x : number a.positive < weight (count a.positive) := mag_bound _
  have y : number a.negative < weight (count a.negative) := mag_bound _
  rw [h.1] at x; rw [h.2] at y; rw [e,difference]; omega

structure Arc (k w : Nat) (a : Integer) (e : U64) : Prop where
  good : valid a
  size : (value a).natAbs < 2^(w+128)
  error : |(value a:ℝ)-2^w*arctan (k:ℝ)⁻¹| ≤ e.val
  cap : e.val ≤ 6*limit+1

set_option maxHeartbeats 1500000 in
theorem atan_loop (k n : U64) (p t : M) (s : S) (run : Exec) (hr : ready (some run))
    (pk : 2 ≤ k.val) (sk : k.val ≤ 239) (sn : n.val ≤ 2*limit) {w : Nat} (sw : w ≤ 2*limit)
    (stop : 2^w ≤ k.val^(2*n.val+1)) (l : count p = (w+4)/64+1) (lt : count t = count p)
    (ls : Sized (count p) s) (es : difference s = 0) (ep : number p = digit w k.val 0) :
    atan_sum k n p t s run ⦃ success (fun z => Arc k.val w z.1 z.2) ⦄ := by
  have lim := limit_eq; have sp := space
  unfold atan_sum atan_sum_loop
  apply loop.spec_decr_nat (fun (_,_,_,j) => n.val-j.val) (fun (a,b,c,j) =>
    j.val ≤ n.val ∧ count a = count p ∧ count b = count p ∧ Sized (count p) c ∧
    number a = digit w k.val j.val ∧ |(difference c:ℝ)-2^w*atanSum (k.val:ℝ)⁻¹ j.val| ≤ j.val)
  · rintro ⟨a,b,c,j⟩ ⟨le,la,lb,lc,ea,ec⟩; simp only [atan_sum_loop.body]; split
    · have ltj : j.val < n.val := by scalar_tac
      simp only [check_ok run hr,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,limbs.Magnitude.divide_from]
      step as ⟨i,hi⟩; step as ⟨d,hd⟩
      apply spec_bind (assign b a (by omega)); intro y ey; subst y
      apply spec_bind (divide_spec a d (by omega)); rintro q ⟨lq,eq⟩
      step as ⟨f,hf⟩
      mut_ok (Exp.accumulate c q (decide (f = 1#u64)) lc (by omega)) with v hv
      step as ⟨kk,hkk⟩
      apply spec_bind (divide_spec a kk (by rw [hkk]; positivity)); rintro u ⟨lu,eu⟩
      step as ⟨m,hm⟩
      refine ⟨by omega,by omega,by omega,hv.1,?_,?_,by omega⟩
      · rw [eu,ea,hkk,hm]; exact digit_next _ _ _
      · rw [hm]; apply atan_step (by omega) ec
        rw [hv.2,eq,ea,hd,hi,show decide (f = 1#u64) = decide (j.val%2=1) by scalar_tac]
    · have ej : j.val = n.val := by scalar_tac
      rw [ej] at ec
      apply spec_bind (total c lc (by omega)); rintro v ⟨hv,ev,_⟩
      step as ⟨i,hi⟩; step as ⟨e,he⟩
      simp only [success_ok]; refine ⟨hv,?_,?_,by omega⟩
      · exact (sum_size lc ev).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      · rw [ev,he,hi]; push_cast
        have tail := atan_stop pk stop
        linarith [(abs_sub_le _ _ _).trans (add_le_add ec tail)]
  · simp [lt,ls,ep,es,atanSum]

theorem reciprocal (k b w : U64) (run : Exec) (hr : ready (some run))
    (pk : 2 ≤ k.val) (sk : k.val ≤ 239) (pb : 1 ≤ b.val) (sb : b.val ≤ 7)
    (base : 2^b.val ≤ k.val) (sw : w.val ≤ limit+32) :
    inverse_tangent_of_reciprocal k b w run ⦃ success (fun z => Arc k.val w.val z.1 z.2) ⦄ := by
  have := limit_eq
  unfold inverse_tangent_of_reciprocal
  step as ⟨i,hi⟩; step as ⟨j,hj⟩
  have cap := Nat.div_le_self w.val i.val
  step as ⟨n,hn⟩
  have sn : n.val ≤ 2*limit := by have := Nat.div_le_self w.val i.val; omega
  have stop : 2^w.val ≤ k.val^(2*n.val+1) := by
    apply _root_.le_trans _ (Nat.pow_le_pow_left base _); rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have h := Nat.lt_mul_div_succ w.val (show 0 < i.val by omega)
    rw [← hj,← hn,hi] at h; nlinarith
  apply spec_bind (Exp.width w (by omega)); intro m hm
  apply spec_bind (Exp.pow_two w (by omega)); rintro u ⟨hu,ru,eu⟩
  take_ok (from_int u hu ru m) with a ha
  apply spec_bind (divide_spec a k (by omega)); rintro p ⟨lp,ep⟩
  apply spec_bind (empty m); rintro t ⟨lt,_⟩
  apply spec_bind (init m); rintro s ⟨ls,es⟩
  have l := lp.trans ha.1
  apply atan_loop k n p t s run hr pk sk sn (by omega) stop (l.trans hm) (lt.trans l.symm) (by rw [l]; exact ls) es
  rw [ep,ha.2,eu,Int.natAbs_pow]; simp [digit]
end Cedar.Verified.Trig
