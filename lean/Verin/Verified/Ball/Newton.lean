module
public import Verin.Verified.Ball.Power
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer dyadic scaled rounding
namespace Verin.Verified.Enclosure

open magnitude.square_root

theorem newton_step {n r q t : Nat} (_pos : 0 < r) (rem : t < r) (eq : q*r+t = n) :
    Nat.sqrt n ≤ (r+q)/2 ∧ (r ≤ (r+q)/2 → r ≤ Nat.sqrt n) := by
  constructor
  · by_contra! lt
    have h : r+q+1 ≤ 2*Nat.sqrt n := by omega
    have sq : 2*Nat.sqrt n*r ≤ r*r + Nat.sqrt n*Nat.sqrt n := by
      rcases le_total r (Nat.sqrt n) with h|h
      · nlinarith [Nat.mul_le_mul_right r h,Nat.mul_le_mul_left (Nat.sqrt n) h]
      · nlinarith [Nat.mul_le_mul_right (Nat.sqrt n) h,Nat.mul_le_mul_left r h]
    nlinarith [Nat.mul_le_mul_right r h,Nat.sqrt_le n]
  · intro h; rw [Nat.le_sqrt]
    have := Nat.mul_le_mul_right r (show r ≤ q by omega); omega

def RootResult (n : Nat) (out : core.result.Result (Words × Bool) verin_execution.interrupt.Interrupt) :=
  ∃ w b, out = .Ok (w,b) ∧ normalized w.val ∧ mag w.val = Nat.sqrt n ∧
    (b = true ↔ mag w.val * mag w.val = n)

set_option maxHeartbeats 1000000 in
theorem newton (a : View) (na : normalized a.val) (pos : 0 < mag a.val) (fit : a.val.length ≤ limit)
    (r : Words) (nr : normalized r.val) (lo : Nat.sqrt (mag a.val) ≤ mag r.val) (lr : r.val.length ≤ limit)
    (run : Exec) (hr : ready (some run)) : floor_square_root_loop a run r ⦃ RootResult (mag a.val) ⦄ := by
  have sz := space
  have check := hr; change verin_execution.run.Run.check run = ok (.Ok ()) at check
  unfold floor_square_root_loop
  apply loop.spec_decr_nat (fun w => mag w.val) (fun w => normalized w.val ∧
    Nat.sqrt (mag a.val) ≤ mag w.val ∧ w.val.length ≤ limit)
  · rintro w ⟨nw,lw,sw⟩
    have pw : 0 < mag w.val := (Nat.le_sqrt.mpr (show 1*1 ≤ mag a.val by omega)).trans lw
    have nd : normalized w.deref.val := by simpa [alloc.vec.Vec.deref] using nw
    have ld : w.deref.val.length ≤ limit := by simpa [alloc.vec.Vec.deref] using sw
    simp only [floor_square_root_loop.body,check,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    apply spec_bind (divide_all a w.deref na nd (by simpa [alloc.vec.Vec.deref] using pw) (by omega) (by omega) _ hr)
    rintro _ ⟨q,t,rfl,nq,_,rem,e⟩; simp [alloc.vec.Vec.deref] at rem e
    have lq := length_bound nq (Nat.lt_of_le_of_lt (show mag q.val ≤ mag a.val by
      have := Nat.le_mul_of_pos_right (mag q.val) pw; omega) (mag_bound _))
    simp
    apply spec_bind (add_spec w.deref q.deref (by omega) (by simp [alloc.vec.Vec.deref]; omega))
    intro u eu; simp [alloc.vec.Vec.deref] at eu
    apply spec_bind (right_shift u.deref 1#u64); rintro v ⟨nv,ev⟩
    simp [alloc.vec.Vec.deref,eu] at ev
    apply spec_bind (magnitude_compare_spec v.deref w.deref (by simpa [alloc.vec.Vec.deref] using nv) nd)
    intro o eo; simp [alloc.vec.Vec.deref] at eo
    have step' := newton_step pw rem e
    rw [← ev] at step'
    by_cases lt : mag v.val < mag w.val
    · rw [compare_lt_iff_lt.mpr lt] at eo
      simp [eo,magnitude.is_less]; exact ⟨nv,step'.1,(length_bound nv (lt.trans (mag_bound _))).trans sw,lt⟩
    have eq : mag w.val = Nat.sqrt (mag a.val) := Nat.le_antisymm (step'.2 (by omega)) lw
    have nlt : magnitude.is_less o = ok false := by
      have ne : o ≠ .lt := by rw [eo,Ne,compare_lt_iff_lt]; exact lt
      cases o <;> simp_all [magnitude.is_less]
    rw [nlt]; simp only [bind_ok,Bool.false_eq_true,ite_false]
    apply spec_bind (multiply_words _ _ _ hr (by omega)); rintro _ ⟨s,rfl,ns,es⟩
    simp only [bind_ok]
    apply spec_bind (magnitude_compare_spec s.deref a (by simpa [alloc.vec.Vec.deref] using ns) na)
    intro cmp ec; simp [alloc.vec.Vec.deref,es] at ec
    have test : magnitude.is_equal cmp = ok (decide (mag w.val*mag w.val = mag a.val)) := by
      have h : cmp = .eq ↔ mag w.val*mag w.val = mag a.val := by rw [ec]; simp
      cases cmp <;> simp [magnitude.is_equal,← h]
    rw [test]; simp only [bind_ok,spec_ok]; exact ⟨_,_,rfl,nw,eq,by simp⟩
  · exact ⟨nr,lo,lr⟩
end Verin.Verified.Enclosure
