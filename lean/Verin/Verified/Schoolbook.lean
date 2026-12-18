module
public import Verin.Verified.Row
@[expose] public section
open Aeneas Std Result WP verin_arithmetic magnitude.multiplication
namespace Verin.Verified

abbrev Run := Option verin_execution.run.Run

def ready (run : Run) : Prop := magnitude.checkpoint run = ok (.Ok ())

def product (a b : View) (r : core.result.Result Words verin_execution.interrupt.Interrupt) :=
  ∃ w, r = .Ok w ∧ normalized w.val ∧ mag w.val = mag a.val * mag b.val

theorem rows (a b : View) (run : Run) (hr : ready run) (period : Usize) (v : Words)
    (hv : v.val.length = a.val.length + b.val.length) (hz : mag v.val = 0)
    (hc : clearFrom v.val 0) :
    schoolbook_loop0 a b run period v 0#usize ⦃ product a b ⦄ := by
  have same : schoolbook_loop0_loop1 = schoolbook_loop0_loop0 := by
    unfold schoolbook_loop0_loop1 schoolbook_loop0_loop0
    simp only [schoolbook_loop0_loop1.body,schoolbook_loop0_loop0.body]
  have size := v.property
  unfold ready at hr
  unfold schoolbook_loop0
  apply loop.spec_decr_nat (fun (_,i) => b.val.length - i.val)
    (fun (w,i) => i.val ≤ b.val.length ∧ w.val.length = v.val.length ∧
      clearFrom w.val (i.val+a.val.length) ∧ mag w.val = mag a.val * low b.val i.val)
  · rintro ⟨w,i⟩ ⟨hi,hw,clear,e⟩
    simp only [schoolbook_loop0.body]
    split
    · have lt : i.val < b.val.length := by scalar_tac
      simp [core.num.Usize.is_multiple_of,UScalar.is_multiple_of,hr,
        core.result.Result.Insts.CoreOpsTry.branch,same]
      step as ⟨x,hx⟩
      step as ⟨f,hf⟩
      apply spec_bind (row_spec a w i f (by omega) (by scalar_tac) clear)
      rintro ⟨u,c⟩ ⟨hu,cu,bc,eu⟩
      simp only at hu cu bc eu
      step as ⟨j,hj⟩
      step as ⟨_,back,_,hb⟩
      step as ⟨d,hd⟩
      step as ⟨k,hk⟩
      have jval : j.val = i.val + a.val.length := by scalar_tac
      have de : d.val = c.val := by scalar_tac
      have fe : f.val = x.val := by scalar_tac
      have changed := mag_set u.val j.val d (by omega)
      rw [cu _ (by omega) _,Nat.zero_mul,Nat.add_zero,de,jval,eu,e,fe] at changed
      simp [hb,hu,hw]
      refine ⟨by omega,clear_set _ _ _ _ (by omega) ?_,?_,by omega⟩
      · intro m hm; exact cu m (by omega)
      · rw [jval,changed,hk,low_succ _ _ lt,← hx]; ring
    · apply spec_bind (trim_all w)
      rintro u ⟨nu,eu⟩
      have eq : i.val = b.val.length := by scalar_tac
      rw [eq] at e
      simp only [spec_ok]
      exact ⟨u,rfl,nu,eu.trans e⟩
  · simp [hz,low]; intro j _ hj; exact hc j (by omega) hj

theorem zero_mag (n : Nat) : mag (List.replicate n 0#u64) = 0 := by
  induction n with
  | zero => simp [mag,low]
  | succ n ih => rw [List.replicate_succ',mag_push,ih]; simp

theorem schoolbook_spec (a b : View) (run : Run) (hr : ready run)
    (pos : 0 < a.val.length) (fit : a.val.length + b.val.length ≤ Usize.max) :
    schoolbook a b run ⦃ product a b ⦄ := by
  unfold schoolbook PRODUCTS_PER_CHECK magnitude.zeroed
  step as ⟨q,hq⟩
  have qb := Nat.div_le_self 16384 a.val.length
  step as ⟨period,hp⟩
  step as ⟨n,hn⟩
  apply spec_bind (alloc.vec.from_elem_global_spec _ _ _ rfl)
  rintro v ⟨hv,len⟩
  apply rows _ _ _ hr
  · scalar_tac
  · rw [hv,zero_mag]
  · intro j _ hj; simp [hv]

/-- The exact length range that dispatches to the two nested loops. -/
def usesSchoolbook (m n : Nat) : Prop :=
  2 ≤ min m n ∧ min m n < 32 ∧ m + n ≤ Usize.max

theorem dispatch (a b : View) (run : Run) (hr : ready run)
    (h : usesSchoolbook a.val.length b.val.length) :
    multiply a b run ⦃ product a b ⦄ := by
  unfold usesSchoolbook at h
  have an : a.val.length ≠ 0 := by omega
  have bn : b.val.length ≠ 0 := by omega
  rw [multiply.eq_1]
  simp [core.slice.Slice.is_empty, an,bn,KARATSUBA_THRESHOLD]
  split
  · have lt : b.val.length < 32 := by scalar_tac
    have ne : b.len ≠ 1#usize := by scalar_tac
    simpa [lt,ne] using schoolbook_spec a b run hr (by omega) h.2.2
  · have lt : a.val.length < 32 := by scalar_tac
    have ne : a.len ≠ 1#usize := by scalar_tac
    have swap : product b a = product a b := by
      funext r; simp [product,Nat.mul_comm (mag b.val)]
    simpa [lt,ne,swap] using
      schoolbook_spec b a run hr (by omega) (by omega)

end Verin.Verified
