module
public import Verin.Verified.GeneralGcd
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer
namespace Verin.Verified

def exactResult (a b : Integer) (r : core.result.Result Integer verin_execution.interrupt.Interrupt) :=
  ∃ z, r = .Ok z ∧ valid z ∧ value z * value b = value a ∧ limbs z ≤ limbs a

theorem exact_size {a b z : Integer} (hz : valid z) (nz : value b ≠ 0)
    (eq : value z * value b = value a) : limbs z ≤ limbs a := by
  apply limbs_mono hz; rw [← eq,Int.natAbs_mul]; exact Nat.le_mul_of_pos_right _ (by omega)

theorem signed_cancel (s t : Bool) (q b : Nat) :
    signed (s != t) q * signed t b = signed s (q*b) := by
  cases s <;> cases t <;> simp [signed]

@[step] theorem divide_exact_spec (a b : Integer) (ha : valid a) (hb : valid b)
    (nz : value b ≠ 0) (dvd : value b ∣ value a)
    (sa : limbs a < Usize.max) (sb : limbs b < Usize.max) (run : verin_execution.run.Run)
    (hr : ready (some run)) : arithmetic.Integer.divide_exact a b run ⦃ exactResult a b ⦄ := by
  suffices arithmetic.Integer.divide_exact a b run ⦃ r => ∃ z, r = .Ok z ∧ valid z ∧ value z * value b = value a ⦄ by
    apply spec_mono this
    rintro _ ⟨z,rfl,hz,e⟩; exact ⟨z,rfl,hz,e,exact_size hz nz e⟩
  have ax := words_size a ha sa
  have bx := words_size b hb sb
  have negx := negative a ha
  have negy := negative b hb
  have div := unsigned_division a b nz sa sb run hr
  have dv := Int.natAbs_dvd_natAbs.mpr dvd
  rcases a with ⟨x | ⟨an,av⟩⟩ <;> rcases b with ⟨y | ⟨bn,bv⟩⟩ <;> simp only [arithmetic.Integer.divide_exact]
  · simp only [value] at nz dvd ⊢
    step as ⟨u,hu⟩
    step as ⟨v,hv⟩
    step as ⟨q,hq⟩
    apply spec_bind (from_i128_spec q)
    rintro z ⟨hz,ez⟩
    simp only [spec_ok]
    exact ⟨z,rfl,hz,by change value z * y.val = x.val; rw [ez,hq,show u.val=x.val by scalar_tac,show v.val=y.val by scalar_tac,Int.tdiv_mul_cancel dvd]⟩
  all_goals
    apply spec_bind ax
    rintro ⟨_,_⟩ ⟨v,rfl,nv,lv,ev⟩
    apply spec_bind bx
    rintro ⟨_,_⟩ ⟨w,rfl,nw,lw,ew⟩
    apply spec_bind (div v w nv nw ev ew lv lw)
    rintro _ ⟨q,r,rfl,nq,_,lt,e⟩
    rw [← ev,← ew,← e] at dv
    have zero := Nat.eq_zero_of_dvd_of_lt ((Nat.dvd_add_right (dvd_mul_left _ _)).mp dv) lt
    rw [zero,Nat.add_zero] at e
    simp [core.result.Result.Insts.CoreOpsTry.branch]
    apply spec_bind negx
    intro s hs
    apply spec_bind negy
    intro t ht
    apply spec_bind (pack (s != t) q nq)
    rintro z ⟨hz,ez⟩
    simp only [spec_ok]
    refine ⟨z,rfl,hz,?_⟩
    change value z = signed (s != t) (mag q.val) at ez
    rw [← ev] at hs; rw [← ew] at ht
    rw [ez,← ht,signed_cancel,e,hs]

example (run : verin_execution.run.Run) (hr : ready (some run)) :
    arithmetic.Integer.divide_exact big big run ⦃ exactResult big big ⦄ := by
  have sz : limbs big < Usize.max := by simp [limbs,big]; scalar_tac
  exact divide_exact_spec _ _ big_valid big_valid (by simp [value,big,mag,low]) (dvd_refl _) sz sz run hr

end Verin.Verified
