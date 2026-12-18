module
public import Verin.Verified.Exp.Radius
public import Verin.Verified.Poly.PowerIndex
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Exp
open Enclosure

open Real exponential

theorem components (m : Integer) (hm : valid m) (e : I64) {n : Nat} (cap : n ≤ limit)
    (fit : (value m).natAbs < 2^n) : dyadic.Dyadic.from_parts m e
    ⦃ success (fun a => Band e.val (e.val+n) a ∧ real a = value m * unit e.val) ⦄ := by
  apply spec_mono (from_parts m hm (fit.trans_le (Nat.pow_le_pow_right (by decide) cap)) e)
  intro r h a ea; obtain ⟨ha,eq⟩ := h a ea
  refine ⟨⟨ha.toCanonical,⟨_,eq⟩,?_⟩,eq⟩
  rw [eq,abs_mul,abs_of_pos (unit_pos _),unit_add,unit_nat,mul_comm (unit _)]
  apply mul_lt_mul_of_pos_right _ (unit_pos _)
  have : ((value m).natAbs:ℝ) < 2^n := by exact_mod_cast fit
  simpa using this

theorem unsigned (i : U64) : Integer.from_u64 i ⦃ z => valid z ∧ limbs z ≤ 1 ∧ value z = i.val ∧
    (value z).natAbs < 2^64 ⦄ := by
  apply spec_mono (Poly.zIndex i); rintro v ⟨⟨h,l⟩,e⟩
  exact ⟨h,l,e,by rw [e,Int.natAbs_natCast]; scalar_tac⟩

theorem to_ball {x p} (h : PointBound x p) : Point.to_ball p
    ⦃ success (Window (p.exponent.val-30) (p.exponent.val+block+1) (exp x)) ⦄ := by
  have := limit_eq; have := block_eq
  simp only [Point.to_ball,integer_clone,bind_ok,fixed.to_ball]
  take_ok (components p.value h.good p.exponent (by omega) h.small) with a ha
  apply spec_bind (unsigned p.error); rintro v ⟨hv,_,ev,fit⟩
  take_ok (components v hv p.exponent (by omega) fit) with b hb
  apply pack_ball ha.1 (hb.1.mono le_rfl (by omega)) (by omega)
  rw [ha.2,hb.2,ev]; push_cast; exact h.error

theorem outer {x p} (h : PointBound x p) :
    (do let u ← Integer.abs p.value
        let v ← Integer.from_u64 p.error
        let z ← arithmetic.Integer.add u v
        dyadic.Dyadic.from_parts z p.exponent)
    ⦃ success (fun a => Band p.exponent.val (p.exponent.val+↑(block+1)) a ∧ exp x ≤ real a) ⦄ := by
  have := limit_eq; have := block_eq; have := space
  apply spec_bind (absolute _ h.good); rintro u ⟨hu,eu⟩
  apply spec_bind (unsigned p.error); rintro v ⟨hv,lv,ev,fit⟩
  have ub : (value u).natAbs < 2^block := by
    rw [eu]; rcases le_total 0 (value p.value) with l|l
    · rw [abs_of_nonneg l]; exact h.small
    · rw [abs_of_nonpos l,Int.natAbs_neg]; exact h.small
  have sz := bits_le hu ub
  apply spec_bind (integer_add_spec u v hu hv (has_room (by omega)) (has_room (by omega)))
  rintro z ⟨hz,ez⟩
  have zb : (value z).natAbs < 2^(block+1) := by
    have := fit.trans_le (Nat.pow_le_pow_right (by decide : 0<2) (show 64 ≤ block by omega))
    rw [ez,pow_succ]; apply Nat.lt_of_le_of_lt (Int.natAbs_add_le _ _); omega
  apply spec_mono (components z hz _ (by omega) zb); intro r hr a ea
  obtain ⟨ha,eq⟩ := hr a ea; refine ⟨ha,?_⟩
  rw [eq,ez,eu,ev]; push_cast
  linarith [(abs_le.mp h.error).2,mul_le_mul_of_nonneg_right (le_abs_self (value p.value:ℝ)) (unit_pos p.exponent.val).le]
end Verin.Verified.Exp
