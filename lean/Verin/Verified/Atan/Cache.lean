module
public import Verin.Verified.Atan.Eighth
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Atan
open Enclosure Exp Real

open constants

theorem compute {cache plan pick run} (env : Trig.Environment cache plan pick run) (hr : ready (some run))
    (j w : U64) (pj : 1 ≤ j.val) (lj : j.val ≤ 7) (hw : w.val ≤ 1048576) :
    compute_inverse_tangent_of_eighth cache j w run ⦃ success (Approx w.val (arctan (j.val/8)) 2) ⦄ := by
  have lim := limit_eq; have sp := space
  unfold compute_inverse_tangent_of_eighth; step as ⟨i,hi⟩; split
  · take_ok (evaluate j 8#u64 i pj lj (by scalar_tac) (by decide) (by omega) run hr) with a ha
    obtain ⟨v,e⟩ := a; obtain ⟨h,le⟩ := ha; simp only at h le; simp
    rw [hi] at h; apply finish _ (by omega) (e := e.val) (by exact_mod_cast (show e.val ≤ 2^32 by omega))
    simpa using h
  step as ⟨p,hp⟩; step as ⟨q,hq⟩
  take_ok (evaluate p q i (by omega) (by omega) (by omega) (by omega) (by omega) run hr) with a ha
  obtain ⟨v,e⟩ := a; obtain ⟨h,le⟩ := ha; simp only at h le; simp
  step as ⟨k,hk⟩
  take_ok (Trig.cached env k (by omega)) with u hu
  have he : (e.val:ℝ)+3 ≤ 2^32 := by exact_mod_cast (show e.val+3 ≤ 2^32 by omega)
  have lv := bits_le h.good (size h (by linarith)); have lu := bits_le hu.good (hu.size le_rfl)
  apply spec_bind (integer_subtract_spec u v hu.good h.good (has_room (by omega)) (has_room (by omega)))
  rintro z ⟨hz,ez⟩; unfold CONSTANT_ERROR; step as ⟨g,hg⟩
  apply finish _ (by omega) he; rw [← hi]; refine ⟨hz,?_⟩
  rw [hk] at hu; have a := (quarter hu (by omega : 2 ≤ i.val)).close
  rw [arctan_one] at a
  have b := h.close; rw [hp,hq,Nat.cast_sub (by omega)] at b
  push_cast at b
  rw [ez,Int.cast_sub,← complement _ (by positivity),mul_sub,sub_sub_sub_comm,abs_sub_comm]
  exact (abs_sub _ _).trans (add_le_add b a)

def Stored (cache : cachedPiType) (j w : U64) (v : Integer) : Prop :=
  ∃ (previous : Exec) (s k : U64) (z : Integer) (t : trigPlanType) (p : quadrantType),
    Trig.Environment cache t p previous ∧ ready (some previous) ∧ s.val ≤ 1048576 ∧ s.val = w.val+k.val ∧
    compute_inverse_tangent_of_eighth cache j s previous = ok (.Ok z) ∧ fixed.shift_right z k = ok v

structure Environment (cache : cachedPiType) (eighth : eighthType) (plan : atanScaleType) (run : Exec) : Prop where
  pi : ∃ t p, Trig.Environment cache t p run
  lookup : ∀ j w : U64, 1 ≤ j.val → j.val ≤ 7 → w.val ≤ 1048576 → eighth j w run ⦃ success (Stored cache j w) ⦄
  tuning : ∀ m p, plan m p ⦃ _ => True ⦄

theorem cached {cache eighth plan run} (env : Environment cache eighth plan run)
    (j w : U64) (pj : 1 ≤ j.val) (lj : j.val ≤ 7) (hw : w.val ≤ 1048576) :
    eighth j w run ⦃ success (Approx w.val (arctan (j.val/8)) 3) ⦄ := by
  apply spec_mono (env.lookup j w pj lj hw); intro r t v e
  obtain ⟨previous,s,k,z,u,p,tr,hp,hs,es,computed,shifted⟩ := t v e
  have l := compute tr hp j s pj lj hs
  rw [computed,spec_ok,success_ok,es] at l
  have := space; have := limit_eq
  have rz := has_room (Nat.lt_of_le_of_lt (bits_le l.good (size l (by norm_num))) (by omega))
  have c := Atan.drop k l rz
  rw [shifted,spec_ok] at c
  exact ⟨c.good,c.close.trans (by linarith [div_le_self (by norm_num : (0:ℝ) ≤ 2) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k.val))])⟩
end Verin.Verified.Atan
