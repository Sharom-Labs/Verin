module
public import Verin.Verified.Trig.Machin
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Trig
open Enclosure Exp Real

open constants

structure PiApprox (w : Nat) (err : ℝ) (z : Integer) : Prop where
  good : valid z
  close : |(value z:ℝ)-2^w*π| ≤ err

theorem PiApprox.size {w e z} (h : PiApprox w e z) (le : e ≤ 3) : (value z).natAbs < 2^(w+3) := by
  have b := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := w)
  have p := mul_le_mul_of_nonneg_left Real.pi_le_four (by positivity : (0:ℝ) ≤ 2^w)
  have k : ((value z).natAbs:ℝ) < 2^(w+3) := by
    rw [Nat.cast_natAbs,Int.cast_abs,pow_add,abs_lt]; constructor <;>
      linarith [(abs_le.mp h.close).1,(abs_le.mp h.close).2,show (0:ℝ)<2^w*π by positivity]
  exact_mod_cast k

theorem drop {w : Nat} (n : U64) {e z} (h : PiApprox (w+n.val) e z) (r : room z) :
    fixed.shift_right z n ⦃ v => PiApprox w (1+e/2^n.val) v ⦄ := by
  apply spec_mono (truncation z h.good r n); rintro v ⟨hv,ev⟩
  refine ⟨hv,?_⟩; rw [ev]
  apply (abs_sub_le _ _ _).trans; apply add_le_add (signed_floor _ _)
  rw [show (value z:ℝ)/2^n.val-2^w*π = (value z-2^(w+n.val)*π)/2^n.val by rw [pow_add]; field_simp,
      abs_div,abs_of_pos (by positivity : (0:ℝ)<2^n.val)]
  exact div_le_div_of_nonneg_right h.close (by positivity)

theorem machin {a b z r s} {w : Nat} (g : U64) (hg : g.val ≤ 32) (ha : Arc 5 (w+g.val) a r) (hb : Arc 239 (w+g.val) b s)
    (hz : valid z) (ez : value z = value a * 2^4 - value b * 2^2) (rz : room z) (e : U64) (he : e.val = 16*r.val+4*s.val) :
    truncate z e g ⦃ success (PiApprox w 2) ⦄ := by
  have c : PiApprox (w+g.val) (16*r.val+4*s.val) z := by
    refine ⟨hz,?_⟩; rw [ez,abs_le]; push_cast
    have h := ha.error; have h₂ := hb.error
    norm_num at h h₂ ⊢
    have t := congrArg (fun x : ℝ => 2^(w+g.val)*x) Real.four_mul_arctan_inv_5_sub_arctan_inv_239
    constructor <;> linarith only [t,(abs_le.mp h).1,(abs_le.mp h).2,(abs_le.mp h₂).1,(abs_le.mp h₂).2]
  have fit := Nat.pow_lt_pow_right (by decide : 1 < 2) (show g.val < 64 by omega)
  unfold truncate; step as ⟨i,hi⟩; split
  · simp
  apply spec_bind (Trig.drop _ c rz); intro u hu; simp only [spec_ok,success_ok]
  have eq : i.val = 2^g.val := by rw [hi,Nat.shiftLeft_eq,one_mul,Nat.mod_eq_of_lt]; scalar_tac
  have le : (16:ℝ)*r.val+4*s.val ≤ 2^g.val := by
    exact_mod_cast (show 16*r.val+4*s.val ≤ 2^g.val by scalar_tac)
  exact ⟨hu.good,hu.close.trans (by linarith [div_le_one_of_le₀ le (by positivity)])⟩

set_option maxHeartbeats 1400000 in
theorem compute (w : U64) (hw : w.val ≤ limit) (run : Exec) (hr : ready (some run)) :
    compute_pi w run ⦃ success (PiApprox w.val 2) ⦄ := by
  have lim := limit_eq; have sp := space
  unfold compute_pi
  have guard : (if w ≤ 512#u64 then ok 13#u64 else ok 32#u64) ⦃ g => g.val ≤ 32 ⦄ := by
    split <;> simp
  apply spec_bind guard; intro g hg
  step as ⟨i,hi⟩
  take_ok (Trig.reciprocal 5#u64 9#u64 i run hr (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)) with u hu
  obtain ⟨a,r⟩ := u; simp only at hu; simp
  take_ok (Trig.reciprocal 239#u64 31#u64 i run hr (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)) with v hv
  obtain ⟨b,s⟩ := v; simp only at hv; simp [fixed.shift_left]
  have la := bits_le hu.good hu.size; have lb := bits_le hv.good hv.size
  apply spec_bind (left a hu.good 4#u64 (by scalar_tac)); rintro x ⟨hx,ex⟩
  apply spec_bind (left b hv.good 2#u64 (by scalar_tac)); rintro y ⟨hy,ey⟩
  have lx := shift_size hx ex; have ly := shift_size hy ey
  apply spec_bind (integer_subtract_spec x y hx hy (has_room (by scalar_tac)) (has_room (by scalar_tac)))
  rintro z ⟨hz,ez⟩
  have rz := (sub_cap (by scalar_tac) (by scalar_tac) hz ez).1
  have cr := hu.cap; have cs := hv.cap
  step as ⟨d,hd⟩; step as ⟨f,hf⟩; step as ⟨e,he⟩
  have eq : i.val = w.val+g.val := by scalar_tac
  rw [eq] at hu hv
  exact machin g hg hu hv hz (by rw [ez,ex,ey]; rfl) (has_room (by omega)) e (by scalar_tac)

/-- The cache supplies an entry and a shift, not a numerical axiom about π. -/
def Stored (w : U64) (v : Integer) : Prop :=
  ∃ (previous : Exec) (s k : U64) (z : Integer), ready (some previous) ∧
    s.val ≤ limit ∧ s.val = w.val+k.val ∧ compute_pi s previous = ok (.Ok z) ∧ fixed.shift_right z k = ok v

structure Environment (cache : cachedPiType) (plan : trigPlanType) (pick : quadrantType) (run : Exec) : Prop where
  lookup : ∀ w : U64, w.val ≤ 1048640 → cache w run ⦃ success (Stored w) ⦄
  tuning : ∀ m i p, plan m i p ⦃ _ => True ⦄
  proposal : ∀ m i a b, pick m i a b run ⦃ success (fun _ => True) ⦄

theorem cached {cache plan pick run} (env : Environment cache plan pick run) (w : U64) (hw : w.val ≤ 1048640) :
    cache w run ⦃ success (PiApprox w.val 3) ⦄ := by
  apply spec_mono (env.lookup w hw); intro r t v e
  obtain ⟨previous,s,k,z,hp,hs,es,computed,shifted⟩ := t v e
  have l := compute s hs previous hp
  rw [computed,spec_ok,success_ok,es] at l
  have := space; have rz := has_room (Nat.lt_of_le_of_lt (bits_le l.good (l.size (by norm_num))) (by omega))
  have c := Trig.drop k l rz
  rw [shifted,spec_ok] at c
  exact ⟨c.good,c.close.trans (by linarith [div_le_self (by norm_num : (0:ℝ) ≤ 2) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k.val))])⟩
end Verin.Verified.Trig
