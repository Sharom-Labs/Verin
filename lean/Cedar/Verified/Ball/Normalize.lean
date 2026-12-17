module
public import Cedar.Verified.Ball.Value
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer dyadic scaled rounding
namespace Cedar.Verified.Enclosure

abbrev D := dyadic.Dyadic

theorem strip (x : Integer) (hx : valid x) (rx : room x) (k : U64)
    (t : twos (value x).natAbs k.val) :
    (if k = 0#u64 then ok x else bits.Integer.shift_right_toward_zero x k)
    ⦃ z => valid z ∧ (value z).natAbs % 2 = 1 ∧ value x = value z * 2^k.val ⦄ := by
  have spec := truncation x hx rx k
  have eq : (if k = 0#u64 then ok x else bits.Integer.shift_right_toward_zero x k) =
      bits.Integer.shift_right_toward_zero x k := by
    split
    · rename_i e; rw [e,bits.Integer.shift_right_toward_zero]; simp [integer_clone]
    · rfl
  rw [eq]; apply spec_mono spec
  rintro z ⟨hz,ez⟩
  obtain ⟨u,eu,odd⟩ := t
  rw [eu,Nat.mul_div_cancel _ (Nat.two_pow_pos _)] at ez
  have e : |value x| = (u:ℤ) * 2^k.val := by simpa using congrArg (fun n : Nat => (n : ℤ)) eu
  refine ⟨hz,by rw [ez]; simp [signed]; split <;> simpa using odd,?_⟩
  rw [ez]; simp [signed]; split
  · rw [abs_of_neg (by omega)] at e; omega
  · rw [abs_of_nonneg (by omega)] at e; exact e

structure Normalized (x : Integer) (e : ℤ) (d : D) : Prop extends Canonical d where
  eq : real d = (value x : ℝ)*unit e
  size : (value d.mantissa).natAbs ≤ (value x).natAbs

theorem Normalized.short {x e d} (h : Normalized x e d) {p : Nat} (pos : 0 < p)
    (le : (value x).natAbs ≤ 2^p) : precision d p := by
  have l := h.size
  unfold precision; rcases h.reduced with ⟨z,_⟩|odd
  · rw [z]; exact Nat.two_pow_pos _
  have even : 2 ∣ 2^p := dvd_pow_self _ (by omega)
  omega

theorem normalized_of (x z : Integer) (e : ℤ) (k : U64) (f : I64) (ef : f.val = e+k.val)
    (hz : valid z) (odd : (value z).natAbs % 2 = 1) (eq : value x = value z * 2^k.val) :
    Normalized x e ⟨z,f⟩ := by
  refine ⟨⟨hz,.inr odd⟩,?_,?_⟩
  · simp [real,eq,ef,unit_add]; ring
  · change (value z).natAbs ≤ _
    rw [eq,Int.natAbs_mul]; exact Nat.le_mul_of_pos_right _ (by simp)

theorem normalize (x : Integer) (hx : valid x) (cap : workspace (limbs x)) (e : I128)
    (safe : e.val ≤ 2^125) : dyadic.Dyadic.normalize x e ⦃ success (Normalized x e.val) ⦄ := by
  unfold dyadic.Dyadic.normalize
  rw [zero_eq _ hx]; simp only [bind_ok,decide_eq_true_eq]
  split
  · rename_i z; simp only [zero_def,bind_ok,spec_ok,success_ok]
    exact ⟨zero_good,by simp [z],Nat.zero_le _⟩
  rename_i nz
  apply spec_bind (trailing x hx cap nz); intro k ht
  apply spec_bind (UScalar.hcast_inBounds_spec .I128 k (by scalar_tac)); intro i hi
  step as ⟨f,hf⟩; step as ⟨lo,hl⟩
  have l : lo.val = -9223372036854775808 := by rw [hl]; rfl
  split
  · simp
  step as ⟨up,hu⟩
  have u : up.val = 9223372036854775807 := by rw [hu]; rfl
  split
  · simp
  apply spec_bind (strip x hx (has_room (by have := cap.1; omega)) k ht)
  rintro z ⟨hz,odd,eq⟩
  apply spec_bind (IScalar.cast_inBounds_spec .I64 f (by scalar_tac)); intro g hg
  simp only [spec_ok,success_ok]
  exact normalized_of x z e.val k g (by omega) hz odd eq
end Cedar.Verified.Enclosure
