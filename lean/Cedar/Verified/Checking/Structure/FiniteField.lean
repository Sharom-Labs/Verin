module
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.RingTheory.Polynomial.GaussLemma

/-! Mathematical criterion for the bounded Frobenius certificate. The
certificate must replay a genuine Bézout identity for each degree. Its
implementation can reduce the powers modulo `f` without changing the test. -/
@[expose] public noncomputable section
namespace Cedar.Verified.Checking.Structure
open Polynomial

variable {K : Type} [Field K] [Finite K]

theorem irreducible_of_frobenius {f : K[X]} (hn : 0 < f.natDegree)
    (h : ∀ i, 0 < i → 2 * i ≤ f.natDegree → IsCoprime f (X ^ Nat.card K ^ i - X)) :
    Irreducible f := by
  refine ⟨fun u => (natDegree_eq_zero_of_isUnit u).not_gt hn, ?_⟩
  intro a b eq
  have ha : a ≠ 0 := fun z => ne_zero_of_natDegree_gt hn (by simp [eq,z])
  have hb : b ≠ 0 := fun z => ne_zero_of_natDegree_gt hn (by simp [eq,z])
  have ed : f.natDegree = a.natDegree + b.natDegree := by rw [eq, natDegree_mul ha hb]
  have exclude (g : K[X]) (hg : g ∣ f) (small : 2 * g.natDegree ≤ f.natDegree) : IsUnit g := by
    have gz : g ≠ 0 := ne_zero_of_dvd_ne_zero (ne_zero_of_natDegree_gt hn) hg
    apply isUnit_iff_degree_eq_zero.mpr
    rw [degree_eq_natDegree gz, Nat.cast_eq_zero]
    by_contra nz
    obtain ⟨d, hi, hd⟩ := exists_irreducible_of_natDegree_pos (Nat.pos_of_ne_zero nz)
    have hnz := ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero nz : 0 < g.natDegree)
    have hdg := natDegree_le_of_dvd hd hnz
    have hfrob := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (dvd_refl d.natDegree)
    exact hi.not_isUnit ((h _ hi.natDegree_pos (by omega)).isUnit_of_dvd' (hd.trans hg) hfrob)
  by_cases hle : a.natDegree ≤ b.natDegree
  · exact Or.inl (exclude a ⟨b,eq⟩ (by omega))
  · exact Or.inr (exclude b ⟨a,by rw [eq, mul_comm]⟩ (by omega))

omit [Finite K] in
/-- Reduction into a field proves irreducibility over ℚ when the integer
polynomial is primitive and its degree is preserved. This does not require
that the input be monic. -/
theorem irreducible_rat_of_reduction {f : ℤ[X]} (hprim : f.IsPrimitive)
    (preserved : (f.map (Int.castRingHom K)).natDegree = f.natDegree)
    (hirr : Irreducible (f.map (Int.castRingHom K))) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  apply (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp
  refine ⟨fun hu => hirr.not_isUnit ((mapRingHom (Int.castRingHom K)).isUnit_map hu), ?_⟩
  intro a b eq
  let φ := Int.castRingHom K
  have prod : f.map φ = a.map φ * b.map φ := by rw [eq, Polynomial.map_mul]
  have hma : a.map φ ≠ 0 := fun ha => hirr.ne_zero (by rw [prod, ha, zero_mul])
  have hmb : b.map φ ≠ 0 := fun hb => hirr.ne_zero (by rw [prod, hb, mul_zero])
  have ha : a ≠ 0 := fun h => hma (by rw [h, Polynomial.map_zero])
  have hb : b ≠ 0 := fun h => hmb (by rw [h, Polynomial.map_zero])
  have ed : (a.map φ).natDegree + (b.map φ).natDegree = a.natDegree + b.natDegree := by
    rw [← natDegree_mul hma hmb, ← prod, preserved, eq, natDegree_mul ha hb]
  have lea : (a.map φ).natDegree ≤ a.natDegree := natDegree_map_le
  have leb : (b.map φ).natDegree ≤ b.natDegree := natDegree_map_le
  have hu (g : ℤ[X]) (div : g ∣ f) (dg : g.natDegree = 0) : IsUnit g := by
    rw [eq_C_of_natDegree_eq_zero dg]
    apply IsUnit.map
    exact hprim _ ((eq_C_of_natDegree_eq_zero dg) ▸ div)
  rcases hirr.isUnit_or_isUnit prod with ua | ub
  · exact Or.inl (hu a ⟨b,eq⟩ (by have := natDegree_eq_zero_of_isUnit ua; omega))
  · exact Or.inr (hu b ⟨a,by rw [eq,mul_comm]⟩ (by have := natDegree_eq_zero_of_isUnit ub; omega))

/-- Reducing either base or result modulo `f` leaves the Frobenius step
valid. `small` may be produced by untrusted division. -/
theorem frobenius_step {R : Type} [CommRing R] {f a b small : R[X]} {p : ℕ}
    (base : f ∣ a-b) (reduced : f ∣ b^p-small) : f ∣ a^p-small := by
  have power : f ∣ a^p-b^p := base.trans (sub_dvd_pow_sub_pow a b p)
  rw [show a^p-small = (a^p-b^p)+(b^p-small) by ring]
  exact dvd_add power reduced

/-- A Bézout witness against the reduced power also works against the
exact Frobenius polynomial. -/
theorem frobenius_lift_bezout {R : Type} [CommRing R] {f r s x : R[X]}
    (reduced : f ∣ r-s) (coprime : IsCoprime f (s-x)) : IsCoprime f (r-x) := by
  obtain ⟨k,eq⟩ := reduced
  obtain ⟨a,b,ab⟩ := coprime
  refine ⟨a-b*k,b,?_⟩
  linear_combination ab + b*eq

end Cedar.Verified.Checking.Structure
