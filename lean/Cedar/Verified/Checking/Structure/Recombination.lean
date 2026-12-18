module
public import Cedar.Verified.Checking.Structure.Mignotte
public import Cedar.Verified.Checking.Structure.FiniteField
public import Mathlib.Data.ZMod.Basic

/-! The integer half-degree argument and the recovery of a bounded
candidate from its residue. These lemmas do not assume that the search
returns a complete list of modular subsets. -/
@[expose] public noncomputable section
namespace Cedar.Verified.Checking.Structure
open Polynomial

/-- The centered lift is unique in the checker interval `(-m/2,m/2]`. -/
theorem centered_unique {m : ℕ} (hm : 0 < m) {a b : ℤ}
    (la : -(m : ℤ) < 2*a) (ra : 2*a ≤ m) (lb : -(m : ℤ) < 2*b) (rb : 2*b ≤ m)
    (h : (a : ZMod m) = b) : a = b := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have eq := ZMod.intCast_eq_intCast_iff_dvd_sub a b m |>.mp h
  obtain ⟨k,hk⟩ := eq
  rcases lt_trichotomy k 0 with neg | rfl | pos
  · have q := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) hm'.le
    linarith
  · omega
  · have q := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) hm'.le
    linarith

/-- Recover the exact scaled divisor from a candidate supplied by the
checker, once subset coverage yields its residue modulo `m`. -/
theorem recover_candidate {m : ℕ} {g h candidate : ℤ[X]}
    (enough : 2 * (2^g.natDegree * coefficientL1 (g*h)) < m)
    (centered : ∀ i, -(m : ℤ) < 2*candidate.coeff i ∧ 2*candidate.coeff i ≤ m)
    (residue : candidate.map (Int.castRingHom (ZMod m)) =
          (C h.leadingCoeff * g).map (Int.castRingHom (ZMod m))) :
    candidate = C h.leadingCoeff * g := by
  ext i
  have bound := mignotte_scaled_factor g h i
  have room : 2 * (((C h.leadingCoeff * g).coeff i).natAbs : ℤ) < m := by exact_mod_cast (by omega : 2 * ((C h.leadingCoeff * g).coeff i).natAbs < m)
  have l : -(m : ℤ) < 2 * (C h.leadingCoeff * g).coeff i := by omega
  have r : 2 * (C h.leadingCoeff * g).coeff i ≤ (m : ℤ) := by omega
  have res := congrArg (fun f : (ZMod m)[X] => f.coeff i) residue
  simp only [coeff_map] at res
  exact centered_unique (by omega) (centered i).1 (centered i).2 l r res

/-- A primitive integer polynomial is irreducible over ℚ once every
possible small nonconstant factor has been excluded. -/
theorem irreducible_of_half_exclusion {f : ℤ[X]} (primitive : f.IsPrimitive)
    (pos : 0 < f.natDegree)
    (excluded : ∀ g h : ℤ[X], f = g*h → 0 < g.natDegree →
      2*g.natDegree ≤ f.natDegree → False) : Irreducible (f.map (Int.castRingHom ℚ)) := by
  apply (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast primitive).mp
  refine ⟨fun h => (natDegree_eq_zero_of_isUnit h).not_gt pos, ?_⟩
  intro a b eq
  have ha : a ≠ 0 := fun z => primitive.ne_zero (by simp [eq,z])
  have hb : b ≠ 0 := fun z => primitive.ne_zero (by simp [eq,z])
  have ed : f.natDegree = a.natDegree + b.natDegree := by rw [eq,natDegree_mul ha hb]
  have hu (g : ℤ[X]) (div : g ∣ f) (dg : g.natDegree = 0) : IsUnit g := by
    rw [eq_C_of_natDegree_eq_zero dg]
    apply IsUnit.map
    exact primitive _ ((eq_C_of_natDegree_eq_zero dg) ▸ div)
  by_cases small : a.natDegree ≤ b.natDegree
  · exact Or.inl (hu a ⟨b,eq⟩ (by by_contra! h; exact excluded a b eq (by omega) (by omega)))
  · have swapped : f = b*a := by rw [eq,mul_comm]
    exact Or.inr (hu b ⟨a,swapped⟩ (by by_contra! h; exact excluded b a swapped (by omega) (by omega)))

/-- A monic divisor of a product of monic irreducibles over a field is
exactly the product of an ordered subset. Positions, not distinct values,
are selected, so this also applies to lists with repeated factors. -/
theorem monic_subset {K A : Type} [Field K] (f : A → K[X]) (parts : List A) {g h : K[X]}
    (monic : ∀ q ∈ parts, (f q).Monic) (irr : ∀ q ∈ parts, Irreducible (f q))
    (mg : g.Monic) (mh : h.Monic) (eq : (parts.map f).prod = g*h) :
    ∃ left right : List A, left.Sublist parts ∧ right.Sublist parts ∧
      (left.map f).prod = g ∧ (right.map f).prod = h ∧ (left ++ right).Perm parts := by
  induction parts generalizing g h with
  | nil =>
    have hg : IsUnit g := IsUnit.of_mul_eq_one h eq.symm
    have hh : IsUnit h := IsUnit.of_mul_eq_one g (by rw [mul_comm, ← eq]; rfl)
    exact ⟨[], [], .slnil, .slnil, (mg.eq_one_of_isUnit hg).symm,
      (mh.eq_one_of_isUnit hh).symm, .nil⟩
  | cons q tail ih =>
    have mq := monic q (by simp)
    have iq := irr q (by simp)
    simp only [List.map_cons, List.prod_cons] at eq
    have dvd : f q ∣ g*h := ⟨(tail.map f).prod, eq.symm⟩
    have tails := fun a ha => monic a (List.mem_cons_of_mem _ ha)
    have taili := fun a ha => irr a (List.mem_cons_of_mem _ ha)
    rcases iq.prime.dvd_mul.mp dvd with ⟨u, e⟩ | ⟨v, e⟩
    · have eqq : (tail.map f).prod = u*h := by
        apply mul_left_cancel₀ mq.ne_zero
        simpa [e,mul_assoc] using eq
      obtain ⟨l,r,ls,rs,le,re,per⟩ := ih tails taili (mq.of_mul_monic_left (e ▸ mg)) mh eqq
      exact ⟨q::l,r,ls.cons_cons q,rs.cons q,by simp [le,e],re,
        per.cons q⟩
    · have eqq : (tail.map f).prod = g*v := by
        apply mul_left_cancel₀ mq.ne_zero
        rw [eq,e]
        ring
      obtain ⟨l,r,ls,rs,le,re,per⟩ := ih tails taili mg (mq.of_mul_monic_left (e ▸ mh)) eqq
      exact ⟨l,q::r,ls.cons q,rs.cons_cons q,le,by simp [re,e],
        List.perm_middle.trans (per.cons q)⟩

theorem scaled_factor_divides_rat {f g h c : ℤ[X]} (eq : f = g*h) (nz : h ≠ 0)
    (recovered : c = C h.leadingCoeff * g) : c.map (Int.castRingHom ℚ) ∣ f.map (Int.castRingHom ℚ) := by
  let φ := Int.castRingHom ℚ
  have lc : φ h.leadingCoeff ≠ 0 := by
    change (h.leadingCoeff : ℚ) ≠ 0
    exact_mod_cast leadingCoeff_ne_zero.mpr nz
  refine ⟨C (φ h.leadingCoeff)⁻¹ * h.map φ, ?_⟩
  rw [eq,recovered,Polynomial.map_mul,Polynomial.map_mul,map_C]
  calc g.map φ * h.map φ =
      (C (φ h.leadingCoeff) * C (φ h.leadingCoeff)⁻¹) * (g.map φ * h.map φ) := by
        rw [← C_mul,mul_inv_cancel₀ lc,map_one,one_mul]
    _ = _ := by ring

/-- The final exclusion argument. `coverage` is the obligation of the
subset traversal and Hensel replay, not a premise that the candidate is
already an exact divisor. -/
theorem irreducible_of_recombination {f : ℤ[X]} (primitive : f.IsPrimitive)
    (positive : 0 < f.natDegree) {m : ℕ} {candidates : List ℤ[X]}
    (enough : 2 * (2^(f.natDegree / 2) * coefficientL1 f) < m)
    (centered : ∀ c ∈ candidates, ∀ i, -(m : ℤ) < 2*c.coeff i ∧ 2*c.coeff i ≤ m)
    (coverage : ∀ g h : ℤ[X], f = g*h → 0 < g.natDegree → 2*g.natDegree ≤ f.natDegree →
      ∃ c ∈ candidates, c.map (Int.castRingHom (ZMod m)) =
        (C h.leadingCoeff * g).map (Int.castRingHom (ZMod m)))
    (excluded : ∀ c ∈ candidates, ¬ c.map (Int.castRingHom ℚ) ∣ f.map (Int.castRingHom ℚ)) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  apply irreducible_of_half_exclusion primitive positive
  intro g h eq degree small
  obtain ⟨c,member,residue⟩ := coverage g h eq degree small
  have room : 2 * (2^g.natDegree * coefficientL1 (g*h)) < m := by
    rw [← eq]
    refine lt_of_le_of_lt ?_ enough
    gcongr
    omega
  have recovered := recover_candidate room (centered c member) residue
  have nz : h ≠ 0 := fun z => primitive.ne_zero (by simp [eq,z])
  exact excluded c member (scaled_factor_divides_rat eq nz recovered)

end Cedar.Verified.Checking.Structure
