module
public import Verin.Verified.Checking.Structure.Mignotte
public import Verin.Verified.Checking.Structure.FiniteField
public import Mathlib.Data.ZMod.Basic

/-! The integer half-degree argument and the recovery of a bounded
candidate from its residue. These lemmas do not assume that the search
returns a complete list of modular subsets. -/
@[expose] public noncomputable section
namespace Verin.Verified.Checking.Structure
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

/-- Centering zero outside a dense vector's support preserves the same
bounds. Consequently the coefficient-wise check is sufficient globally. -/
theorem centered_map {m : ℕ} (pos : 0 < m) {a b : ℤ[X]}
    (bound : ∀ i ≤ max a.natDegree b.natDegree,
        -(m : ℤ) < 2*b.coeff i ∧ 2*b.coeff i ≤ m)
    (residue : ∀ i ≤ max a.natDegree b.natDegree, (b.coeff i : ZMod m) = a.coeff i) :
    (∀ i, -(m : ℤ) < 2*b.coeff i ∧ 2*b.coeff i ≤ m) ∧
      b.map (Int.castRingHom (ZMod m)) = a.map (Int.castRingHom (ZMod m)) := by
  have outside (i : ℕ) (hi : max a.natDegree b.natDegree < i) :
      a.coeff i = 0 ∧ b.coeff i = 0 :=
    ⟨coeff_eq_zero_of_natDegree_lt (by omega),coeff_eq_zero_of_natDegree_lt (by omega)⟩
  constructor
  · intro i
    by_cases h : i ≤ max a.natDegree b.natDegree
    · exact bound i h
    · rw [(outside i (by omega)).2]
      have mpos : (0 : ℤ) < m := by exact_mod_cast pos
      omega
  · ext i
    simp only [coeff_map]
    by_cases h : i ≤ max a.natDegree b.natDegree
    · exact residue i h
    · obtain ⟨ha,hb⟩ := outside i (by omega)
      rw [ha,hb]

/-- Any coefficient-wise centered representative has degree at most the
source. If the source's leading coefficient survives reduction, its degree
is unchanged, so degree pruning remains valid on centered products. -/
theorem centered_natDegree {m : ℕ} (pos : 0 < m) {a b : ℤ[X]}
    (bound : ∀ i, -(m : ℤ) < 2*b.coeff i ∧ 2*b.coeff i ≤ m)
    (residue : b.map (Int.castRingHom (ZMod m)) = a.map (Int.castRingHom (ZMod m)))
    (lc : (a.leadingCoeff : ZMod m) ≠ 0) : b.natDegree = a.natDegree := by
  have mpos : (0 : ℤ) < m := by exact_mod_cast pos
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    have r := congrArg (fun p : (ZMod m)[X] => p.coeff i) residue
    simp only [coeff_map,coeff_eq_zero_of_natDegree_lt hi] at r
    exact centered_unique pos (bound i).1 (bound i).2 (by omega) (by omega) (by simpa using r)
  · have e := natDegree_map_of_leadingCoeff_ne_zero (Int.castRingHom (ZMod m)) lc
    rw [← e,← residue]
    exact natDegree_map_le

/-- Centering a product of polynomials with unit leading residues preserves
both the sum of the degrees and the unit invariant used to prune the
children of this traversal node. -/
theorem centered_product_degree {m : ℕ} (large : 1 < m) {l r out : ℤ[X]}
    (left : IsUnit (l.leadingCoeff : ZMod m)) (right : IsUnit (r.leadingCoeff : ZMod m))
    (bound : ∀ i, -(m : ℤ) < 2*out.coeff i ∧ 2*out.coeff i ≤ m)
    (residue : out.map (Int.castRingHom (ZMod m)) = (l*r).map (Int.castRingHom (ZMod m))) :
    out.natDegree = l.natDegree + r.natDegree ∧ IsUnit (out.leadingCoeff : ZMod m) := by
  let : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
  have nzL : l ≠ 0 := fun h => left.ne_zero (by simp [h])
  have nzR : r ≠ 0 := fun h => right.ne_zero (by simp [h])
  have unit : IsUnit ((l*r).leadingCoeff : ZMod m) := by
    simpa only [leadingCoeff_mul,Int.cast_mul] using left.mul right
  have degree := centered_natDegree (by omega) bound residue unit.ne_zero
  refine ⟨degree.trans (natDegree_mul nzL nzR),?_⟩
  have eq := congrArg (fun p : (ZMod m)[X] => p.coeff out.natDegree) residue
  simp only [coeff_map] at eq
  change ((out.coeff out.natDegree : ℤ) : ZMod m) = ((l*r).coeff out.natDegree : ℤ) at eq
  change IsUnit ((out.coeff out.natDegree : ℤ) : ZMod m)
  rw [eq,degree]
  exact unit

end Verin.Verified.Checking.Structure
