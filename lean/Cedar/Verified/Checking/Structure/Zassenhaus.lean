module
public import Cedar.Verified.Checking.Structure.Hensel
public import Cedar.Verified.Checking.Structure.Traversal
public import Mathlib.Data.ZMod.Units

@[expose] public noncomputable section
namespace Cedar.Verified.Checking.Structure
open Polynomial

/-- Over ℚ nonzero integer content is a unit. The half-degree exclusion
criterion can work on the supplied integer polynomial without trusting
its content calculation as part of irreducibility replay. -/
theorem rational_half_exclusion {f : ℤ[X]} (positive : 0 < f.natDegree)
    (excluded : ∀ g h : ℤ[X], f = g*h → 0 < g.natDegree →
      2*g.natDegree ≤ f.natDegree → False) : Irreducible (f.map (Int.castRingHom ℚ)) := by
  have nonzero : f ≠ 0 := fun z => by simp [z] at positive
  have primePart : Irreducible (f.primPart.map (Int.castRingHom ℚ)) := by
    apply irreducible_of_half_exclusion f.isPrimitive_primPart (by simpa only [natDegree_primPart] using positive)
    intro g h eq pos small
    have mulEq : f = g*(C f.content*h) := calc
      f = C f.content * f.primPart := f.eq_C_content_mul_primPart
      _ = g*(C f.content*h) := by rw [eq]; ring
    exact excluded g _ mulEq pos (by simpa only [natDegree_primPart] using small)
  have scale : IsUnit (C (f.content : ℚ) : ℚ[X]) := by
    apply IsUnit.map
    have content : f.content ≠ 0 := fun h => nonzero (content_eq_zero_iff.mp h)
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast content)
  have eq : f.map (Int.castRingHom ℚ) = C (f.content : ℚ) * (f.primPart.map (Int.castRingHom ℚ)) := by
    conv => lhs; rw [f.eq_C_content_mul_primPart]
    rw [Polynomial.map_mul, map_C]
    rfl
  rw [eq,irreducible_isUnit_mul scale]
  exact primePart


/-- A prime-power product congruence, separable reduction and irreducible
reduced factors make an ordered-subset traversal sufficient. -/
theorem zassenhaus_of_replay {p k : ℕ} [Fact p.Prime] (hk : 0 < k)
    {f : ℤ[X]} (positive : 0 < f.natDegree)
    (lc : (f.leadingCoeff : ZMod p) ≠ 0) (parts : List ℤ[X])
    (monic : ∀ q ∈ parts, q.Monic)
    (frobenius : ∀ q ∈ parts, Irreducible (q.map (Int.castRingHom (ZMod p))))
    (separable : (f.map (Int.castRingHom (ZMod p))).Separable)
    (prod : ∀ m ∈ [p, p^k], (C f.leadingCoeff * parts.prod).map (Int.castRingHom (ZMod m)) =
      f.map (Int.castRingHom (ZMod m)))
    (enough : 2 * (2^(f.natDegree / 2) * coefficientL1 f) < p^k)
    (visited : ∀ s : List ℤ[X], s.Sublist parts → 0 < s.prod.natDegree →
      2*s.prod.natDegree ≤ f.natDegree → ∃ candidate : ℤ[X],
        (∀ i, -(↑(p^k : ℕ) : ℤ) < 2*candidate.coeff i ∧ 2*candidate.coeff i ≤ (↑(p^k : ℕ) : ℤ)) ∧
        candidate.map (Int.castRingHom (ZMod (p^k))) =
          (C f.leadingCoeff * s.prod).map (Int.castRingHom (ZMod (p^k))) ∧
        ¬ candidate.map (Int.castRingHom ℚ) ∣ f.map (Int.castRingHom ℚ)) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  apply rational_half_exclusion positive
  intro g h eq pos small
  let φ := Int.castRingHom (ZMod p)
  let G := g.map φ
  let H := h.map φ
  let a := φ g.leadingCoeff
  let b := φ h.leadingCoeff
  change φ f.leadingCoeff ≠ 0 at lc
  have e : φ f.leadingCoeff = a*b := by rw [eq,leadingCoeff_mul,map_mul]
  have na : a ≠ 0 := fun z => lc (by rw [e,z,zero_mul])
  have nb : b ≠ 0 := fun z => lc (by rw [e,z,mul_zero])
  have ng : g ≠ 0 := fun z => na (by simp [a,z])
  have nh : h ≠ 0 := fun z => nb (by simp [b,z])
  have dg : G.natDegree = g.natDegree := natDegree_map_of_leadingCoeff_ne_zero _ na
  have dh : H.natDegree = h.natDegree := natDegree_map_of_leadingCoeff_ne_zero _ nb
  have sep : IsCoprime G H := by
    rw [eq,Polynomial.map_mul] at separable
    exact separable.isCoprime
  let g' := C a⁻¹ * G
  let h' := C b⁻¹ * H
  have mg : g'.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (by
    rw [leadingCoeff_map_of_leadingCoeff_ne_zero φ na, inv_mul_cancel₀ na])
  have mh : h'.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (by
    rw [leadingCoeff_map_of_leadingCoeff_ne_zero φ nb, inv_mul_cancel₀ nb])
  have eqp := prod p (by simp)
  change (C f.leadingCoeff * parts.prod).map φ = f.map φ at eqp
  rw [Polynomial.map_mul, map_C, Polynomial.map_list_prod] at eqp
  conv at eqp => rhs; rw [eq, Polynomial.map_mul]
  have eq' : (parts.map (Polynomial.map φ)).prod = g'*h' := by
    have ea : C a * (C a⁻¹ * G) = G := by rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ na, map_one, one_mul]
    have eb : C b * (C b⁻¹ * H) = H := by rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ nb, map_one, one_mul]
    apply mul_left_cancel₀ (C_ne_zero.mpr lc)
    rw [eqp, e, C_mul]
    change G * H = C a * C b * (g' * h')
    rw [← ea, ← eb]
    ring
  obtain ⟨l,r,ls,rs,le,re,per⟩ := monic_subset (Polynomial.map φ) parts
    (fun q hq => (monic q hq).map _) frobenius mg mh eq'
  have mprod (s : List ℤ[X]) (ms : ∀ q ∈ s, q.Monic) : s.prod.Monic := by
    induction s with
    | nil => exact monic_one
    | cons a s ih => exact (ms a (by simp)).mul (ih (fun b hb => ms b (by simp [hb])))
  have ml := mprod l (fun q mem => monic q (ls.subset mem))
  have mr := mprod r (fun q mem => monic q (rs.subset mem))
  have gl : (C g.leadingCoeff * l.prod).map φ = G := by
    rw [Polynomial.map_mul, map_C, Polynomial.map_list_prod, le]
    change C a * (C a⁻¹ * G) = G
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ na, map_one, one_mul]
  have hr : (C h.leadingCoeff * r.prod).map φ = H := by
    rw [Polynomial.map_mul, map_C, Polynomial.map_list_prod, re]
    change C b * (C b⁻¹ * H) = H
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ nb, map_one, one_mul]
  have ldegree : l.prod.natDegree = g.natDegree := by
    rw [← ml.natDegree_map φ, ← natDegree_C_mul na, ← dg, ← gl, Polynomial.map_mul, map_C]
  have prod_lr : l.prod*r.prod = parts.prod := by rw [← List.prod_append]; exact per.prod_eq
  have lifted := lifted_partition_residue hk ml mr ng nh dg dh na nb sep gl hr (by
    rw [prod_lr, ← eq]; exact prod _ (by simp))
  rw [← eq] at lifted
  obtain ⟨c,centered,residue,excluded⟩ := visited l ls (by omega) (by omega)
  have room : 2 * (2^g.natDegree * coefficientL1 (g*h)) < p^k := by
    rw [← eq]
    refine lt_of_le_of_lt ?_ enough
    gcongr
    omega
  have recovered := recover_candidate room centered (residue.trans lifted)
  exact excluded (scaled_factor_divides_rat eq nh recovered)

/-- The degree of a product of monic parts is the sum of their degrees. -/
private theorem monic_degree_sum {s : List ℤ[X]} (monic : ∀ q ∈ s, q.Monic) :
    s.prod.natDegree = (s.map Polynomial.natDegree).sum := by
  induction s with
  | nil => simp
  | cons q tail ih =>
    have mq := monic q (by simp)
    have mt : ∀ b ∈ tail, b.Monic := fun b hb => monic b (by simp [hb])
    have mn : tail.prod.Monic := by
      clear ih mq monic
      induction tail with
      | nil => exact monic_one
      | cons r rest ih =>
        exact (mt r (by simp)).mul (ih (fun t ht => mt t (by simp [ht])))
    simp only [List.prod_cons,List.map_cons,List.sum_cons]
    rw [mq.natDegree_mul mn,ih mt]

open Aeneas Std Result cedar_checking.core.irreducible.traversal in
/-- Supply the subset coverage premise of Zassenhaus from the extracted
traversal. Arithmetic replay controls the meaning of an accepted extension,
but neither the arithmetic adapter nor the producer supplies a coverage claim. -/
theorem zassenhaus_subset_coverage {P E A : Type} {ops : Recombination A P E} {a : A}
    {f : ℤ[X]} {m : ℕ} (spec : RecombinationSpec P E (ZMod m)[X] ops a)
    (parts : Aeneas.Std.Slice P) (poly : P → ℤ[X]) (half : Usize)
    (cap : half.val = f.natDegree / 2) {init : P} (iv : spec.valid init)
    (initialDegree : spec.degree init = 0) (initialValue : spec.value init = C (f.leadingCoeff : ZMod m))
    (represented : ∀ q ∈ parts.val, spec.valid q ∧ spec.degree q = (poly q).natDegree ∧
      spec.value q = (poly q).map (Int.castRingHom (ZMod m)))
    (monic : ∀ q ∈ parts.val, (poly q).Monic)
    (checked : excludes ops a parts init half 0#usize = ok (.Ok true))
    (candidateSpec : ∀ c, spec.excluded c →
      spec.value c = (poly c).map (Int.castRingHom (ZMod m)) ∧
        (∀ i, -(m : ℤ) < 2*(poly c).coeff i ∧ 2*(poly c).coeff i ≤ (m : ℤ)) ∧
        ¬ (poly c).map (Int.castRingHom ℚ) ∣ f.map (Int.castRingHom ℚ)) :
    ∀ s : List ℤ[X], s.Sublist (parts.val.map poly) → 0 < s.prod.natDegree →
      2*s.prod.natDegree ≤ f.natDegree → ∃ c : ℤ[X],
        (∀ i, -(m : ℤ) < 2*c.coeff i ∧ 2*c.coeff i ≤ (m : ℤ)) ∧
        c.map (Int.castRingHom (ZMod m)) = (C f.leadingCoeff * s.prod).map (Int.castRingHom (ZMod m)) ∧
        ¬ c.map (Int.castRingHom ℚ) ∣ f.map (Int.castRingHom ℚ) := by
  intro s sub positive bound
  obtain ⟨sel,subs,rfl⟩ := List.sublist_map_iff.mp sub
  have nonempty : sel ≠ [] := by rintro rfl; simp at positive
  have sameWeight : (sel.map spec.degree) = (sel.map poly).map Polynomial.natDegree := by
    rw [List.map_map]
    exact List.map_congr_left fun q hq => (represented q (subs.subset hq)).2.1
  have sMonic : ∀ q ∈ sel.map poly, q.Monic := by
    intro q mem
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
    exact monic p (subs.subset hp)
  have fits : spec.degree init + (sel.map spec.degree).sum ≤ half.val := by
    rw [initialDegree,sameWeight,← monic_degree_sum sMonic]
    omega
  obtain ⟨c,why,residue⟩ := excludes_coverage spec parts (fun q hq => (represented q hq).1)
    half iv checked subs nonempty fits
  obtain ⟨vc,bounds,notdiv⟩ := candidateSpec c why
  refine ⟨poly c,bounds,?_ ,notdiv⟩
  rw [← vc,residue,initialValue,Polynomial.map_mul,map_C,Polynomial.map_list_prod,List.map_map]
  congr 1
  congr 1
  exact List.map_congr_left fun q hq => (represented q (subs.subset hq)).2.2

/-- A unit leading residue modulo the prime stays a unit at every lift. -/
theorem lift_leading_unit {p k : ℕ} [Fact p.Prime] {a : ℤ} (good : (a : ZMod p) ≠ 0) :
    IsUnit (a : ZMod (p^k)) := by
  have h := (ZMod.isUnit_intCast_iff_isCoprime a p).mp (isUnit_iff_ne_zero.mpr good)
  apply (ZMod.isUnit_intCast_iff_isCoprime a (p^k)).mpr
  simpa only [Nat.cast_pow] using h.pow_left (m := k)

/-- It is enough to verify the product modulo the lift. The same
congruence over the prime field follows without another product check. -/
theorem prime_power_product {p k : ℕ} (positive : 0 < k) {f g : ℤ[X]}
    (lifted : f.map (Int.castRingHom (ZMod (p^k))) = g.map (Int.castRingHom (ZMod (p^k)))) :
    ∀ m ∈ [p, p^k], f.map (Int.castRingHom (ZMod m)) = g.map (Int.castRingHom (ZMod m)) := by
  intro m mem
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with hm | hm
  · subst m
    let down := ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt positive)) (ZMod p)
    have h := congrArg (Polynomial.map down) lifted
    ext i
    have eq := congrArg (fun x : (ZMod p)[X] => x.coeff i) h
    simpa only [coeff_map, Int.coe_castRingHom, map_intCast] using eq
  · subst m; exact lifted

open Aeneas Std Result cedar_checking.core.irreducible.traversal in
/-- An accepted traversal discharges the last premise of the Zassenhaus
criterion from the arithmetic meaning of the adapter's operations. -/
theorem zassenhaus_of_traversal {p k : ℕ} [Fact p.Prime] (hk : 0 < k)
    {P E A : Type} {ops : Recombination A P E} {a : A} {f : ℤ[X]}
    (positive : 0 < f.natDegree)
    (lc : (f.leadingCoeff : ZMod p) ≠ 0)
    (spec : RecombinationSpec P E (ZMod (p^k))[X] ops a)
    (parts : Aeneas.Std.Slice P) (poly : P → ℤ[X]) (half : Usize)
    (cap : half.val = f.natDegree / 2) {init : P} (iv : spec.valid init)
    (initialDegree : spec.degree init = 0)
    (initialValue : spec.value init = C (f.leadingCoeff : ZMod (p^k)))
    (represented : ∀ q ∈ parts.val, spec.valid q ∧ spec.degree q = (poly q).natDegree ∧
      spec.value q = (poly q).map (Int.castRingHom (ZMod (p^k))))
    (monic : ∀ q ∈ parts.val, (poly q).Monic)
    (frobenius : ∀ q ∈ parts.val, Irreducible ((poly q).map (Int.castRingHom (ZMod p))))
    (separable : (f.map (Int.castRingHom (ZMod p))).Separable)
    (prod : (C f.leadingCoeff * (parts.val.map poly).prod).map (Int.castRingHom (ZMod (p^k))) =
      f.map (Int.castRingHom (ZMod (p^k))))
    (enough : 2 * (2^(f.natDegree / 2) * coefficientL1 f) < p^k)
    (checked : excludes ops a parts init half 0#usize = ok (.Ok true))
    (candidateSpec : ∀ c, spec.excluded c →
      spec.value c = (poly c).map (Int.castRingHom (ZMod (p^k))) ∧
        (∀ i, -(↑(p^k : ℕ) : ℤ) < 2*(poly c).coeff i ∧ 2*(poly c).coeff i ≤ ↑(p^k : ℕ)) ∧
        ¬ (poly c).map (Int.castRingHom ℚ) ∣ f.map (Int.castRingHom ℚ)) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  refine zassenhaus_of_replay hk positive lc (parts.val.map poly) ?_ ?_ separable
    (prime_power_product hk prod) enough ?_
  · intro q mem
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
    exact monic r hr
  · intro q mem
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
    exact frobenius r hr
  · exact zassenhaus_subset_coverage spec parts poly half cap iv initialDegree initialValue
      represented monic checked candidateSpec

end Cedar.Verified.Checking.Structure
