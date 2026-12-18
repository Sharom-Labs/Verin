module
public import Cedar.Verified.Checking.Structure.Recombination

/-! Uniqueness of a lift with fixed leading coefficients. The proof uses
polynomial degree and a Bézout identity modulo the prime; no hypotheses
about how the factors were lifted are needed. -/
@[expose] public noncomputable section
namespace Cedar.Verified.Checking.Structure
open Polynomial

private theorem mod_eq_zero {m : ℕ} {f : ℤ[X]} :
    f.map (Int.castRingHom (ZMod m)) = 0 ↔ C (m : ℤ) ∣ f := by
  rw [C_dvd_iff_dvd_coeff]
  constructor
  · intro h i
    have e := congrArg (fun q : (ZMod m)[X] => q.coeff i) h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa using e)
  · intro h
    ext i
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h i)

private theorem mod_eq {m : ℕ} {f g : ℤ[X]} :
    f.map (Int.castRingHom (ZMod m)) = g.map (Int.castRingHom (ZMod m)) ↔ C (m : ℤ) ∣ f-g := by
  rw [← mod_eq_zero, Polynomial.map_sub, sub_eq_zero]

/-- One digit of uniqueness: if two pairs of factors coincide modulo
`p^j` and their products agree modulo `p^(j+1)`, the corrections to those
factors vanish modulo `p`. -/
theorem hensel_digit {p j : ℕ} [Fact p.Prime] (hj : 0 < j)
    {g h u v : ℤ[X]} (eg : u.natDegree = g.natDegree) (eh : v.natDegree = h.natDegree)
    (lg : u.leadingCoeff = g.leadingCoeff) (lh : v.leadingCoeff = h.leadingCoeff)
    (ng : g ≠ 0) (nh : h ≠ 0)
    (dg : (g.map (Int.castRingHom (ZMod p))).natDegree = g.natDegree)
    (dh : (h.map (Int.castRingHom (ZMod p))).natDegree = h.natDegree)
    (coprime : IsCoprime (g.map (Int.castRingHom (ZMod p))) (h.map (Int.castRingHom (ZMod p))))
    (gu : C ((p : ℤ)^j) ∣ u-g) (hv : C ((p : ℤ)^j) ∣ v-h)
    (prod : C ((p : ℤ)^(j+1)) ∣ u*v-g*h) :
    C ((p : ℤ)^(j+1)) ∣ u-g ∧ C ((p : ℤ)^(j+1)) ∣ v-h := by
  let φ := Int.castRingHom (ZMod p)
  let r : ℤ[X] := C ((p : ℤ)^j)
  let s : ℤ[X] := C (p : ℤ)
  have hp : p.Prime := Fact.out

  have rn : r ≠ 0 := by simp [r,hp.ne_zero]
  obtain ⟨a,ea⟩ := gu
  obtain ⟨b,eb⟩ := hv
  obtain ⟨c,ec⟩ := prod
  have ea' : u = g+r*a := by rw [← ea]; ring
  have eb' : v = h+r*b := by rw [← eb]; ring
  have rs : (C ((p : ℤ)^(j+1)) : ℤ[X]) = r*s := by simp [r,s,pow_succ]
  have e : a*h+g*b+r*a*b = s*c := by
    rw [rs,ea',eb'] at ec
    apply mul_left_cancel₀ rn
    linear_combination ec
  have es : s.map φ = 0 := by simp [s,φ]
  have er : r.map φ = 0 := by
    apply mod_eq_zero.mpr
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    exact ⟨C ((p : ℤ)^k), by simp [r,pow_succ,mul_comm]⟩
  have e' := congrArg (Polynomial.map φ) e
  simp only [Polynomial.map_add,Polynomial.map_mul,es,er,zero_mul,add_zero] at e'
  have ad : g.map φ ∣ a.map φ := by
    apply coprime.dvd_of_dvd_mul_right
    exact ⟨-b.map φ, by linear_combination e'⟩
  have bd : h.map φ ∣ b.map φ := by
    apply coprime.symm.dvd_of_dvd_mul_left
    exact ⟨-a.map φ, by linear_combination e'⟩
  have deg (x y z : ℤ[X]) (ex : x.natDegree = y.natDegree) (lc : x.leadingCoeff = y.leadingCoeff)
      (ne : y ≠ 0) (eq : x-y = r*z) (z0 : z ≠ 0) : z.natDegree < y.natDegree := by
    have xn : x ≠ 0 := fun hz => leadingCoeff_ne_zero.mpr ne (by simp_all)
    have ed : x.degree = y.degree := by rw [degree_eq_natDegree xn,degree_eq_natDegree ne,ex]
    have less := degree_sub_lt_right ed ne lc
    rw [eq,degree_eq_natDegree (mul_ne_zero rn z0),degree_eq_natDegree ne, natDegree_mul rn z0,
      Nat.cast_lt] at less
    omega
  have az : a.map φ = 0 := by
    by_contra az
    have an : a ≠ 0 := fun hz => az (by simp [hz])
    have lt := deg u g a eg lg ng ea an
    have le := natDegree_le_of_dvd ad az
    have la : (a.map φ).natDegree ≤ a.natDegree := natDegree_map_le
    change (g.map φ).natDegree = g.natDegree at dg
    omega
  have bz : b.map φ = 0 := by
    by_contra bz
    have bn : b ≠ 0 := fun hz => bz (by simp [hz])
    have lt := deg v h b eh lh nh eb bn
    have le := natDegree_le_of_dvd bd bz
    have lb : (b.map φ).natDegree ≤ b.natDegree := natDegree_map_le
    change (h.map φ).natDegree = h.natDegree at dh
    omega
  obtain ⟨d,ed⟩ := mod_eq_zero.mp az
  obtain ⟨f,ef⟩ := mod_eq_zero.mp bz
  rw [rs,ea,eb,ed,ef]
  exact ⟨⟨d,by simp [r,s,mul_assoc]⟩,⟨f,by simp [r,s,mul_assoc]⟩⟩

/-- Uniqueness to any positive precision, checked from congruence of the
products at that precision and agreement of the factors modulo `p`. -/
theorem hensel_unique {p k : ℕ} [Fact p.Prime] (hk : 0 < k)
    {g h u v : ℤ[X]} (eg : u.natDegree = g.natDegree) (eh : v.natDegree = h.natDegree)
    (lg : u.leadingCoeff = g.leadingCoeff) (lh : v.leadingCoeff = h.leadingCoeff)
    (ng : g ≠ 0) (nh : h ≠ 0)
    (dg : (g.map (Int.castRingHom (ZMod p))).natDegree = g.natDegree)
    (dh : (h.map (Int.castRingHom (ZMod p))).natDegree = h.natDegree)
    (coprime : IsCoprime (g.map (Int.castRingHom (ZMod p))) (h.map (Int.castRingHom (ZMod p))))
    (gu : C (p : ℤ) ∣ u-g) (hv : C (p : ℤ) ∣ v-h)
    (prod : C ((p : ℤ)^k) ∣ u*v-g*h) :
    C ((p : ℤ)^k) ∣ u-g ∧ C ((p : ℤ)^k) ∣ v-h := by
  induction k with
  | zero => omega
  | succ j ih =>
    by_cases jz : j = 0
    · subst j
      simpa using And.intro gu hv
    · have smaller : (C ((p : ℤ)^j) : ℤ[X]) ∣ C ((p : ℤ)^(j+1)) :=
        ⟨C (p : ℤ), by simp [pow_succ]⟩
      obtain ⟨ag,ah⟩ := ih (Nat.pos_of_ne_zero jz) (smaller.trans prod)
      exact hensel_digit (Nat.pos_of_ne_zero jz) eg eh lg lh ng nh dg dh coprime ag ah prod

/-- A candidate obtained from the left side of a partition upstairs has
exactly the residue of the scaled integer factor, provided the partition
reduces to the specified factors downstairs. -/
theorem lifted_partition_residue {p k : ℕ} [Fact p.Prime] (hk : 0 < k)
    {g h l r : ℤ[X]} (ml : l.Monic) (mr : r.Monic) (ng : g ≠ 0) (nh : h ≠ 0)
    (dg : (g.map (Int.castRingHom (ZMod p))).natDegree = g.natDegree)
    (dh : (h.map (Int.castRingHom (ZMod p))).natDegree = h.natDegree)
    (cg : (g.leadingCoeff : ZMod p) ≠ 0) (ch : (h.leadingCoeff : ZMod p) ≠ 0)
    (coprime : IsCoprime (g.map (Int.castRingHom (ZMod p))) (h.map (Int.castRingHom (ZMod p))))
    (gl : (C g.leadingCoeff * l).map (Int.castRingHom (ZMod p)) = g.map (Int.castRingHom (ZMod p)))
    (hr : (C h.leadingCoeff * r).map (Int.castRingHom (ZMod p)) = h.map (Int.castRingHom (ZMod p)))
    (prod : (C (g*h).leadingCoeff * (l*r)).map (Int.castRingHom (ZMod (p^k))) =
      (g*h).map (Int.castRingHom (ZMod (p^k)))) :
    (C (g*h).leadingCoeff * l).map (Int.castRingHom (ZMod (p^k))) =
      (C h.leadingCoeff * g).map (Int.castRingHom (ZMod (p^k))) := by
  let u := C g.leadingCoeff * l
  let v := C h.leadingCoeff * r
  have ud : u.natDegree = g.natDegree := by
    rw [← dg, ← gl]; unfold u
    rw [Polynomial.map_mul, map_C,
      natDegree_C_mul (a := (Int.castRingHom (ZMod p)) g.leadingCoeff) cg, ml.natDegree_map,
      natDegree_C_mul (leadingCoeff_ne_zero.mpr ng)]
  have vd : v.natDegree = h.natDegree := by
    rw [← dh, ← hr]; unfold v
    rw [Polynomial.map_mul, map_C,
      natDegree_C_mul (a := (Int.castRingHom (ZMod p)) h.leadingCoeff) ch, mr.natDegree_map,
      natDegree_C_mul (leadingCoeff_ne_zero.mpr nh)]
  have ul : u.leadingCoeff = g.leadingCoeff := by unfold u; rw [leadingCoeff_mul, leadingCoeff_C, ml.leadingCoeff, mul_one]
  have vl : v.leadingCoeff = h.leadingCoeff := by unfold v; rw [leadingCoeff_mul, leadingCoeff_C, mr.leadingCoeff, mul_one]
  have eq : u*v = C (g*h).leadingCoeff * (l*r) := by simp only [u,v,leadingCoeff_mul,map_mul]; ring
  have pdiv : C ((p : ℤ)^k) ∣ u*v - g*h := by
    have t := (mod_eq.mp (by rwa [eq]) : C ((p^k : ℕ) : ℤ) ∣ u*v - g*h)
    simpa using t
  have gu := mod_eq.mp gl
  have hv := mod_eq.mp hr
  obtain ⟨lift,_⟩ := hensel_unique hk ud vd ul vl ng nh dg dh coprime gu hv pdiv
  have ueq : u.map (Int.castRingHom (ZMod (p^k))) = g.map (Int.castRingHom (ZMod (p^k))) :=
    mod_eq.mpr (by simpa using lift)
  have s : C (g*h).leadingCoeff * l = C h.leadingCoeff * u := by
    simp only [u,leadingCoeff_mul,map_mul]; ring
  rw [s, Polynomial.map_mul, ueq, ← Polynomial.map_mul]

end Cedar.Verified.Checking.Structure
