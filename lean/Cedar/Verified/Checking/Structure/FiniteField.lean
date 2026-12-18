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

/-- A witnessed modular multiplication can be substituted for an exact
product, even if the previous representatives have already been reduced. -/
theorem frobenius_mul {R : Type} [CommRing R] {f a b a' b' r : R[X]}
    (ha : f ∣ a-a') (hb : f ∣ b-b') (step : f ∣ a'*b'-r) : f ∣ a*b-r := by
  have h₁ := dvd_mul_of_dvd_left ha b
  have h₂ := dvd_mul_of_dvd_right hb a'
  rw [show a*b-r = (a-a')*b + a'*(b-b') + (a'*b'-r) by ring]
  exact dvd_add (dvd_add h₁ h₂) step

/-- An accepted prefix of the Frobenius replay. `r` represents the latest
power, and every positive degree through `i` has its own coprimality test. -/
def FrobeniusPrefix {K : Type} [Field K] [Finite K] (f r : K[X]) (i : ℕ) : Prop :=
  (f ∣ X ^ Nat.card K ^ i - r) ∧
  ∀ j, 0 < j → j ≤ i → IsCoprime f (X ^ Nat.card K ^ j - X)

theorem frobenius_prefix_start (f : K[X]) : FrobeniusPrefix f X 0 := by
  refine ⟨by simp, fun j pos le => ?_⟩
  omega

theorem frobenius_prefix_extend {f r next : K[X]} {i : ℕ}
    (prev : FrobeniusPrefix f r i) (power : f ∣ r ^ Nat.card K - next)
    (unit : IsCoprime f (next-X)) : FrobeniusPrefix f next (i+1) := by
  have e : f ∣ X ^ Nat.card K ^ (i+1) - next := by
    rw [pow_succ (Nat.card K), pow_mul]
    exact frobenius_step prev.1 power
  refine ⟨e, fun j pos upper => ?_⟩
  by_cases h : j ≤ i
  · exact prev.2 j pos h
  · have eq : j = i+1 := by omega
    rw [eq]
    exact frobenius_lift_bezout e unit

theorem frobenius_prefix_irreducible {f r : K[X]} (degree : 0 < f.natDegree)
    (replay : FrobeniusPrefix f r (f.natDegree / 2)) : Irreducible f := by
  apply irreducible_of_frobenius degree
  intro i pos bound
  exact replay.2 i pos (by omega)

/-- In the binary exponentiation loop, the next accumulator and squared
base represent the same total power. The odd digit is supplied explicitly
and checked against the previous exponent. -/
theorem frobenius_binary_step {R : Type} [CommRing R] {f a acc base next : R[X]}
    {k q : ℕ} {odd : Bool} (digit : k = 2*q + if odd then 1 else 0)
    (square : f ∣ a*a-base) (accStep : f ∣ acc * (if odd then a else 1) - next) :
    f ∣ acc*a^k - next*base^q := by
  have hs : f ∣ (a*a)^q-base^q := square.trans (sub_dvd_pow_sub_pow (a*a) base q)
  have h := frobenius_mul accStep hs (r := next*base^q) (by simp)
  convert h using 1
  cases odd <;> simp [digit, pow_add, pow_mul, pow_two, mul_pow, mul_assoc, mul_left_comm, mul_comm]

end Cedar.Verified.Checking.Structure
