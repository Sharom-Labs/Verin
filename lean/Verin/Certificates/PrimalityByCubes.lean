module
public import Verin.Certificates.Primality
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Pocklington's test with a factored part as small as the cube root
(Brillhart, Lehmer, and Selfridge, New primality criteria and factorizations
of 2^m ± 1, 1975, theorem 5).

If `p = (1 + a F) (1 + b F)` and `p ≤ F³`, then `a + b` and `a b` are the digits of
`(p - 1) / F` in base `F`, and `(a + b)² - 4 a b` is a square. The
certificate has an integer `s` with that number strictly between `s²` and
`(s + 1)²`, unless it is negative. -/
@[expose] public section
namespace Verin.Certificates.Primality

theorem small_digits {F a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (small : (1 + a * F) * (1 + b * F) ≤ F * F * F) : a * b < F ∧ a + b < F := by
  have expand : (1 + a * F) * (1 + b * F) = 1 + (a + b) * F + a * b * (F * F) := by ring
  rw [expand] at small
  have product : a * b < F := by
    by_contra large
    have le : F * (F * F) ≤ a * b * (F * F) := Nat.mul_le_mul_right _ (not_lt.mp large)
    have same : F * (F * F) = F * F * F := (Nat.mul_assoc F F F).symm
    omega
  refine ⟨product, ?_⟩
  by_contra large
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, b = d + 1 := ⟨b - 1, by omega⟩
  have e : (c + 1) * (d + 1) = c * d + c + d + 1 := by ring
  -- Both bounds are reached: the product is `F - 1`, and the sum is `F`.
  have sum : c + 1 + (d + 1) = F := by omega
  have last : (c + 1) * (d + 1) + 1 = F := by omega
  rw [sum] at small
  have total : F * F + (c + 1) * (d + 1) * (F * F) = F * F * F := by
    calc F * F + (c + 1) * (d + 1) * (F * F) = ((c + 1) * (d + 1) + 1) * (F * F) := by ring
      _ = F * (F * F) := by rw [last]
      _ = F * F * F := by ring
  omega

theorem digits {F a b : ℕ} (hF : 0 < F) (sum : a + b < F) :
    ((1 + a * F) * (1 + b * F) - 1) / F % F = a + b ∧
      ((1 + a * F) * (1 + b * F) - 1) / F / F = a * b := by
  have expand : (1 + a * F) * (1 + b * F) = F * (a + b + a * b * F) + 1 := by ring
  rw [expand, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hF]
  constructor
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt sum]
  · rw [Nat.add_mul_div_right _ _ hF, Nat.div_eq_of_lt sum, Nat.zero_add]

/-- `(a + b)² - 4 a b` is a square. -/
theorem discriminant_isSquare (a b : ℕ) :
    ∃ d, (a + b) * (a + b) = 4 * (a * b) + d * d := by
  rcases Nat.le_total a b with le | le
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
    exact ⟨d, by ring⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
    exact ⟨d, by ring⟩

/-- `c₁² - 4 c₂` is negative, or strictly between `s²` and `(s + 1)²`. -/
def checkNotSquare (c₁ c₂ s : ℕ) : Bool :=
  Nat.blt (c₁ * c₁) (4 * c₂) ||
    (Nat.blt (4 * c₂ + s * s) (c₁ * c₁) && Nat.blt (c₁ * c₁) (4 * c₂ + (s + 1) * (s + 1)))

theorem notSquare {c₁ c₂ s d : ℕ} (h : checkNotSquare c₁ c₂ s = true) :
    c₁ * c₁ ≠ 4 * c₂ + d * d := by
  intro equal
  simp only [checkNotSquare, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with negative | ⟨above, below⟩
  · have lt : c₁ * c₁ < 4 * c₂ := Nat.le_of_ble_eq_true negative
    omega
  · have gt : 4 * c₂ + s * s < c₁ * c₁ := Nat.le_of_ble_eq_true above
    have lt : c₁ * c₁ < 4 * c₂ + (s + 1) * (s + 1) := Nat.le_of_ble_eq_true below
    rcases Nat.lt_or_ge s d with more | less
    · have le : (s + 1) * (s + 1) ≤ d * d := Nat.mul_le_mul more more
      omega
    · have le : d * d ≤ s * s := Nat.mul_le_mul less less
      omega

def checkCubeRoot (p : ℕ) (factors : List Factor) (s : ℕ) : Bool :=
  Nat.blt 1 p && checkFactors p factors &&
    Nat.ble p (factoredPart factors * factoredPart factors * factoredPart factors) &&
    checkNotSquare ((p - 1) / factoredPart factors % factoredPart factors)
      ((p - 1) / factoredPart factors / factoredPart factors) s

theorem factoredPart_dvd_predecessor {p : ℕ} : ∀ factors : List Factor,
    checkFactors p factors = true → factoredPart factors ∣ p - 1
  | [], _ => one_dvd _
  | f :: factors, h => by
    simp only [checkFactors, checkFactor, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨product, _⟩, _⟩, disjoint⟩, rest⟩ := h
    have c : Nat.Coprime f.power (factoredPart factors) := Nat.eq_of_beq_eq_true disjoint
    exact c.mul_dvd_of_dvd_of_dvd ⟨f.cofactor, (Nat.eq_of_beq_eq_true product).symm⟩
      (factoredPart_dvd_predecessor factors rest)

/-- **The test with the cube root.** -/
theorem prime_of_checkCubeRoot {p : ℕ} {factors : List Factor} {s : ℕ}
    (primes : ∀ f ∈ factors, f.prime.Prime) (h : checkCubeRoot p factors s = true) :
    p.Prime := by
  simp only [checkCubeRoot, Bool.and_eq_true] at h
  obtain ⟨⟨⟨large, checked⟩, bound⟩, test⟩ := h
  have hp : 1 < p := Nat.le_of_ble_eq_true large
  have cube := Nat.le_of_ble_eq_true bound
  by_contra composite
  have hr : p.minFac.Prime := Nat.minFac_prime hp.ne'
  have d := factoredPart_dvd hr (Nat.minFac_dvd p) factors primes checked
  have whole := factoredPart_dvd_predecessor factors checked
  generalize factoredPart factors = F at cube test d whole
  have hF : 0 < F := by
    rcases Nat.eq_zero_or_pos F with zero | positive
    · rw [zero] at cube
      omega
    · exact positive
  -- The least prime factor is `1 + a F`, and so is its cofactor.
  obtain ⟨m, product⟩ := Nat.minFac_dvd p
  have two := hr.two_le
  obtain ⟨a, ha⟩ := d
  have first : p.minFac = 1 + a * F := by
    rw [Nat.mul_comm] at ha
    omega
  have a0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with zero | positive
    · rw [zero, Nat.zero_mul] at first
      omega
    · exact positive
  have m1 : 1 < m := by
    by_contra small
    have either : m = 0 ∨ m = 1 := by omega
    rcases either with zero | one
    · rw [zero, Nat.mul_zero] at product
      omega
    · rw [one, Nat.mul_one] at product
      rw [← product] at hr
      exact composite hr
  obtain ⟨k, hk⟩ := whole
  have divides : F ∣ m - 1 := by
    have e : p - 1 = (m - 1) + F * (a * m) := by
      have full : p = m + F * (a * m) := by
        calc p = p.minFac * m := product
          _ = (1 + a * F) * m := by rw [first]
          _ = m + F * (a * m) := by ring
      omega
    have sum : F ∣ (m - 1) + F * (a * m) := ⟨k, by rw [← e, hk]⟩
    exact (Nat.dvd_add_left ⟨a * m, rfl⟩).mp sum
  obtain ⟨b, hb⟩ := divides
  have second : m = 1 + b * F := by
    rw [Nat.mul_comm] at hb
    omega
  have b0 : 0 < b := by
    rcases Nat.eq_zero_or_pos b with zero | positive
    · rw [zero, Nat.zero_mul] at second
      omega
    · exact positive
  have value : p = (1 + a * F) * (1 + b * F) := by
    rw [← first, ← second]
    exact product
  rw [value] at cube test
  have sizes := small_digits a0 b0 cube
  obtain ⟨remainder, quotient⟩ := digits hF sizes.2
  rw [remainder, quotient] at test
  obtain ⟨e, square⟩ := discriminant_isSquare a b
  exact notSquare test square
end Verin.Certificates.Primality
