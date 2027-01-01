module
public import Verin.Certificates.Ideals
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.GCDMonoid.Basic
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Tactic.FieldSimp

/-! Partial fractions, greatest common divisors, coprimality, and resultants.

A partial fraction decomposition of `p / q` lists each part `n / d` with its
complement `e`, so that `c * q = d * e`. The parts then have the common
denominator `c * q`, and the identity is `c * p = Σ n * e`, without the product of
all denominators. The complements also show that no part has a pole where
`p / q` has none: the one condition of the theorem is `q ≠ 0`. -/
@[expose] public section
namespace Verin.Certificates
open Sparse

structure FractionPart where
  numerator : Sparse
  denominator : Sparse
  complement : Sparse

def checkComplements (c : ℤ) (q : Sparse) : List FractionPart → Bool
  | [] => true
  | part :: parts =>
    same (scale c q) (times part.denominator part.complement) && checkComplements c q parts

def sumOfParts : List FractionPart → Sparse
  | [] => []
  | part :: parts => plus (times part.numerator part.complement) (sumOfParts parts)

/-- `p / q` is the sum of the parts. A polynomial part has denominator one. -/
def checkPartialFractions (c : ℤ) (p q : Sparse) (parts : List FractionPart) : Bool :=
  !decide (c = 0) && checkComplements c q parts && same (scale c p) (sumOfParts parts)

section Field
variable {K : Type*} [Field K]

theorem parts_sum (v : ℕ → K) {c : ℤ} {q : Sparse} (nonzero : (c : K) * value v q ≠ 0) :
    ∀ parts : List FractionPart, checkComplements c q parts = true →
      (∀ part ∈ parts, value v part.denominator ≠ 0) ∧
      (parts.map fun part => value v part.numerator / value v part.denominator).sum =
        value v (sumOfParts parts) / ((c : K) * value v q)
  | [], _ => by
    refine ⟨fun _ mem => absurd mem List.not_mem_nil, ?_⟩
    simp only [List.map_nil, List.sum_nil, sumOfParts, value, zero_div]
  | part :: parts, h => by
    simp only [checkComplements, Bool.and_eq_true] at h
    obtain ⟨all, sum⟩ := parts_sum v nonzero parts h.2
    have e := value_same v h.1
    rw [value_scale, value_times] at e
    have product : value v part.denominator * value v part.complement ≠ 0 := by
      rw [← e]
      exact nonzero
    have hd := left_ne_zero_of_mul product
    have he := right_ne_zero_of_mul product
    constructor
    · intro other mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact hd
      · exact all other mem
    · have first : value v part.numerator / value v part.denominator =
          value v part.numerator * value v part.complement / ((c : K) * value v q) := by
        rw [e, mul_div_mul_right _ _ he]
      rw [List.map_cons, List.sum_cons, sum, first, ← add_div]
      simp only [sumOfParts, value_plus, value_times]

/-- **Partial fractions**: wherever `q` isn't zero, neither is a denominator
of a part, and the parts add up to `p / q`. With the indeterminate of a
field of rational functions for the variable it is the identity there. -/
theorem partialFractions [CharZero K] {c : ℤ} {p q : Sparse} {parts : List FractionPart}
    (h : checkPartialFractions c p q parts = true) {v : ℕ → K} (hq : value v q ≠ 0) :
    (∀ part ∈ parts, value v part.denominator ≠ 0) ∧
    value v p / value v q =
      (parts.map fun part => value v part.numerator / value v part.denominator).sum := by
  simp only [checkPartialFractions, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  obtain ⟨⟨hc, complements⟩, identity⟩ := h
  have c0 : (c : K) ≠ 0 := Int.cast_ne_zero.mpr hc
  obtain ⟨all, sum⟩ := parts_sum v (mul_ne_zero c0 hq) parts complements
  refine ⟨all, ?_⟩
  rw [sum, ← value_same v identity, value_scale, mul_div_mul_left _ _ c0]
end Field

/-! ### Divisors -/

/-- `c₁ * p = g * a`, `c₂ * q = g * b`, and `c₃ * g = u * p + w * q`. -/
structure DivisorCertificate where
  (c₁ c₂ c₃ : ℤ)
  (a b u w : Sparse)

def checkGcd (p q g : Sparse) (t : DivisorCertificate) : Bool :=
  !decide (t.c₁ = 0) && !decide (t.c₂ = 0) && !decide (t.c₃ = 0) &&
    same (scale t.c₁ p) (times g t.a) && same (scale t.c₂ q) (times g t.b) &&
    same (scale t.c₃ g) (plus (times t.u p) (times t.w q))

/-- `c = u * p + w * q`. -/
def checkCoprime (c : ℤ) (p q u w : Sparse) : Bool :=
  !decide (c = 0) && same (scale c one) (plus (times u p) (times w q))

section Ring
variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem integer_isUnit {c : ℤ} (hc : c ≠ 0) : IsUnit (c : R) := by
  have e : algebraMap ℚ R (c : ℚ) = (c : R) := map_intCast (algebraMap ℚ R) c
  rw [← e]
  exact (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hc)).map (algebraMap ℚ R)

variable (v : ℕ → R)

/-- **Greatest common divisor**: `g` divides both, and every common divisor
divides `g`. True in every ring with the rationals, several variables included,
when `g` has cofactors. -/
theorem greatestCommonDivisor {p q g : Sparse} {t : DivisorCertificate}
    (h : checkGcd p q g t = true) :
    value v g ∣ value v p ∧ value v g ∣ value v q ∧
      ∀ k : R, k ∣ value v p → k ∣ value v q → k ∣ value v g := by
  simp only [checkGcd, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, e₁⟩, e₂⟩, e₃⟩ := h
  have i₁ := value_same v e₁
  have i₂ := value_same v e₂
  have i₃ := value_same v e₃
  rw [value_scale, value_times] at i₁ i₂
  rw [value_scale, value_plus, value_times, value_times] at i₃
  refine ⟨(integer_isUnit h₁).dvd_mul_left.mp ⟨_, i₁⟩,
    (integer_isUnit h₂).dvd_mul_left.mp ⟨_, i₂⟩, ?_⟩
  intro k hp hq
  apply (integer_isUnit h₃).dvd_mul_left.mp
  rw [i₃]
  exact dvd_add (hp.mul_left _) (hq.mul_left _)

/-- In a ring with a `gcd`, such as `ℚ[X]`, it is that one up to a unit. -/
theorem gcd_associated {R : Type*} [CommRing R] [IsDomain R] [Algebra ℚ R] [GCDMonoid R]
    (v : ℕ → R) {p q g : Sparse} {t : DivisorCertificate} (h : checkGcd p q g t = true) :
    Associated (gcd (value v p) (value v q)) (value v g) := by
  obtain ⟨left, right, greatest⟩ := greatestCommonDivisor v h
  exact associated_of_dvd_dvd (greatest _ (gcd_dvd_left _ _) (gcd_dvd_right _ _))
    (dvd_gcd left right)

theorem coprime {c : ℤ} {p q u w : Sparse} (h : checkCoprime c p q u w = true) :
    IsCoprime (value v p) (value v q) := by
  simp only [checkCoprime, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  have e := value_same v h.2
  rw [value_scale, value_one, mul_one, value_plus, value_times, value_times] at e
  obtain ⟨unit, hu⟩ := integer_isUnit (R := R) h.1
  refine ⟨((unit⁻¹ : Rˣ) : R) * value v u, ((unit⁻¹ : Rˣ) : R) * value v w, ?_⟩
  have one : ((unit⁻¹ : Rˣ) : R) * (c : R) = 1 := by rw [← hu, Units.inv_mul]
  linear_combination one - ((unit⁻¹ : Rˣ) : R) * e
end Ring

/-! ### Resultants -/

section Resultant
open Polynomial

/-- Coprime polynomials in one variable over the rationals have a nonzero
resultant, so no common zero in any extension field. -/
theorem resultant_ne_zero_of_check {c : ℤ} {p q u w : Sparse}
    (h : checkCoprime c p q u w = true) (v : ℕ → ℚ[X]) :
    (value v p).resultant (value v q) ≠ 0 :=
  resultant_ne_zero _ _ (coprime v h)

variable {A : Type*} [CommRing A]

/-- **One step of Euclid's algorithm for the value of a resultant**: with
`g = r + f * q`, where `r` has degree at most `n`, the formal degree `n + k` of
`g` falls to `n`, and the arguments change places. The steps end at
`resultant_C_zero_right`, a constant. -/
theorem resultantStep {f g q r : A[X]} {m n k : ℕ} (division : g = r + f * q)
    (hq : q.natDegree + m ≤ n + k) (hf : f.natDegree ≤ m) (hr : r.natDegree ≤ n) :
    resultant f g m (n + k) = f.coeff m ^ k * ((-1) ^ (m * n) * resultant r f n m) := by
  rw [division, resultant_add_mul_right _ _ _ _ _ hq hf, resultant_add_right_deg _ _ _ _ _ hr,
    resultant_comm f r m n]

/-- A resultant is an eliminant: it has cofactors, so it vanishes at the
parameters of a common zero. -/
theorem resultant_vanishes {B : Type*} [CommRing B] (φ : A →+* B) {f g : A[X]} {m n : ℕ}
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) (degree : m ≠ 0 ∨ n ≠ 0) {x : B}
    (zf : f.eval₂ φ x = 0) (zg : g.eval₂ φ x = 0) : φ (resultant f g m n) = 0 := by
  obtain ⟨p, q, _, _, identity⟩ := exists_mul_add_mul_eq_C_resultant f g hf hg degree
  have e := congrArg (eval₂ φ x) identity
  rw [eval₂_add, eval₂_mul, eval₂_mul, zf, zg, zero_mul, zero_mul, add_zero, eval₂_C] at e
  exact e.symm
end Resultant
end Verin.Certificates
