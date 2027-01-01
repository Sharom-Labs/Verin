module
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Int.Log
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Rounding an exact value once to `p` significant bits. The steps that do
    this are not equations: the outcome is `roundedValue g p x` for the exact
    value `x`, and the theorems say how far that is from `x`. Rounding twice
    differs from rounding once, so nothing here may be used as `x = y`. -/
@[expose] public section
namespace Verin.Rules

/-- A way to round to an integer: down, up, toward zero, or to the nearest
    with ties to the even one. -/
structure IntegerRounding (g : ℝ → ℤ) : Prop where
  monotone : Monotone g
  integer : ∀ n : ℤ, g n = n

/-- The last of `p` binary places of `x`. -/
noncomputable def lastPlace (p : ℕ) (x : ℝ) : ℝ := (2 : ℝ) ^ (Int.log 2 |x| + 1 - p)

/-- `x` rounded once to `p` significant bits. -/
noncomputable def roundedValue (g : ℝ → ℤ) (p : ℕ) (x : ℝ) : ℝ :=
  g (x / lastPlace p x) * lastPlace p x

/-- A number with at most `p` significant bits. (`2 ^ p` itself has one.) -/
def BinaryNumber (p : ℕ) (y : ℝ) : Prop := ∃ m e : ℤ, |m| ≤ 2 ^ p ∧ y = m * (2 : ℝ) ^ e

open Classical in
/-- To the nearest integer, and to the even one of two. -/
noncomputable def nearestEven (t : ℝ) : ℤ :=
  if Int.fract t < 1 / 2 ∨ Int.fract t = 1 / 2 ∧ Even ⌊t⌋ then ⌊t⌋ else ⌊t⌋ + 1

/-- Toward zero. -/
noncomputable def towardZero (t : ℝ) : ℤ := if 0 ≤ t then ⌊t⌋ else ⌈t⌉

private theorem nearestEvenBounds (t : ℝ) : ⌊t⌋ ≤ nearestEven t ∧ nearestEven t ≤ ⌊t⌋ + 1 := by
  unfold nearestEven
  split_ifs <;> constructor <;> omega

/-- The four directions of the settings are such roundings. -/
theorem roundingDirections : IntegerRounding Int.floor ∧ IntegerRounding Int.ceil ∧
    IntegerRounding towardZero ∧ IntegerRounding nearestEven := by
  refine ⟨⟨Int.floor_mono, Int.floor_intCast⟩, ⟨Int.ceil_mono, Int.ceil_intCast⟩,
    ⟨fun s t h => ?_, fun n => ?_⟩, ⟨fun s t h => ?_, fun n => ?_⟩⟩
  · unfold towardZero
    split_ifs with hs ht ht
    · exact Int.floor_mono h
    · exact absurd (hs.trans h) ht
    · have below : s ≤ ((0 : ℤ) : ℝ) := by
        rw [Int.cast_zero]
        exact (not_le.mp hs).le
      exact (Int.ceil_le.mpr below).trans (Int.floor_nonneg.mpr ht)
    · exact Int.ceil_mono h
  · unfold towardZero
    rw [Int.floor_intCast, Int.ceil_intCast, ite_self]
  · rcases (Int.floor_mono h).lt_or_eq with hlt | heq
    · have := (nearestEvenBounds s).2
      have := (nearestEvenBounds t).1
      omega
    · have order : Int.fract s ≤ Int.fract t := by
        have a := Int.floor_add_fract s
        have b := Int.floor_add_fract t
        rw [heq] at a
        linarith
      by_cases low : Int.fract t < 1 / 2 ∨ Int.fract t = 1 / 2 ∧ Even ⌊t⌋
      · have low' : Int.fract s < 1 / 2 ∨ Int.fract s = 1 / 2 ∧ Even ⌊s⌋ := by
          rcases low with lt | ⟨eq, even⟩
          · exact Or.inl (order.trans_lt lt)
          · rcases (order.trans_eq eq).lt_or_eq with lt | eq'
            · exact Or.inl lt
            · have even' : Even ⌊s⌋ := by
                rw [heq]
                exact even
              exact Or.inr ⟨eq', even'⟩
        have belowS : nearestEven s = ⌊s⌋ := ite_eq_left low'
        have belowT : nearestEven t = ⌊t⌋ := ite_eq_left low
        omega
      · have top : nearestEven t = ⌊t⌋ + 1 := ite_eq_right low
        have := (nearestEvenBounds s).2
        omega
  · have zero : Int.fract (n : ℝ) < 1 / 2 := by
      rw [Int.fract_intCast]
      exact one_half_pos
    have below : nearestEven (n : ℝ) = ⌊(n : ℝ)⌋ := ite_eq_left (Or.inl zero)
    exact below.trans (Int.floor_intCast n)

private theorem lastPlacePositive (p : ℕ) (x : ℝ) : 0 < lastPlace p x := zpow_pos two_pos _

/-- An integer rounding is off by at most 1. -/
private theorem integerRoundingNear {g : ℝ → ℤ} (hg : IntegerRounding g) (t : ℝ) :
    |(g t : ℝ) - t| ≤ 1 := by
  have low : ⌊t⌋ ≤ g t := by
    have h := hg.monotone (Int.floor_le t)
    rwa [hg.integer] at h
  have high : g t ≤ ⌈t⌉ := by
    have h := hg.monotone (Int.le_ceil t)
    rwa [hg.integer] at h
  have low' : (⌊t⌋ : ℝ) ≤ g t := Int.cast_le.mpr low
  have high' : (g t : ℝ) ≤ ⌈t⌉ := Int.cast_le.mpr high
  have a := Int.sub_one_lt_floor t
  have b := Int.ceil_lt_add_one t
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem topPlace (p : ℕ) (x : ℝ) :
    (((2 : ℤ) ^ p : ℤ) : ℝ) * lastPlace p x = (2 : ℝ) ^ (Int.log 2 |x| + 1) := by
  rw [lastPlace, Int.cast_pow, Int.cast_ofNat, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
  congr 1
  ring

private theorem firstPlace (q : ℕ) (x : ℝ) :
    (((2 : ℤ) ^ q : ℤ) : ℝ) * lastPlace (q + 1) x = (2 : ℝ) ^ Int.log 2 |x| := by
  rw [lastPlace, Int.cast_pow, Int.cast_ofNat, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
  congr 1
  push_cast
  ring

private theorem powerBelow {x : ℝ} (hx : x ≠ 0) : (2 : ℝ) ^ Int.log 2 |x| ≤ |x| := by
  have h := Int.zpow_log_le_self (b := 2) one_lt_two (abs_pos.mpr hx)
  rwa [Nat.cast_ofNat] at h

private theorem powerAbove (x : ℝ) : |x| < (2 : ℝ) ^ (Int.log 2 |x| + 1) := by
  have h := Int.lt_zpow_succ_log_self (b := 2) one_lt_two |x|
  rwa [Nat.cast_ofNat] at h

private theorem scaledBound (p : ℕ) (x : ℝ) :
    |x / lastPlace p x| ≤ (((2 : ℤ) ^ p : ℤ) : ℝ) := by
  rw [abs_div, abs_of_pos (lastPlacePositive p x), div_le_iff₀ (lastPlacePositive p x), topPlace]
  exact (powerAbove x).le

/-- What one rounding to `p` bits gives: a number with `p` bits, within one
    unit in the last place of the exact value, half a unit if the rounding is
    to the nearest integer, and on the same side as the integer rounding. -/
theorem roundedOnce {g : ℝ → ℤ} (hg : IntegerRounding g) (p : ℕ) (x : ℝ) :
    BinaryNumber p (roundedValue g p x) ∧
    |roundedValue g p x - x| ≤ (2 : ℝ) ^ (1 - p : ℤ) * |x| ∧
    ((∀ t, |(g t : ℝ) - t| ≤ 1 / 2) → |roundedValue g p x - x| ≤ (2 : ℝ) ^ (-p : ℤ) * |x|) ∧
    ((∀ t, (g t : ℝ) ≤ t) → roundedValue g p x ≤ x) ∧
    ((∀ t, t ≤ (g t : ℝ)) → x ≤ roundedValue g p x) := by
  have pos := lastPlacePositive p x
  have back : x / lastPlace p x * lastPlace p x = x := div_mul_cancel₀ x pos.ne'
  have gap : |roundedValue g p x - x| =
      |(g (x / lastPlace p x) : ℝ) - x / lastPlace p x| * lastPlace p x := by
    have e : roundedValue g p x - x =
        ((g (x / lastPlace p x) : ℝ) - x / lastPlace p x) * lastPlace p x := by
      rw [sub_mul, back, roundedValue]
    rw [e, abs_mul, abs_of_pos pos]
  have unit : lastPlace p x = (2 : ℝ) ^ (1 - p : ℤ) * (2 : ℝ) ^ Int.log 2 |x| := by
    rw [lastPlace, ← zpow_add₀ two_ne_zero]
    congr 1
    ring
  have small : ∀ c : ℝ, 0 ≤ c → (∀ t, |(g t : ℝ) - t| ≤ c) →
      |roundedValue g p x - x| ≤ c * (2 : ℝ) ^ (1 - p : ℤ) * |x| := by
    intro c hc near
    rcases eq_or_ne x 0 with rfl | hx
    · have zero : g 0 = 0 := by
        have h := hg.integer 0
        rwa [Int.cast_zero] at h
      rw [roundedValue, zero_div, zero, Int.cast_zero, zero_mul, sub_zero, abs_zero, mul_zero]
    · rw [gap]
      refine (mul_le_mul_of_nonneg_right (near _) pos.le).trans ?_
      rw [unit, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (powerBelow hx) (zpow_pos two_pos _).le) hc
  refine ⟨⟨g (x / lastPlace p x), _, ?_, rfl⟩, ?_, fun half => ?_, fun down => ?_, fun up => ?_⟩
  · obtain ⟨low, high⟩ := abs_le.mp (scaledBound p x)
    refine abs_le.mpr ⟨?_, ?_⟩
    · have h := hg.monotone (show ((-(2 ^ p) : ℤ) : ℝ) ≤ x / lastPlace p x by
        rw [Int.cast_neg]; exact low)
      rwa [hg.integer] at h
    · have h := hg.monotone high
      rwa [hg.integer] at h
  · have h := small 1 zero_le_one (integerRoundingNear hg)
    rwa [one_mul] at h
  · have h := small (1 / 2) one_half_pos.le half
    have e : (1 / 2 : ℝ) * (2 : ℝ) ^ (1 - p : ℤ) = (2 : ℝ) ^ (-p : ℤ) := by
      rw [sub_eq_add_neg, zpow_add₀ two_ne_zero, zpow_one]
      ring
    rwa [e] at h
  · have h := mul_le_mul_of_nonneg_right (down (x / lastPlace p x)) pos.le
    rwa [back] at h
  · have h := mul_le_mul_of_nonneg_right (up (x / lastPlace p x)) pos.le
    rwa [back] at h

private theorem positiveMonotone {g : ℝ → ℤ} (hg : IntegerRounding g) (q : ℕ) {x y : ℝ}
    (hx : 0 < x) (h : x ≤ y) : roundedValue g (q + 1) x ≤ roundedValue g (q + 1) y := by
  have hy : 0 < y := hx.trans_le h
  have order : Int.log 2 |x| ≤ Int.log 2 |y| := by
    rw [abs_of_pos hx, abs_of_pos hy]
    exact Int.log_mono_right hx h
  rcases order.lt_or_eq with hlt | heq
  · have top : roundedValue g (q + 1) x ≤ (2 : ℝ) ^ (Int.log 2 |x| + 1) := by
      have n := hg.monotone ((le_abs_self _).trans (scaledBound (q + 1) x))
      rw [hg.integer] at n
      rw [← topPlace (q + 1) x]
      exact mul_le_mul_of_nonneg_right (Int.cast_le.mpr n) (lastPlacePositive _ x).le
    have bottom : (2 : ℝ) ^ Int.log 2 |y| ≤ roundedValue g (q + 1) y := by
      have n : (((2 : ℤ) ^ q : ℤ) : ℝ) ≤ y / lastPlace (q + 1) y := by
        rw [le_div_iff₀ (lastPlacePositive _ y), firstPlace]
        exact (powerBelow hy.ne').trans_eq (abs_of_pos hy)
      have n := hg.monotone n
      rw [hg.integer] at n
      rw [← firstPlace q y]
      exact mul_le_mul_of_nonneg_right (Int.cast_le.mpr n) (lastPlacePositive _ y).le
    exact top.trans ((zpow_le_zpow_right₀ one_le_two (by omega)).trans bottom)
  · have same : lastPlace (q + 1) x = lastPlace (q + 1) y := by rw [lastPlace, lastPlace, heq]
    rw [roundedValue, roundedValue, same]
    have pos := lastPlacePositive (q + 1) y
    exact mul_le_mul_of_nonneg_right
      (Int.cast_le.mpr (hg.monotone (div_le_div_of_nonneg_right h pos.le))) pos.le

private theorem roundedNegative (g : ℝ → ℤ) (p : ℕ) (x : ℝ) :
    roundedValue (fun t => -g (-t)) p (-x) = -roundedValue g p x := by
  rw [roundedValue, roundedValue, lastPlace, lastPlace, abs_neg, neg_div, neg_neg, Int.cast_neg,
    neg_mul]

private theorem signKept {g : ℝ → ℤ} (hg : IntegerRounding g) (p : ℕ) (x : ℝ) :
    (x ≤ 0 → roundedValue g p x ≤ 0) ∧ (0 ≤ x → 0 ≤ roundedValue g p x) := by
  have zero : g 0 = 0 := by
    have h := hg.integer 0
    rwa [Int.cast_zero] at h
  have pos := (lastPlacePositive p x).le
  constructor
  · intro h
    have n := hg.monotone (div_nonpos_of_nonpos_of_nonneg h pos)
    rw [zero] at n
    exact mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr n) pos
  · intro h
    have n := hg.monotone (div_nonneg h pos)
    rw [zero] at n
    exact mul_nonneg (by exact_mod_cast n) pos

theorem roundedMonotone {g : ℝ → ℤ} (hg : IntegerRounding g) {p : ℕ} (hp : p ≠ 0) :
    Monotone (roundedValue g p) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
  intro x y h
  rcases lt_or_ge 0 x with hx | hx
  · exact positiveMonotone hg q hx h
  · rcases lt_or_ge y 0 with hy | hy
    · have mirrored : IntegerRounding fun t => -g (-t) :=
        ⟨fun s t h => neg_le_neg (hg.monotone (neg_le_neg h)), fun n => by
          rw [← Int.cast_neg, hg.integer, neg_neg]⟩
      have n := positiveMonotone mirrored q (neg_pos.mpr hy) (neg_le_neg h)
      rw [roundedNegative g, roundedNegative g] at n
      exact neg_le_neg_iff.mp n
    · exact ((signKept hg _ x).1 hx).trans ((signKept hg _ y).2 hy)

/-- If both ends of an enclosure round to the same number, so does the value
    inside it. -/
theorem roundedEnclosure {g : ℝ → ℤ} (hg : IntegerRounding g) {p : ℕ} (hp : p ≠ 0)
    {low x high : ℝ} (h : low ≤ x ∧ x ≤ high)
    (agree : roundedValue g p low = roundedValue g p high) :
    roundedValue g p x = roundedValue g p low :=
  le_antisymm ((roundedMonotone hg hp h.2).trans_eq agree.symm) (roundedMonotone hg hp h.1)

end Verin.Rules
