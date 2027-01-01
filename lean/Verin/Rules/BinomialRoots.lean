module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SplitIfs
public import Verin.Rules.RootListing

/-! The roots of `a x^n + b` in radicals, with the index `root` counts by.
    They are `ρ (-1)^(t/n)` with `ρ = |b/a|^(1/n)`, where `t` runs through the
    numbers below `2n` of one parity: even for `-b/a > 0`, odd otherwise. -/
@[expose] public section
namespace Verin.Rules
open Polynomial

/-- The number of real roots, for the parity `s` of the phases. -/
def binomialRealRoots (n s : ℕ) : ℕ :=
  (if s = 0 then 1 else 0) + (if n % 2 = s then 1 else 0)

/-- The phase in the upper half-plane that root `i` or its conjugate has: the
    largest first, so that the real parts increase. -/
def binomialAngle (n s i : ℕ) : ℕ :=
  n - (if n % 2 = s then 2 else 1) - 2 * ((i - binomialRealRoots n s) / 2)

/-- The phase of root `i`: first the negative and the positive real root, if
    they exist, then the conjugate pairs, the lower member first. -/
def binomialPhase (n s i : ℕ) : ℕ :=
  if i < binomialRealRoots n s then (if i = 0 ∧ n % 2 = s then n else 0)
  else if (i - binomialRealRoots n s) % 2 = 0 then 2 * n - binomialAngle n s i
  else binomialAngle n s i

/-- Root `i`, for the radius `ρ`. -/
noncomputable def binomialRoot (ρ : ℂ) (n s i : ℕ) : ℂ :=
  if i < binomialRealRoots n s then (if i = 0 ∧ n % 2 = s then -1 * ρ else ρ)
  else ρ * (-1 : ℂ) ^ ((binomialPhase n s i / n : ℚ) : ℂ)

private theorem realRootCases (n : ℕ) {s : ℕ} (hs : s < 2) :
    (s = 0 ∧ n % 2 = 0 ∧ binomialRealRoots n s = 2) ∨
    (s = 0 ∧ n % 2 = 1 ∧ binomialRealRoots n s = 1) ∨
    (s = 1 ∧ n % 2 = 1 ∧ binomialRealRoots n s = 1) ∨
    (s = 1 ∧ n % 2 = 0 ∧ binomialRealRoots n s = 0) := by
  unfold binomialRealRoots
  split_ifs <;> omega

private theorem phaseCases {n s i : ℕ} (hs : s < 2) (hi : i < n) :
    (i < binomialRealRoots n s ∧ i = 0 ∧ n % 2 = s ∧ binomialPhase n s i = n) ∨
    (i < binomialRealRoots n s ∧ ¬(i = 0 ∧ n % 2 = s) ∧ s = 0 ∧ binomialPhase n s i = 0) ∨
    (¬i < binomialRealRoots n s ∧ 0 < binomialAngle n s i ∧ binomialAngle n s i < n ∧
      binomialAngle n s i % 2 = s ∧
      (((i - binomialRealRoots n s) % 2 = 0 ∧
          binomialPhase n s i = 2 * n - binomialAngle n s i) ∨
        ((i - binomialRealRoots n s) % 2 = 1 ∧ binomialPhase n s i = binomialAngle n s i))) := by
  have hr := realRootCases n hs
  unfold binomialPhase binomialAngle
  generalize binomialRealRoots n s = R at hr ⊢
  rcases hr with ⟨rfl, parity, rfl⟩ | ⟨rfl, parity, rfl⟩ | ⟨rfl, parity, rfl⟩ |
    ⟨rfl, parity, rfl⟩ <;> split_ifs <;> omega

/-- Later pairs have a smaller angle; within a pair the lower root is first. -/
private theorem angleOrder {n s i j : ℕ} (hs : s < 2) (hij : i < j) (hj : j < n)
    (hi : ¬i < binomialRealRoots n s) :
    binomialAngle n s j < binomialAngle n s i ∨
      (binomialAngle n s j = binomialAngle n s i ∧ (i - binomialRealRoots n s) % 2 = 0 ∧
        (j - binomialRealRoots n s) % 2 = 1) := by
  have hr := realRootCases n hs
  unfold binomialAngle
  generalize binomialRealRoots n s = R at hr hi ⊢
  rcases hr with ⟨rfl, parity, rfl⟩ | ⟨rfl, parity, rfl⟩ | ⟨rfl, parity, rfl⟩ |
    ⟨rfl, parity, rfl⟩ <;> split_ifs <;> omega

private theorem phaseParity {n s i : ℕ} (hs : s < 2) (hi : i < n) :
    binomialPhase n s i % 2 = s := by
  have h := phaseCases hs hi
  omega

private noncomputable def circlePoint (r : ℝ) (n t : ℕ) : ℂ :=
  (r : ℂ) * Complex.exp (((Real.pi * (t / n) : ℝ) : ℂ) * Complex.I)

private theorem pointRe (r : ℝ) (n t : ℕ) :
    (circlePoint r n t).re = r * Real.cos (Real.pi * (t / n)) := by
  rw [circlePoint, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

private theorem pointIm (r : ℝ) (n t : ℕ) :
    (circlePoint r n t).im = r * Real.sin (Real.pi * (t / n)) := by
  rw [circlePoint, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

private theorem phaseValue (n t : ℕ) : (-1 : ℂ) ^ ((t / n : ℚ) : ℂ) =
    Complex.exp (((Real.pi * (t / n) : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr one_ne_zero), Complex.log_neg_one]
  congr 1
  push_cast
  ring

private theorem pointAtZero (r : ℝ) (n : ℕ) : circlePoint r n 0 = (r : ℂ) := by
  rw [circlePoint, Nat.cast_zero, zero_div, mul_zero, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, mul_one]

private theorem pointAtDegree (r : ℝ) {n : ℕ} (hn : n ≠ 0) :
    circlePoint r n n = ((-r : ℝ) : ℂ) := by
  have h : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [circlePoint, div_self h, mul_one, Complex.exp_pi_mul_I, mul_neg, mul_one, Complex.ofReal_neg]

private theorem rootAsPoint (r : ℝ) {n s i : ℕ} (hs : s < 2) (hi : i < n) :
    binomialRoot (r : ℂ) n s i = circlePoint r n (binomialPhase n s i) := by
  have hn : n ≠ 0 := by omega
  rcases phaseCases hs hi with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, _, h3⟩ | ⟨h0, _⟩
  · rw [binomialRoot, ite_eq_left h0, ite_eq_left (And.intro h1 h2), h3, pointAtDegree r hn, neg_one_mul,
      Complex.ofReal_neg]
  · rw [binomialRoot, ite_eq_left h0, ite_eq_right h1, h3, pointAtZero]
  · rw [binomialRoot, ite_eq_right h0, phaseValue, circlePoint]

private theorem pointPower (r : ℝ) {n : ℕ} (hn : n ≠ 0) (t : ℕ) :
    circlePoint r n t ^ n = ((r ^ n : ℝ) : ℂ) * (-1) ^ t := by
  have h : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have cancel : (n : ℂ) * ((t : ℂ) / n) = t := mul_div_cancel₀ _ h
  have angle : (n : ℂ) * (((Real.pi * (t / n) : ℝ) : ℂ) * Complex.I) =
      (t : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
    push_cast
    linear_combination ((Real.pi : ℂ) * Complex.I) * cancel
  rw [circlePoint, mul_pow, ← Complex.exp_nat_mul, angle, Complex.exp_nat_mul,
    Complex.exp_pi_mul_I, Complex.ofReal_pow]

/-- The angle of the conjugate. -/
private theorem mirroredAngle {n t : ℕ} (hn : n ≠ 0) (ht : t < n) :
    Real.pi * (((2 * n - t : ℕ) : ℝ) / n) = 2 * Real.pi - Real.pi * (t / n) := by
  have h : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have cancel : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ h
  rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, div_eq_mul_inv, div_eq_mul_inv]
  linear_combination 2 * Real.pi * cancel

private theorem angleBounds {n t : ℕ} (h0 : 0 < t) (ht : t < n) :
    0 < Real.pi * ((t : ℝ) / n) ∧ Real.pi * ((t : ℝ) / n) < Real.pi := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (h0.trans ht)
  exact ⟨mul_pos Real.pi_pos (div_pos (Nat.cast_pos.mpr h0) hn),
    mul_lt_of_lt_one_right Real.pi_pos ((div_lt_one hn).mpr (Nat.cast_lt.mpr ht))⟩

private theorem realFirst (x : ℝ) {w : ℂ} (hw : w.im ≠ 0) :
    RootBefore (x : ℂ) w ∧ (x : ℂ) ≠ w :=
  ⟨Or.inl ⟨Complex.ofReal_im x, Or.inl hw⟩, fun h => hw (by rw [← h, Complex.ofReal_im])⟩

private theorem pointsBefore {r : ℝ} (hr : 0 < r) {n s i j : ℕ} (hs : s < 2) (hij : i < j)
    (hj : j < n) :
    RootBefore (circlePoint r n (binomialPhase n s i)) (circlePoint r n (binomialPhase n s j)) ∧
      circlePoint r n (binomialPhase n s i) ≠ circlePoint r n (binomialPhase n s j) := by
  have hn : n ≠ 0 := by omega
  -- The two members of a pair, by the angle of the upper one.
  have pair {t A : ℕ} (h0 : 0 < A) (hA : A < n) (ht : t = 2 * n - A ∨ t = A) :
      (circlePoint r n t).re = r * Real.cos (Real.pi * (A / n)) ∧
        (circlePoint r n t).im ≠ 0 := by
    have b := angleBounds h0 hA
    have p : 0 < r * Real.sin (Real.pi * ((A : ℝ) / n)) :=
      mul_pos hr (Real.sin_pos_of_pos_of_lt_pi b.1 b.2)
    rcases ht with rfl | rfl
    · rw [pointRe, pointIm, mirroredAngle hn hA, Real.cos_two_pi_sub, Real.sin_two_pi_sub, mul_neg]
      exact ⟨rfl, neg_ne_zero.mpr p.ne'⟩
    · rw [pointRe, pointIm]
      exact ⟨rfl, p.ne'⟩
  rcases phaseCases hs hj with ⟨_, j0, _⟩ | ⟨jr, jn, js, jp⟩ | ⟨jr, jA, jAn, _, jp⟩
  · omega
  · -- Both are real, so the first one is negative.
    have count := realRootCases n hs
    rcases phaseCases hs (hij.trans hj) with ⟨_, _, _, ip⟩ | ⟨_, i0, _⟩ | ⟨ir, _⟩
    · rw [ip, jp, pointAtDegree r hn, pointAtZero]
      have h : -r < r := by linarith
      refine ⟨Or.inl ⟨Complex.ofReal_im _, Or.inr ?_⟩, fun e => h.ne (Complex.ofReal_injective e)⟩
      rw [Complex.ofReal_re, Complex.ofReal_re]
      exact h.le
    · omega
    · omega
  · have later := pair jA jAn (jp.imp And.right And.right)
    rcases phaseCases hs (hij.trans hj) with ⟨_, _, _, ip⟩ | ⟨_, _, _, ip⟩ | ⟨ir, iA, iAn, _, ip⟩
    · rw [ip, pointAtDegree r hn]
      exact realFirst _ later.2
    · rw [ip, pointAtZero]
      exact realFirst _ later.2
    · have earlier := pair iA iAn (ip.imp And.right And.right)
      rcases angleOrder hs hij hj ir with less | ⟨same, ie, jo⟩
      · have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr (iA.trans iAn)
        have angles : Real.pi * ((binomialAngle n s j : ℝ) / n) <
            Real.pi * ((binomialAngle n s i : ℝ) / n) :=
          mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (Nat.cast_lt.mpr less) hnr) Real.pi_pos
        have h : (circlePoint r n (binomialPhase n s i)).re <
            (circlePoint r n (binomialPhase n s j)).re := by
          rw [earlier.1, later.1]
          exact mul_lt_mul_of_pos_left (Real.cos_lt_cos_of_nonneg_of_le_pi
            (angleBounds jA jAn).1.le (angleBounds iA iAn).2.le angles) hr
        exact ⟨Or.inr ⟨earlier.2, later.2, Or.inl h⟩, fun e => h.ne (congrArg Complex.re e)⟩
      · have it : binomialPhase n s i = 2 * n - binomialAngle n s i := by omega
        have jt : binomialPhase n s j = binomialAngle n s i := by omega
        have b := angleBounds iA iAn
        have p : 0 < r * Real.sin (Real.pi * ((binomialAngle n s i : ℝ) / n)) :=
          mul_pos hr (Real.sin_pos_of_pos_of_lt_pi b.1 b.2)
        have iIm : (circlePoint r n (binomialPhase n s i)).im =
            -(r * Real.sin (Real.pi * ((binomialAngle n s i : ℝ) / n))) := by
          rw [it, pointIm, mirroredAngle hn iAn, Real.sin_two_pi_sub, mul_neg]
        have jIm : (circlePoint r n (binomialPhase n s j)).im =
            r * Real.sin (Real.pi * ((binomialAngle n s i : ℝ) / n)) := by
          rw [jt, pointIm]
        have h : (circlePoint r n (binomialPhase n s i)).im <
            (circlePoint r n (binomialPhase n s j)).im := by
          rw [iIm, jIm]
          linarith
        refine ⟨Or.inr ⟨earlier.2, later.2, Or.inr ⟨?_, Or.inr ⟨?_, h.le⟩⟩⟩,
          fun e => h.ne (congrArg Complex.im e)⟩
        · rw [earlier.1, later.1, same]
        · rw [iIm, jIm, abs_neg]

/-- The list `root` counts through: entry `i` is `binomialRoot ρ n s i`. The
    powers are the principal ones. The rule uses it for `n > 2`. -/
theorem binomialRootsInRadicals {a b : ℚ} {n : ℕ} (hn : n ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (zs : List ℂ) :
    RootListing (C a * X ^ n + C b) zs ↔
      zs = (List.range n).map (binomialRoot (((|-b / a| : ℚ) : ℂ) ^ ((1 / n : ℚ) : ℂ)) n
        (if -b / a < 0 then 1 else 0)) := by
  have hq : -b / a ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb) ha
  have product : C a * X ^ n + C b = C a * (X ^ n - C (-b / a)) := by
    have e : a * (-b / a) = -b := mul_div_cancel₀ _ ha
    rw [mul_sub, ← C_mul, e, C_neg, sub_neg_eq_add]
  have roots : (C a * X ^ n + C b : ℚ[X]).aroots ℂ = nthRoots n ((-b / a : ℚ) : ℂ) := by
    rw [product, aroots_C_mul _ ha, aroots_def, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, eq_ratCast, nthRoots]
  generalize -b / a = q at hq roots ⊢
  have hs : (if q < 0 then 1 else 0 : ℕ) < 2 := by split_ifs <;> omega
  have size : (0 : ℝ) < ((|q| : ℚ) : ℝ) := Rat.cast_pos.mpr (abs_pos.mpr hq)
  -- `binomialRoot` is stated for a complex radius; this one is real.
  obtain ⟨r, hr, power, radius⟩ : ∃ r : ℝ, 0 < r ∧ r ^ n = ((|q| : ℚ) : ℝ) ∧
      ((|q| : ℚ) : ℂ) ^ ((1 / n : ℚ) : ℂ) = (r : ℂ) := by
    refine ⟨((|q| : ℚ) : ℝ) ^ ((n : ℝ)⁻¹), Real.rpow_pos_of_pos size _,
      Real.rpow_inv_natCast_pow size.le hn, ?_⟩
    have e : ((1 / n : ℚ) : ℂ) = (((n : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [one_div, Rat.cast_inv, Rat.cast_natCast, Complex.ofReal_inv, Complex.ofReal_natCast]
    rw [Complex.ofReal_cpow size.le, Complex.ofReal_ratCast, e]
  rw [radius]
  have sign : ((|q| : ℚ) : ℂ) * (-1) ^ (if q < 0 then 1 else 0 : ℕ) = (q : ℂ) := by
    split_ifs with h
    · rw [abs_of_neg h, pow_one, Rat.cast_neg, neg_mul_neg, mul_one]
    · rw [abs_of_nonneg (not_lt.mp h), pow_zero, mul_one]
  generalize (if q < 0 then 1 else 0 : ℕ) = s at hs sign ⊢
  have entries : ∀ i < n, binomialRoot (r : ℂ) n s i ∈ nthRoots n (q : ℂ) := by
    intro i hi
    rw [mem_nthRoots (Nat.pos_of_ne_zero hn), rootAsPoint r hs hi, pointPower r hn, power,
      Complex.ofReal_ratCast, neg_one_pow_eq_pow_mod_two, phaseParity hs hi, sign]
  have order : ((List.range n).map (binomialRoot (r : ℂ) n s)).Pairwise
      fun z w => RootBefore z w ∧ z ≠ w := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
    intro i j hi hj hij
    rw [rootAsPoint r hs (List.mem_range.mp hi), rootAsPoint r hs (List.mem_range.mp hj)]
    exact pointsBefore hr hs hij (List.mem_range.mp hj)
  have listing : RootListing (C a * X ^ n + C b)
      ((List.range n).map (binomialRoot (r : ℂ) n s)) := by
    refine ⟨?_, order.imp And.left⟩
    rw [roots]
    refine Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset
      (Multiset.coe_nodup.mpr (order.imp And.right))).mpr fun z hz => ?_) ?_
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hz)
      exact entries i (List.mem_range.mp hi)
    · rw [Multiset.coe_card, List.length_map, List.length_range]
      exact card_nthRoots n _
  constructor
  · exact fun h => rootListingUnique h listing
  · rintro rfl
    exact listing

end Verin.Rules
