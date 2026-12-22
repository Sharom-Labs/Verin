module
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.RingTheory.Polynomial.Pochhammer

@[expose] public section
namespace Verin.HypergeometricSeries
open Polynomial

noncomputable def poch (a : ℂ) (n : ℕ) : ℂ := (ascPochhammer ℂ n).eval a

private theorem poch_succ_left (a : ℂ) (n : ℕ) : poch a (n + 1) = a * poch (a + 1) n := by
  simp only [poch, ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_one]

noncomputable def coefficient (a b : List ℂ) (n : ℕ) : ℂ :=
  (a.map (poch · n)).prod / ((b.map (poch · n)).prod * (n.factorial : ℂ))

noncomputable def multiplier (a b : List ℂ) : ℂ := a.prod / b.prod

def increment (a : List ℂ) := a.map (· + 1)

private theorem prod_poch_succ (a : List ℂ) (n : ℕ) :
    (a.map (poch · (n+1))).prod = a.prod * ((increment a).map (poch · n)).prod := by
  simp only [poch_succ_left, List.prod_map_mul, increment, List.map_map, Function.comp_def]
  simp only [show (fun i : ℂ => i) = id from rfl, List.map_id]

private theorem coefficient_shift (a b : List ℂ) (n : ℕ) :
    (n + 1 : ℂ) * coefficient a b (n + 1) =
      multiplier a b * coefficient (increment a) (increment b) n := by
  simp only [coefficient, multiplier, prod_poch_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  calc
    _ = ((n + 1 : ℂ) * (a.prod * ((increment a).map (poch · n)).prod)) /
      ((n + 1 : ℂ) * (b.prod * (((increment b).map (poch · n)).prod * ↑n.factorial))) := by
        rw [← mul_div_assoc]; congr 1; ring
    _ = _ := by rw [mul_div_mul_left _ _ hn, div_mul_div_comm]

noncomputable def pfq (a b : List ℂ) (z : ℂ) : ℂ := ∑' n : ℕ, coefficient a b n * z ^ n

/-- Termwise differentiation on any open preconnected series domain with a
summable derivative majorant. This formulation also covers terminating series. -/
private theorem hasDerivAt_pfq {a b : List ℂ} {D : Set ℂ} {u : ℕ → ℝ} {z : ℂ}
    (openD : IsOpen D) (conn : IsPreconnected D) (origin : 0 ∈ D) (hz : z ∈ D)
    (hu : Summable u)
    (hbound : ∀ n : ℕ, ∀ t ∈ D, ‖coefficient a b n * (n * t ^ (n - 1))‖ ≤ u n) :
    HasDerivAt (pfq a b) (multiplier a b * pfq (increment a) (increment b) z) z := by
  have h0 : Summable (fun n : ℕ => coefficient a b n * (0 : ℂ) ^ n) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    simp [zero_pow (by simpa using hn : n ≠ 0)]
  have ht := hasDerivAt_tsum_of_isPreconnected hu openD conn
    (fun n t _ => (hasDerivAt_pow n t).const_mul (coefficient a b n)) hbound origin h0 hz
  refine ht.congr_deriv ?_
  let v (n : ℕ) := coefficient a b n * (n * z ^ (n - 1))
  have hv : Summable v := .of_norm_bounded hu fun n => hbound n z hz
  change (∑' n : ℕ, v n) = _
  rw [← hv.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one, v, Nat.cast_zero, zero_mul, mul_zero, zero_add,
    Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pfq, ← tsum_mul_left]
  congr 1
  funext n
  calc coefficient a b (n+1) * ((n+1 : ℂ) * z^n) =
      ((n + 1 : ℂ) * coefficient a b (n+1)) * z^n := by ring
    _ = _ := by rw [coefficient_shift, mul_assoc]

end Verin.HypergeometricSeries

@[expose] public section
namespace Verin.HypergeometricSeries

noncomputable def appellCoefficient (a b₁ b₂ c : ℂ) (m n : ℕ) : ℂ :=
  (poch a (m + n) * poch b₁ m * poch b₂ n) /
    (poch c (m + n) * (m.factorial : ℂ) * (n.factorial : ℂ))

private theorem appell_coefficient_x_shift (a b₁ b₂ c : ℂ) (m n : ℕ) :
    (m + 1 : ℂ) * appellCoefficient a b₁ b₂ c (m + 1) n =
      (a * b₁ / c) * appellCoefficient (a + 1) (b₁ + 1) b₂ (c + 1) m n := by
  have hm : (m + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  simp only [appellCoefficient, Nat.add_right_comm m 1 n, poch_succ_left, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_succ]
  rw [← mul_div_assoc]
  rw [show a * poch (a + 1) (m + n) * (b₁ * poch (b₁ + 1) m) * poch b₂ n =
    (a * b₁) * (poch (a + 1) (m + n) * poch (b₁ + 1) m * poch b₂ n) by ring]
  rw [show c * poch (c + 1) (m + n) * ((m + 1 : ℂ) * ↑m.factorial) * ↑n.factorial =
    (m + 1 : ℂ) * (c * (poch (c + 1) (m + n) * ↑m.factorial * ↑n.factorial)) by ring]
  rw [mul_div_mul_left _ _ hm, div_mul_div_comm]

noncomputable def appellXCoefficient (a b₁ b₂ c y : ℂ) (m : ℕ) : ℂ :=
  ∑' n : ℕ, appellCoefficient a b₁ b₂ c m n * y ^ n

noncomputable def appell (a b₁ b₂ c x y : ℂ) : ℂ :=
  ∑' m : ℕ, appellXCoefficient a b₁ b₂ c y m * x ^ m

/-- For fixed `y`, derivative in the first variable, on the domain of a
summable derivative majorant and convergence at the origin. -/
private theorem hasDerivAt_appell_x {a b₁ b₂ c x y : ℂ} {D : Set ℂ} {u : ℕ → ℝ}
    (openD : IsOpen D) (conn : IsPreconnected D) (origin : 0 ∈ D) (hx : x ∈ D)
    (hu : Summable u)
    (hbound : ∀ n : ℕ, ∀ t ∈ D, ‖appellXCoefficient a b₁ b₂ c y n * (n * t ^ (n - 1))‖ ≤ u n) :
    HasDerivAt (fun t => appell a b₁ b₂ c t y)
      ((a * b₁ / c) * appell (a + 1) (b₁ + 1) b₂ (c + 1) x y) x := by
  have shift (m : ℕ) : (m + 1 : ℂ) * appellXCoefficient a b₁ b₂ c y (m + 1) =
      (a * b₁ / c) * appellXCoefficient (a + 1) (b₁ + 1) b₂ (c + 1) y m := by
    simp only [appellXCoefficient, ← tsum_mul_left, ← mul_assoc, appell_coefficient_x_shift]
  have h0 : Summable (fun n : ℕ => appellXCoefficient a b₁ b₂ c y n * (0 : ℂ) ^ n) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    simp [zero_pow (by simpa using hn : n ≠ 0)]
  have ht := hasDerivAt_tsum_of_isPreconnected hu openD conn
    (fun n t _ => (hasDerivAt_pow n t).const_mul (appellXCoefficient a b₁ b₂ c y n)) hbound origin h0 hx
  refine ht.congr_deriv ?_
  let v (n : ℕ) := appellXCoefficient a b₁ b₂ c y n * (n * x ^ (n - 1))
  have hv : Summable v := .of_norm_bounded hu fun n => hbound n x hx
  change (∑' n : ℕ, v n) = _
  rw [← hv.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one, v, Nat.cast_zero, zero_mul, mul_zero, zero_add,
    Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, appell, ← tsum_mul_left]
  congr 1
  funext n
  calc appellXCoefficient a b₁ b₂ c y (n+1) * ((n+1 : ℂ) * x^n) =
      ((n + 1 : ℂ) * appellXCoefficient a b₁ b₂ c y (n+1)) * x^n := by ring
    _ = _ := by rw [shift, mul_assoc]

end Verin.HypergeometricSeries

@[expose] public section
namespace Verin.HypergeometricSeries

noncomputable def appellTerm (a b₁ b₂ c x y : ℂ) (m n : ℕ) : ℂ :=
  appellCoefficient a b₁ b₂ c m n * y ^ n * x ^ m

structure AppellSummable (a b₁ b₂ c x y : ℂ) : Prop where
  together : Summable fun p : ℕ × ℕ => appellTerm a b₁ b₂ c x y p.1 p.2
  first : ∀ n, Summable fun m => appellTerm a b₁ b₂ c x y m n
  second : ∀ m, Summable fun n => appellTerm a b₁ b₂ c x y m n

private theorem term_swap (a b₁ b₂ c x y : ℂ) (m n : ℕ) :
    appellTerm a b₁ b₂ c x y m n = appellTerm a b₂ b₁ c y x n m := by
  have h : appellCoefficient a b₁ b₂ c m n = appellCoefficient a b₂ b₁ c n m := by
    simp only [appellCoefficient, show n + m = m + n by omega]
    congr 1 <;> ring
  simp only [appellTerm, h]
  ring

private theorem appell_as_tsum (a b₁ b₂ c x y : ℂ) :
    appell a b₁ b₂ c x y = ∑' m : ℕ, ∑' n : ℕ, appellTerm a b₁ b₂ c x y m n := by
  simp only [appell, appellXCoefficient, appellTerm, tsum_mul_right]

private theorem appell_swap {a b₁ b₂ c x y : ℂ} (h : AppellSummable a b₁ b₂ c x y) :
    appell a b₁ b₂ c x y = appell a b₂ b₁ c y x := by
  rw [appell_as_tsum, appell_as_tsum, ← h.together.tsum_comm' h.second h.first]
  congr 1
  funext n
  congr 1
  funext m
  exact term_swap a b₁ b₂ c x y m n

private theorem hasDerivAt_appell_y {a b₁ b₂ c x y : ℂ} {D : Set ℂ} {u : ℕ → ℝ}
    (openD : IsOpen D) (conn : IsPreconnected D) (origin : 0 ∈ D) (hy : y ∈ D)
    (hu : Summable u)
    (hbound : ∀ n : ℕ, ∀ t ∈ D, ‖appellXCoefficient a b₂ b₁ c x n * (n * t ^ (n - 1))‖ ≤ u n)
    (hs : ∀ t ∈ D, AppellSummable a b₁ b₂ c x t)
    (hs' : AppellSummable (a + 1) (b₁) (b₂ + 1) (c + 1) x y) :
    HasDerivAt (fun t => appell a b₁ b₂ c x t)
      ((a * b₂ / c) * appell (a + 1) b₁ (b₂ + 1) (c + 1) x y) y := by
  rw [appell_swap hs']
  refine (hasDerivAt_appell_x openD conn origin hy hu hbound).congr_of_eventuallyEq ?_
  exact Filter.eventually_of_mem (openD.mem_nhds hy) (fun t ht => appell_swap (hs t ht))

end Verin.HypergeometricSeries

@[expose] public section
namespace Verin.Rules
open Verin.HypergeometricSeries

/-- Differentiate the defining pFq series with its parameters fixed. -/
theorem derivativeHypergeometric {a b : List ℂ} {D : Set ℂ} {u : ℕ → ℝ}
    {f : ℂ → ℂ} {z df : ℂ} (h : HasDerivAt f df z)
    (openD : IsOpen D) (conn : IsPreconnected D) (origin : 0 ∈ D) (hz : f z ∈ D)
    (hu : Summable u)
    (hbound : ∀ n : ℕ, ∀ t ∈ D, ‖coefficient a b n * (n * t ^ (n - 1))‖ ≤ u n) :
    HasDerivAt (fun t => pfq a b (f t))
      ((multiplier a b * pfq (increment a) (increment b) (f z)) * df) z :=
  (hasDerivAt_pfq openD conn origin hz hu hbound).comp z h

/-- Appell's first partial derivative, chained through its first argument. -/
theorem derivativeAppellF1First {a b₁ b₂ c y : ℂ} {D : Set ℂ} {u : ℕ → ℝ}
    {f : ℂ → ℂ} {z df : ℂ} (h : HasDerivAt f df z)
    (openD : IsOpen D) (conn : IsPreconnected D) (origin : 0 ∈ D) (hx : f z ∈ D)
    (hu : Summable u)
    (hbound : ∀ n : ℕ, ∀ t ∈ D, ‖appellXCoefficient a b₁ b₂ c y n * (n * t ^ (n - 1))‖ ≤ u n) :
    HasDerivAt (fun t => appell a b₁ b₂ c (f t) y)
      (((a * b₁ / c) * appell (a + 1) (b₁ + 1) b₂ (c + 1) (f z) y) * df) z :=
  (hasDerivAt_appell_x openD conn origin hx hu hbound).comp z h

/-- Appell's second partial derivative, chained through its second argument. -/
theorem derivativeAppellF1Second {a b₁ b₂ c x : ℂ} {D : Set ℂ} {u : ℕ → ℝ}
    {f : ℂ → ℂ} {z df : ℂ} (h : HasDerivAt f df z)
    (openD : IsOpen D) (conn : IsPreconnected D) (origin : 0 ∈ D) (hy : f z ∈ D)
    (hu : Summable u)
    (hbound : ∀ n : ℕ, ∀ t ∈ D, ‖appellXCoefficient a b₂ b₁ c x n * (n * t ^ (n - 1))‖ ≤ u n)
    (hs : ∀ t ∈ D, AppellSummable a b₁ b₂ c x t)
    (hs' : AppellSummable (a + 1) b₁ (b₂ + 1) (c + 1) x (f z)) :
    HasDerivAt (fun t => appell a b₁ b₂ c x (f t))
      (((a * b₂ / c) * appell (a + 1) b₁ (b₂ + 1) (c + 1) x (f z)) * df) z :=
  (hasDerivAt_appell_y openD conn origin hy hu hbound hs hs').comp z h

end Verin.Rules
