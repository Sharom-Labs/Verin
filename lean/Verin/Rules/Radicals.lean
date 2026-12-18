module

public import Verin.Rules.Powers
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! Rational powers of positive rationals in canonical form: a rational
    coefficient times `∏ m_f^f`, one integer base per distinct exponent
    `0 < f < 1`, the bases pairwise coprime and squarefree. Per prime this is
    `c ∏ p^(e p)` with `0 ≤ e p < 1`, which is unique (`radicalUnique`). All
    rewrites use the principal branch at positive real bases. -/
public section
namespace Verin.Rules

/-- Powers distribute over products of nonnegative reals, for every exponent. -/
theorem positiveProductPower (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (a : ℂ) :
    ((x * y : ℝ) : ℂ) ^ a = (x : ℂ) ^ a * (y : ℂ) ^ a := by
  rw [Complex.ofReal_mul]
  exact Complex.mul_cpow_ofReal_nonneg hx hy a

/-- A positive denominator moves into the exponent: `(1/x)^a = x^(-a)`. -/
theorem positiveInversePower (x : ℝ) (hx : 0 < x) (a : ℂ) :
    ((x⁻¹ : ℝ) : ℂ) ^ a = (x : ℂ) ^ (-a) := by
  rw [Complex.ofReal_inv, Complex.inv_cpow _ _ ?_, Complex.cpow_neg]
  rw [Complex.arg_ofReal_of_nonneg hx.le]
  exact Real.pi_pos.ne

/-- The integer part of an exponent leaves a rational factor:
    `x^(n + f) = x^n · x^f` at a nonzero rational `x`. -/
theorem positiveIntegerPart (x : ℚ) (hx : x ≠ 0) (n : ℤ) (f : ℂ) :
    (x : ℂ) ^ ((n : ℂ) + f) = ((x ^ n : ℚ) : ℂ) * (x : ℂ) ^ f := by
  rw [Complex.cpow_add _ _ (by exact_mod_cast hx), Complex.cpow_intCast]
  push_cast
  rfl

private theorem valuationOfPrime (q p : ℕ) [hq : Fact q.Prime] (hp : p.Prime) :
    padicValRat q p = if p = q then 1 else 0 := by
  split_ifs with h
  · subst h
    exact padicValRat.self hq.out.one_lt
  · have := Fact.mk hp
    rw [padicValRat.of_nat]
    exact_mod_cast multiplicity_primes (Ne.symm h)

private theorem productNonzero (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (k : ℕ → ℕ) :
    (∏ p ∈ S, (p : ℚ) ^ k p) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (by exact_mod_cast (hS p hp).ne_zero)

private theorem valuationOfProduct (q : ℕ) [Fact q.Prime] (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (k : ℕ → ℕ) :
    padicValRat q (∏ p ∈ S, (p : ℚ) ^ k p) = ∑ p ∈ S, (k p : ℤ) * padicValRat q p := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hp : ∀ p ∈ S, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast (hS a (Finset.mem_insert_self a S)).ne_zero
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      padicValRat.mul (pow_ne_zero _ ha0) (productNonzero S hp k), padicValRat.pow, ih hp]

private theorem valuationAt (q : ℕ) [hq : Fact q.Prime] (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (k : ℕ → ℕ) (hmem : q ∈ S) : padicValRat q (∏ p ∈ S, (p : ℚ) ^ k p) = k q := by
  rw [valuationOfProduct q S hS k, Finset.sum_eq_single q]
  · rw [valuationOfPrime q q hq.out]
    simp
  · intro p hp hpq
    rw [valuationOfPrime q p (hS p hp)]
    simp [hpq]
  · intro h
    exact absurd hmem h

private theorem scaledNatural (r : ℚ) (hr : 0 ≤ r) (N : ℕ) (h : r.den ∣ N) :
    ∃ k : ℕ, (k : ℚ) = r * N := by
  obtain ⟨m, rfl⟩ := h
  refine ⟨r.num.toNat * m, ?_⟩
  have hnum : ((r.num.toNat : ℕ) : ℚ) = (r.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hr)
  push_cast
  rw [hnum, ← Rat.mul_den_eq_num r]
  ring

private theorem scaledPower (S : Finset ℕ) (N : ℕ) (g : ℕ → ℚ) (k : ℕ → ℕ)
    (hk : ∀ p ∈ S, (k p : ℚ) = g p * N) :
    (∏ p ∈ S, (p : ℝ) ^ (g p : ℝ)) ^ N = ((∏ p ∈ S, (p : ℚ) ^ k p : ℚ) : ℝ) := by
  rw [← Finset.prod_pow]
  push_cast
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg p), ← Real.rpow_natCast]
  congr 1
  have h := congrArg (fun r : ℚ => (r : ℝ)) (hk p hp)
  push_cast at h
  linarith

/-- **Uniqueness of the canonical form.** Over distinct primes, a nonzero
    rational times prime powers with exponents in `[0, 1)` determines the
    coefficient and every exponent. Raising to a common denominator `N`
    gives rationals, whose `p`-adic valuations differ by a multiple of `N`
    smaller than `N`. Grouping primes by exponent (`positiveProductPower`)
    makes this the uniqueness of `c ∏ m_f^f` with squarefree, pairwise
    coprime `m_f` and distinct `f ∈ (0, 1)`. -/
theorem radicalUnique (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (c d : ℚ) (hc : c ≠ 0)
    (e f : ℕ → ℚ) (he : ∀ p ∈ S, 0 ≤ e p ∧ e p < 1) (hf : ∀ p ∈ S, 0 ≤ f p ∧ f p < 1)
    (h : (c : ℝ) * ∏ p ∈ S, (p : ℝ) ^ (e p : ℝ) = (d : ℝ) * ∏ p ∈ S, (p : ℝ) ^ (f p : ℝ)) :
    c = d ∧ ∀ p ∈ S, e p = f p := by
  set N := ∏ p ∈ S, (e p).den * (f p).den with hN
  have hNpos : 0 < N := Finset.prod_pos fun p _ => Nat.mul_pos (e p).den_pos (f p).den_pos
  have hdvde : ∀ p ∈ S, (e p).den ∣ N := fun p hp =>
    (Dvd.intro _ rfl).trans (Finset.dvd_prod_of_mem _ hp)
  have hdvdf : ∀ p ∈ S, (f p).den ∣ N := fun p hp =>
    (Dvd.intro_left _ rfl).trans (Finset.dvd_prod_of_mem _ hp)
  choose! a ha using fun p hp => scaledNatural (e p) (he p hp).1 N (hdvde p hp)
  choose! b hb using fun p hp => scaledNatural (f p) (hf p hp).1 N (hdvdf p hp)
  have hq : c ^ N * ∏ p ∈ S, (p : ℚ) ^ a p = d ^ N * ∏ p ∈ S, (p : ℚ) ^ b p := by
    have h' := congrArg (· ^ N) h
    simp only [mul_pow] at h'
    rw [scaledPower S N e a ha, scaledPower S N f b hb] at h'
    exact_mod_cast h'
  have hd : d ≠ 0 := by
    rintro rfl
    rw [zero_pow hNpos.ne', zero_mul] at hq
    exact mul_ne_zero (pow_ne_zero _ hc) (productNonzero S hS a) hq
  have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hexp : ∀ p ∈ S, e p = f p := by
    intro q hmem
    have := Fact.mk (hS q hmem)
    have hv := congrArg (padicValRat q) hq
    rw [padicValRat.mul (pow_ne_zero _ hc) (productNonzero S hS a),
      padicValRat.mul (pow_ne_zero _ hd) (productNonzero S hS b), padicValRat.pow,
      padicValRat.pow, valuationAt q S hS a hmem, valuationAt q S hS b hmem] at hv
    have hlt : ∀ (g : ℕ → ℚ) (k : ℕ → ℕ), (∀ p ∈ S, (k p : ℚ) = g p * N) →
        (∀ p ∈ S, 0 ≤ g p ∧ g p < 1) → k q < N := by
      intro g k hk hg
      have hreal : (k q : ℚ) < N := by
        rw [hk q hmem]
        have hpos : (0 : ℚ) < N := by exact_mod_cast hNpos
        nlinarith [(hg q hmem).2]
      exact_mod_cast hreal
    have hal := hlt e a ha he
    have hbl := hlt f b hb hf
    have hdiv : (N : ℤ) ∣ (a q : ℤ) - b q :=
      ⟨padicValRat q d - padicValRat q c, by rw [mul_sub]; linarith⟩
    have habs : |(a q : ℤ) - b q| < N := by
      rw [abs_lt]
      constructor <;> omega
    have hab : (a q : ℚ) = b q := by
      have := Int.eq_zero_of_abs_lt_dvd hdiv habs
      exact_mod_cast (show (a q : ℤ) = b q by linarith)
    rw [ha q hmem, hb q hmem] at hab
    exact mul_right_cancel₀ hNq hab
  refine ⟨?_, hexp⟩
  have hP : (0 : ℝ) < ∏ p ∈ S, (p : ℝ) ^ (f p : ℝ) :=
    Finset.prod_pos fun p hp => Real.rpow_pos_of_pos (by exact_mod_cast (hS p hp).pos) _
  rw [Finset.prod_congr rfl fun p hp => by rw [hexp p hp]] at h
  exact_mod_cast mul_right_cancel₀ hP.ne' h

example := positiveProductPower 2 3 (by norm_num) (by norm_num) (1/2)
example := positiveInversePower 2 (by norm_num) (1/2)
example := positiveIntegerPart 2 (by norm_num) 1 (1/2)

end Verin.Rules
