module
public import Verin.Certificates.Univariate
public import Verin.Rules.RootIsolation

/-! Counts of real roots and tables of signs, with the whole computation in
the kernel.

`Verin.Rules.RootIsolation` has Sturm's theorem for a chain of remainders.
Here the chain is a list of integer polynomials: each division is checked by
multiplying back, each degree is the length of a list, and the signs at a
rational endpoint `a / b` are those of integers. -/
@[expose] public section
namespace Verin.Certificates.RealRoots
open Polynomial Verin.Certificates.Univariate Verin.Theory.Sturm

/-- `c * p + e * r + q * quotient = 0`: up to positive factors, `r` is the
remainder of `p` divided by `q` with its sign changed. -/
structure Division where
  remainder : Univariate
  c : ℤ
  e : ℤ
  quotient : Univariate

def checkChain : Univariate → Univariate → List Division → Bool
  | p, q, [] => lastNonzero p && Univariate.isZero q
  | p, q, s :: steps =>
    lastNonzero p && lastNonzero q && decide (0 < s.c) && decide (0 < s.e) &&
      Univariate.isZero (plus (scale s.c p) (plus (scale s.e s.remainder) (times q s.quotient))) &&
      Nat.blt s.remainder.length q.length && checkChain q s.remainder steps

def chainOf : Univariate → Univariate → List Division → List Univariate
  | p, _, [] => [p]
  | p, q, s :: steps => p :: chainOf q s.remainder steps

theorem chain_of_check : ∀ (steps : List Division) (p q : Univariate), checkChain p q steps = true →
    Chain (polynomial ℝ p) (polynomial ℝ q) ((chainOf p q steps).map (polynomial ℝ))
  | [], p, q, h => by
    simp only [checkChain, Bool.and_eq_true] at h
    rw [polynomial_isZero q h.2]
    change Chain _ _ [polynomial ℝ p]
    exact Chain.last (polynomial_ne_zero h.1)
  | s :: steps, p, q, h => by
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hp, hq⟩, hc⟩, he⟩, identity⟩, shorter⟩, rest⟩ := h
    have tail := chain_of_check steps q s.remainder rest
    have c0 : (0 : ℝ) < (s.c : ℝ) := by exact_mod_cast hc
    have e0 : (0 : ℝ) < (s.e : ℝ) := by exact_mod_cast he
    have small : (polynomial ℝ s.remainder).degree < (polynomial ℝ q).degree :=
      degree_lt_degree (Nat.le_of_ble_eq_true shorter) hq
    change Chain _ _ (polynomial ℝ p :: (chainOf q s.remainder steps).map (polynomial ℝ))
    refine Chain.step (polynomial_ne_zero hp) (polynomial_ne_zero hq) ((s.c : ℝ) / (s.e : ℝ))
      (div_pos c0 e0) ?_ small tail
    have i := polynomial_isZero (A := ℝ) _ identity
    rw [polynomial_plus, polynomial_plus, polynomial_scale, polynomial_scale,
      polynomial_times] at i
    have unit : (C ((s.e : ℝ)⁻¹) : ℝ[X]) * C (s.e : ℝ) = 1 := by
      rw [← C_mul, inv_mul_cancel₀ e0.ne', C_1]
    refine ⟨C ((s.e : ℝ)⁻¹) * polynomial ℝ s.quotient, ?_⟩
    rw [div_eq_mul_inv, C_mul]
    linear_combination (-(C ((s.e : ℝ)⁻¹))) * i + polynomial ℝ s.remainder * unit

/-- The variations of the integer values of the chain. -/
def variationsAt (a b : ℤ) (chain : List Univariate) : ℕ :=
  (chain.map (scaledValue a b)).signVariations

theorem sign_scaledValue {a b : ℤ} (hb : 0 < b) (p : Univariate) :
    SignType.sign ((polynomial ℝ p).eval ((a : ℝ) / (b : ℝ))) =
      SignType.sign (scaledValue a b p) := by
  have pb : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have e := scaledValue_eq (K := ℝ) (a := a) pb.ne' p
  have s : SignType.sign ((scaledValue a b p : ℤ) : ℝ) = SignType.sign (scaledValue a b p) :=
    sign_intCast _
  rw [← s, e, sign_mul, sign_pos (pow_pos pb _), one_mul]

theorem variationsAt_eq {a b : ℤ} (hb : 0 < b) (chain : List Univariate) :
    ((chain.map (polynomial ℝ)).map (eval ((a : ℝ) / (b : ℝ)))).signVariations =
      variationsAt a b chain := by
  unfold variationsAt
  apply List.signVariations_congr
  rw [List.map_map, List.map_map, List.map_map]
  apply List.map_congr_left
  intro p _
  exact sign_scaledValue hb p

/-- `p` has `count` distinct roots between the fractions `low / b < high / d`,
and none at the ends. -/
def checkCount (p : Univariate) (steps : List Division) (low b high d : ℤ) (count : ℕ) : Bool :=
  decide (0 < b) && decide (0 < d) && decide (low * d < high * b) &&
    !decide (scaledValue low b p = 0) && !decide (scaledValue high d p = 0) &&
    checkChain p (Univariate.derivative p) steps &&
    Nat.beq (variationsAt low b (chainOf p (Univariate.derivative p) steps))
      (count + variationsAt high d (chainOf p (Univariate.derivative p) steps))

theorem eval_ne_zero {a b : ℤ} (hb : 0 < b) {p : Univariate} (h : scaledValue a b p ≠ 0) :
    (polynomial ℝ p).eval ((a : ℝ) / (b : ℝ)) ≠ 0 := by
  intro zero
  have pb : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have e := scaledValue_eq (K := ℝ) (a := a) pb.ne' p
  rw [zero, mul_zero] at e
  exact h (Int.cast_eq_zero.mp e)

/-- What a successful count says, in the terms of Sturm's theorem. -/
theorem checkCount_spec {p : Univariate} {steps : List Division} {low b high d : ℤ} {count : ℕ}
    (h : checkCount p steps low b high d count = true) :
    (low : ℝ) / (b : ℝ) < (high : ℝ) / (d : ℝ) ∧
    (polynomial ℝ p).eval ((low : ℝ) / (b : ℝ)) ≠ 0 ∧
    (polynomial ℝ p).eval ((high : ℝ) / (d : ℝ)) ≠ 0 ∧
    ∃ l, Chain (polynomial ℝ p) (Polynomial.derivative (polynomial ℝ p)) l ∧
      (l.map (eval ((low : ℝ) / (b : ℝ)))).signVariations =
        count + (l.map (eval ((high : ℝ) / (d : ℝ)))).signVariations := by
  simp only [checkCount, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨hb, hd⟩, order⟩, hl⟩, hh⟩, chain⟩, variations⟩ := h
  have pb : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have pd : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  refine ⟨?_, eval_ne_zero hb hl, eval_ne_zero hd hh,
    (chainOf p (Univariate.derivative p) steps).map (polynomial ℝ), ?_, ?_⟩
  · rw [div_lt_div_iff₀ pb pd]
    exact_mod_cast order
  · rw [← polynomial_derivative]
    exact chain_of_check steps p _ chain
  · rw [variationsAt_eq hb, variationsAt_eq hd]
    exact Nat.eq_of_beq_eq_true variations

/-- **Sturm's count**: the number of distinct real roots in the interval. -/
theorem rootCount {p : Univariate} {steps : List Division} {low b high d : ℤ} {count : ℕ}
    (h : checkCount p steps low b high d count = true) :
    ((polynomial ℝ p).roots.toFinset.filter
      (fun x => (low : ℝ) / (b : ℝ) < x ∧ x ≤ (high : ℝ) / (d : ℝ))).card = count := by
  obtain ⟨order, hl, hh, l, chain, variations⟩ := checkCount_spec h
  have hp : polynomial ℝ p ≠ 0 := by
    intro zero
    rw [zero, eval_zero] at hl
    exact hl rfl
  have sturm := Verin.Rules.sturmVariations hp order.le (.inl hl) (.inl hh)
  rw [← chain.variations_eq, ← chain.variations_eq, variations, Nat.add_sub_cancel] at sturm
  exact sturm.symm

/-- **An isolated root**: exactly one in the closed interval. -/
theorem isolated {p : Univariate} {steps : List Division} {low b high d : ℤ}
    (h : checkCount p steps low b high d 1 = true) :
    ∃! x, x ∈ Set.Icc ((low : ℝ) / (b : ℝ)) ((high : ℝ) / (d : ℝ)) ∧
      (polynomial ℝ p).eval x = 0 := by
  obtain ⟨order, hl, hh, l, chain, variations⟩ := checkCount_spec h
  refine Verin.Rules.realRootIsolationCertificate _ _ _ (.inr ⟨order, hl, hh, l, chain, ?_⟩)
  rw [variations, Nat.add_sub_cancel]

/-! ### Signs -/

/-- No roots in an interval, closed or not, and one positive value: the
polynomial is positive there. -/
theorem positive_of_no_root {p : ℝ[X]} {s : Set ℝ} (connected : s.OrdConnected)
    (nowhere : ∀ x ∈ s, p.eval x ≠ 0) {c : ℝ} (hc : c ∈ s) (sample : 0 < p.eval c) :
    ∀ x ∈ s, 0 < p.eval x := by
  intro x hx
  by_contra bad
  have negative : p.eval x < 0 := lt_of_le_of_ne (not_lt.mp bad) (nowhere x hx)
  have continuous : ContinuousOn (fun y => p.eval y) (Set.uIcc x c) := p.continuous.continuousOn
  obtain ⟨y, hy, zero⟩ := intermediate_value_uIcc continuous
    (Set.mem_uIcc.mpr (.inl ⟨negative.le, sample.le⟩) : (0 : ℝ) ∈ Set.uIcc (p.eval x) (p.eval c))
  exact nowhere y (connected.uIcc_subset hx hc hy) zero

/-- **One row of a sign table**: between two consecutive sample points a count
of zero and the sign at one end give the sign on the closed interval. -/
theorem positiveOn {p : Univariate} {steps : List Division} {low b high d : ℤ}
    (h : checkCount p steps low b high d 0 = true) (sample : 0 < scaledValue low b p) :
    ∀ x ∈ Set.Icc ((low : ℝ) / (b : ℝ)) ((high : ℝ) / (d : ℝ)), 0 < (polynomial ℝ p).eval x := by
  have count := rootCount h
  obtain ⟨order, hl, _, _⟩ := checkCount_spec h
  have hb : 0 < b := by
    simp only [checkCount, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1.1.1.1
  have hp : polynomial ℝ p ≠ 0 := by
    intro zero
    rw [zero, eval_zero] at hl
    exact hl rfl
  have start : 0 < (polynomial ℝ p).eval ((low : ℝ) / (b : ℝ)) := by
    rw [← sign_eq_one_iff, sign_scaledValue hb, sign_eq_one_iff]
    exact sample
  refine positive_of_no_root Set.ordConnected_Icc ?_ (Set.left_mem_Icc.mpr order.le) start
  intro x hx zero
  rcases hx.1.eq_or_lt with equal | above
  · rw [← equal] at zero
    exact hl zero
  · have mem : x ∈ (polynomial ℝ p).roots.toFinset.filter
        (fun x => (low : ℝ) / (b : ℝ) < x ∧ x ≤ (high : ℝ) / (d : ℝ)) := by
      rw [Finset.mem_filter, Multiset.mem_toFinset, mem_roots hp]
      exact ⟨zero, above, hx.2⟩
    rw [Finset.card_eq_zero.mp count] at mem
    exact Finset.notMem_empty x mem

def allNonnegative : Univariate → Bool
  | [] => true
  | a :: p => decide (0 ≤ a) && allNonnegative p

/-- The constant term is positive, and the others are not negative. -/
def checkNoSignChange : Univariate → Bool
  | [] => false
  | a :: p => decide (0 < a) && allNonnegative p

theorem eval_nonneg {x : ℝ} (hx : 0 ≤ x) : ∀ p : Univariate, allNonnegative p = true →
    0 ≤ (polynomial ℝ p).eval x
  | [], _ => by simp only [polynomial, eval_zero, le_refl]
  | a :: p, h => by
    simp only [allNonnegative, Bool.and_eq_true, decide_eq_true_eq] at h
    have ha : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast h.1
    rw [eval_cons]
    exact add_nonneg ha (mul_nonneg hx (eval_nonneg hx p h.2))

/-- Descartes' rule without a change of sign, after the translation by `m`:
the polynomial is positive from `m` on. -/
theorem positiveFrom {p : Univariate} {m : ℤ} (h : checkNoSignChange (translate m p) = true) :
    ∀ x : ℝ, (m : ℝ) ≤ x → 0 < (polynomial ℝ p).eval x := by
  have key : ∀ (q : Univariate) (y : ℝ), checkNoSignChange q = true → 0 ≤ y →
      0 < (polynomial ℝ q).eval y := by
    intro q y hq hy
    cases q with
    | nil => exact absurd hq Bool.false_ne_true
    | cons a q =>
      simp only [checkNoSignChange, Bool.and_eq_true, decide_eq_true_eq] at hq
      have ha : (0 : ℝ) < (a : ℝ) := by exact_mod_cast hq.1
      rw [eval_cons]
      exact add_pos_of_pos_of_nonneg ha (mul_nonneg hy (eval_nonneg hy q hq.2))
  intro x hx
  have e := eval_translate m (x - (m : ℝ)) p
  rw [sub_add_cancel] at e
  rw [← e]
  exact key _ _ h (sub_nonneg.mpr hx)

/-- The same up to `-m`, by reflection. -/
theorem positiveUpTo {p : Univariate} {m : ℤ}
    (h : checkNoSignChange (translate m (negateVariable p)) = true) :
    ∀ x : ℝ, x ≤ -(m : ℝ) → 0 < (polynomial ℝ p).eval x := by
  intro x hx
  have e := positiveFrom h (-x) (by linarith)
  rwa [eval_negateVariable, neg_neg] at e

/-- **The roots on the whole line**: all are in an interval outside of which
the signs are fixed, and there they are counted. The signs of the
polynomial outside are those of `left * p` and `right * p`. -/
theorem allRoots {p : Univariate} {steps : List Division} {left right m : ℤ} {count : ℕ}
    (h : checkCount p steps (-m) 1 m 1 count = true)
    (above : checkNoSignChange (translate m (scale right p)) = true)
    (below : checkNoSignChange (translate m (negateVariable (scale left p))) = true) :
    (polynomial ℝ p).roots.toFinset.card = count := by
  have counted := rootCount h
  rw [← counted]
  congr 1
  symm
  apply Finset.filter_true_of_mem
  intro x mem
  have zero : (polynomial ℝ p).eval x = 0 :=
    (mem_roots'.mp (Multiset.mem_toFinset.mp mem)).2
  constructor
  · by_contra outside
    have le : x ≤ -(m : ℝ) := by
      have := not_lt.mp outside
      simpa only [Int.cast_neg, Int.cast_one, div_one] using this
    have sign := positiveUpTo below x le
    rw [polynomial_scale, eval_mul, zero, mul_zero] at sign
    exact lt_irrefl _ sign
  · by_contra outside
    have le : (m : ℝ) ≤ x := by
      have := (not_le.mp outside).le
      simpa only [Int.cast_one, div_one] using this
    have sign := positiveFrom above x le
    rw [polynomial_scale, eval_mul, zero, mul_zero] at sign
    exact lt_irrefl _ sign
end Verin.Certificates.RealRoots
