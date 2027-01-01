module
public import Verin.Certificates.Sparse
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Span

/-! Membership in an ideal, by cofactors.

`d * p = Σ qᵢ * gᵢ` with an integer `d ≠ 0` puts `p` into the ideal of the
`gᵢ` over the rationals. From this follow the equality of two ideals, membership
in the radical (a power of `p`), zeros (`p` vanishes wherever all `gᵢ` do),
and the absence of zeros (`p = 1`).

With `v i = X i` the theorems are about `MvPolynomial ℕ ℚ`; with numbers
they are about one point. That a polynomial is *not* in an ideal needs a
Gröbner basis: see `Verin.Rules.Groebner`. -/
@[expose] public section
namespace Verin.Certificates
open Sparse

/-- `d * p = Σ q * g` over the rows `(q, g)`, and `d ≠ 0`. -/
def checkMembership (d : ℤ) (p : Sparse) (rows : List (Sparse × Sparse)) : Bool :=
  !decide (d = 0) && same (scale d p) (combination rows)

/-- The ideal that the second entries of the rows generate. -/
def rowIdeal {R : Type*} [CommRing R] (v : ℕ → R) (rows : List (Sparse × Sparse)) : Ideal R :=
  Ideal.span {x | ∃ row ∈ rows, x = value v row.2}

section
variable {R : Type*} [CommRing R] (v : ℕ → R) {d : ℤ} {p : Sparse} {rows : List (Sparse × Sparse)}

theorem checkMembership_identity (h : checkMembership d p rows = true) :
    d ≠ 0 ∧ (d : R) * value v p = (rows.map fun row => value v row.1 * value v row.2).sum := by
  simp only [checkMembership, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  refine ⟨h.1, ?_⟩
  rw [← value_scale, value_same v h.2, value_combination]

theorem combination_mem (rows : List (Sparse × Sparse)) :
    (rows.map fun row => value v row.1 * value v row.2).sum ∈ rowIdeal v rows := by
  apply list_sum_mem
  intro x hx
  obtain ⟨row, mem, rfl⟩ := List.mem_map.mp hx
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨row, mem, rfl⟩)

/-- Division by a nonzero integer stays in an ideal over the rationals. -/
theorem mem_of_integer_multiple [Algebra ℚ R] {I : Ideal R} {x : R} (hd : d ≠ 0)
    (h : (d : R) * x ∈ I) : x ∈ I := by
  have q : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
  have u : algebraMap ℚ R (d : ℚ)⁻¹ * (d : R) = 1 := by
    have e : algebraMap ℚ R (d : ℚ) = (d : R) := map_intCast (algebraMap ℚ R) d
    rw [← e, ← map_mul, inv_mul_cancel₀ q, map_one]
  have m := I.mul_mem_left (algebraMap ℚ R (d : ℚ)⁻¹) h
  rwa [← mul_assoc, u, one_mul] at m

/-- **Ideal membership with cofactors.** -/
theorem membership [Algebra ℚ R] (h : checkMembership d p rows = true) :
    value v p ∈ rowIdeal v rows := by
  obtain ⟨hd, e⟩ := checkMembership_identity v h
  apply mem_of_integer_multiple hd
  rw [e]
  exact combination_mem v rows

/-- **Radical membership**: a power of `p` has cofactors. -/
theorem radicalMembership [Algebra ℚ R] {n : ℕ} (h : checkMembership d (power p n) rows = true) :
    value v p ∈ (rowIdeal v rows).radical := by
  refine Ideal.mem_radical_iff.mpr ⟨n, ?_⟩
  rw [← value_power]
  exact membership v h

/-- **The ideal is everything**: `1` has cofactors. -/
theorem wholeRing [Algebra ℚ R] (h : checkMembership d one rows = true) :
    rowIdeal v rows = ⊤ := by
  rw [Ideal.eq_top_iff_one, ← value_one v]
  exact membership v h

/-- **A polynomial vanishes at the zeros of the generators.** The radical
membership `p ^ n` gives the same, with `pow_eq_zero_iff`. -/
theorem vanishes [IsDomain R] [CharZero R] (h : checkMembership d p rows = true)
    (zeros : ∀ row ∈ rows, value v row.2 = 0) : value v p = 0 := by
  obtain ⟨hd, e⟩ := checkMembership_identity v h
  have z : (rows.map fun row => value v row.1 * value v row.2).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨row, mem, rfl⟩ := List.mem_map.mp hx
    rw [zeros row mem, mul_zero]
  rw [z] at e
  exact (mul_eq_zero.mp e).resolve_left (Int.cast_ne_zero.mpr hd)

/-- **A system without solutions**, over every field of characteristic
zero (the weak Nullstellensatz, in the direction that needs no closed field). -/
theorem noCommonZero [IsDomain R] [CharZero R] (h : checkMembership d one rows = true) :
    ¬ ∀ row ∈ rows, value v row.2 = 0 := fun zeros =>
  one_ne_zero ((value_one v).symm.trans (vanishes v h zeros))
end

/-! ### Equal ideals -/

/-- The ideal that a list of polynomials generates. -/
def listIdeal {R : Type*} [CommRing R] (v : ℕ → R) (generators : List Sparse) : Ideal R :=
  Ideal.span {x | ∃ g ∈ generators, x = value v g}

/-- Pair cofactors with generators. Missing cofactors are zero. -/
def pairRows : List Sparse → List Sparse → List (Sparse × Sparse)
  | q :: cofactors, g :: generators => (q, g) :: pairRows cofactors generators
  | _, _ => []

/-- Each member, with its `d` and its cofactors in the generators. -/
def checkContained (generators : List Sparse) : List (Sparse × ℤ × List Sparse) → Bool
  | [] => true
  | (p, d, cofactors) :: members =>
    checkMembership d p (pairRows cofactors generators) && checkContained generators members

theorem pairRows_mem : ∀ (cofactors generators : List Sparse) (row : Sparse × Sparse),
    row ∈ pairRows cofactors generators → row.2 ∈ generators
  | [], _, _, h => by simp [pairRows] at h
  | _ :: _, [], _, h => by simp [pairRows] at h
  | q :: cofactors, g :: generators, row, h => by
    simp only [pairRows, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (pairRows_mem cofactors generators row h)

section
variable {R : Type*} [CommRing R] [Algebra ℚ R] (v : ℕ → R)

theorem checkContained_mem (generators : List Sparse) :
    ∀ members : List (Sparse × ℤ × List Sparse), checkContained generators members = true →
      ∀ member ∈ members, value v member.1 ∈ listIdeal v generators
  | [], _, _, h => absurd h List.not_mem_nil
  | (p, d, cofactors) :: members, h, member, mem => by
    simp only [checkContained, Bool.and_eq_true] at h
    rcases List.mem_cons.mp mem with rfl | mem
    · have inside := membership v h.1
      refine Ideal.span_mono ?_ inside
      rintro x ⟨row, hrow, rfl⟩
      exact ⟨row.2, pairRows_mem _ _ _ hrow, rfl⟩
    · exact checkContained_mem generators members h.2 member mem

/-- **Equal ideals**: each generator of one is a combination of the other's. -/
theorem equalIdeals {left right : List (Sparse × ℤ × List Sparse)}
    (hl : checkContained (right.map (·.1)) left = true)
    (hr : checkContained (left.map (·.1)) right = true) :
    listIdeal v (left.map (·.1)) = listIdeal v (right.map (·.1)) := by
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro x ⟨g, hg, rfl⟩
    obtain ⟨member, mem, rfl⟩ := List.mem_map.mp hg
    exact checkContained_mem v _ left hl member mem
  · refine Ideal.span_le.mpr ?_
    rintro x ⟨g, hg, rfl⟩
    obtain ⟨member, mem, rfl⟩ := List.mem_map.mp hg
    exact checkContained_mem v _ right hr member mem
end

/-- Membership for polynomials, with the value at a point for free: the
polynomial `value X p` evaluates to `value v p`. -/
theorem eval_value (v : ℕ → ℚ) (p : Sparse) :
    MvPolynomial.eval v (value MvPolynomial.X p) = value v p := by
  rw [map_value]
  simp only [MvPolynomial.eval_X]
end Verin.Certificates
