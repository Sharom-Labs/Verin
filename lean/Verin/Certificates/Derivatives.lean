module
public import Verin.Certificates.Ideals
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Derivatives of polynomials in functions that have polynomial derivatives.

The variables of a `Sparse` are functions here: `x`, `exp x`, `1 / x`,
`sin x`, and so on. A list of rules has the derivative of each, as a
polynomial in the same functions: `1` for `x`, `e` for `e = exp x`, `-r²`
for `r = 1 / x`, `r` for `log x`. A function without a rule is a constant.
The kernel differentiates; that each rule is right on the set in
question is a hypothesis, which Mathlib's `HasDerivAt` lemmas prove.

Relations between the functions, such as `s² + c² = 1` or `r * x = 1`, come in
as the generators of an ideal (see `Verin.Certificates.Ideals`). -/
@[expose] public section
namespace Verin.Certificates
namespace Sparse

/-- The derivative of `c * wrap s`, where `wrap` puts back the exponents
that were passed. -/
def deriveMonomial (c : ℤ) : (List ℕ → List ℕ) → List Sparse → List ℕ → Sparse
  | _, _, [] => []
  | wrap, rules, 0 :: s => deriveMonomial c (fun t => wrap (0 :: t)) rules.tail s
  | wrap, rules, (e + 1) :: s =>
    plus (timesTerm (c * ((e : ℤ) + 1)) (wrap (e :: s)) (rules.getD 0 []))
      (deriveMonomial c (fun t => wrap ((e + 1) :: t)) rules.tail s)

def derive (rules : List Sparse) : Sparse → Sparse
  | [] => []
  | (c, s) :: p => plus (deriveMonomial c (fun t => t) rules s) (derive rules p)

def deriveTimes (rules : List Sparse) : ℕ → Sparse → Sparse
  | 0, p => p
  | n + 1, p => derive rules (deriveTimes rules n p)

/-- Polynomials in place of the variables. -/
def composeMonomial : List Sparse → List ℕ → Sparse
  | _, [] => one
  | inner, e :: s => times (power (inner.getD 0 []) e) (composeMonomial inner.tail s)

def compose (inner : List Sparse) : Sparse → Sparse
  | [] => []
  | (c, s) :: p => plus (scale c (composeMonomial inner s)) (compose inner p)

theorem getD_tail (l : List Sparse) (i : ℕ) : l.tail.getD i [] = l.getD (i + 1) [] := by
  cases l with
  | nil => rfl
  | cons a l => rw [List.tail_cons, List.getD_cons_succ]

section
variable {R : Type*} [CommRing R]

theorem value_composeMonomial (v : ℕ → R) : ∀ (s : List ℕ) (inner : List Sparse),
    value v (composeMonomial inner s) = monomialValue s (fun i => value v (inner.getD i []))
  | [], _ => by simp only [composeMonomial, value_one, monomialValue]
  | e :: s, inner => by
    simp only [composeMonomial, value_times, value_power, monomialValue]
    rw [value_composeMonomial v s inner.tail]
    simp only [getD_tail]

theorem value_compose (v : ℕ → R) (inner : List Sparse) : ∀ p : Sparse,
    value v (compose inner p) = value (fun i => value v (inner.getD i [])) p
  | [] => by simp only [compose, value]
  | (c, s) :: p => by
    simp only [compose, value, value_plus, value_scale, value_composeMonomial,
      value_compose v inner p]
end

section
variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NormedCommRing A] [NormedAlgebra 𝕜 A]

/-- `D` is the derivative of a monomial in the functions `u`; the list
has the value `c * w * D`, with `w` for the exponents that `wrap` adds. -/
theorem hasDerivAt_monomial (c : ℤ) (V : ℕ → A) {x : 𝕜} :
    ∀ (s : List ℕ) (wrap : List ℕ → List ℕ) (rules : List Sparse) (u : ℕ → 𝕜 → A) (w : A),
      (∀ i, HasDerivAt (u i) (value V (rules.getD i [])) x) →
      (∀ t, monomialValue (wrap t) V = w * monomialValue t (fun i => u i x)) →
      ∃ D, HasDerivAt (fun y => monomialValue s (fun i => u i y)) D x ∧
        value V (deriveMonomial c wrap rules s) = (c : A) * w * D
  | [], wrap, rules, u, w, _, _ => by
    refine ⟨0, ?_, ?_⟩
    · simp only [monomialValue]
      exact hasDerivAt_const x (1 : A)
    · simp only [deriveMonomial, value, mul_zero]
  | 0 :: s, wrap, rules, u, w, derivatives, wrapped => by
    obtain ⟨D, derivative, same⟩ := hasDerivAt_monomial c V s (fun t => wrap (0 :: t)) rules.tail
      (fun i => u (i + 1)) w
      (fun i => by
        rw [getD_tail]
        exact derivatives (i + 1))
      (fun t => by simp only [wrapped, monomialValue, pow_zero, one_mul])
    refine ⟨D, ?_, ?_⟩
    · simp only [monomialValue, pow_zero, one_mul]
      exact derivative
    · simp only [deriveMonomial]
      exact same
  | (e + 1) :: s, wrap, rules, u, w, derivatives, wrapped => by
    obtain ⟨D, derivative, same⟩ := hasDerivAt_monomial c V s (fun t => wrap ((e + 1) :: t))
      rules.tail (fun i => u (i + 1)) (w * u 0 x ^ (e + 1))
      (fun i => by
        rw [getD_tail]
        exact derivatives (i + 1))
      (fun t => by
        simp only [wrapped, monomialValue]
        ring)
    have first := (derivatives 0).fun_pow (e + 1)
    refine ⟨((e + 1 : ℕ) : A) * u 0 x ^ (e + 1 - 1) * value V (rules.getD 0 []) *
      monomialValue s (fun i => u (i + 1) x) + u 0 x ^ (e + 1) * D, ?_, ?_⟩
    · simp only [monomialValue]
      exact first.fun_mul derivative
    · simp only [deriveMonomial, value_plus, value_timesTerm, same, wrapped, monomialValue,
        Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Int.cast_mul, Int.cast_add,
        Int.cast_natCast, Int.cast_one]
      ring

/-- **The kernel's derivative is the derivative.** -/
theorem hasDerivAt_value {rules : List Sparse} {u : ℕ → 𝕜 → A} {x : 𝕜}
    (derivatives : ∀ i, HasDerivAt (u i) (value (fun j => u j x) (rules.getD i [])) x) :
    ∀ p : Sparse, HasDerivAt (fun y => value (fun i => u i y) p)
      (value (fun i => u i x) (derive rules p)) x
  | [] => by
    simp only [value, derive]
    exact hasDerivAt_const x (0 : A)
  | (c, s) :: p => by
    obtain ⟨D, derivative, same⟩ := hasDerivAt_monomial c (fun i => u i x) s (fun t => t) rules u 1
      derivatives (fun t => (one_mul _).symm)
    have sum := (derivative.const_mul (c : A)).fun_add (hasDerivAt_value derivatives p)
    have e : value (fun i => u i x) (derive rules ((c, s) :: p)) =
        (c : A) * D + value (fun i => u i x) (derive rules p) := by
      simp only [derive, value_plus, same, mul_one]
    rw [e]
    simp only [value]
    exact sum

/-- The derivatives of any order on an open set. -/
theorem iteratedDeriv_value {rules : List Sparse} {u : ℕ → 𝕜 → A} {S : Set 𝕜} (isOpen : IsOpen S)
    (derivatives : ∀ x ∈ S, ∀ i,
      HasDerivAt (u i) (value (fun j => u j x) (rules.getD i [])) x) (p : Sparse) :
    ∀ n : ℕ, ∀ x ∈ S, iteratedDeriv n (fun y => value (fun i => u i y) p) x =
      value (fun i => u i x) (deriveTimes rules n p)
  | 0, x, _ => by rw [iteratedDeriv_zero, deriveTimes]
  | n + 1, x, hx => by
    have near : iteratedDeriv n (fun y => value (fun i => u i y) p) =ᶠ[nhds x]
        fun y => value (fun i => u i y) (deriveTimes rules n p) :=
      Filter.eventually_of_mem (isOpen.mem_nhds hx)
        (iteratedDeriv_value isOpen derivatives p n)
    rw [iteratedDeriv_succ, near.deriv_eq, deriveTimes]
    exact (hasDerivAt_value (derivatives x hx) _).deriv
end
end Sparse
end Verin.Certificates
