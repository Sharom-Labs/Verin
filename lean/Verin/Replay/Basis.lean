module
public import Verin.Replay.Order
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Data.Rat.Denumerable
public import Mathlib.Data.Finsupp.MonomialOrder.DegLex
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
@[expose] public section
namespace Verin.Replay
open MvPolynomial MonomialOrder Verin.Theory.Groebner
variable {n : ℕ}
variable {m : MonomialOrder (Fin n)} {p g : (MvPolynomial (Fin n) ℚ)} {d e : (Fin n →₀ ℕ)} {a b : ℚ}

/-- A sparse term list with its leading data proved, not trusted. -/
structure Head (m : MonomialOrder (Fin n)) (p : (MvPolynomial (Fin n) ℚ)) (d : (Fin n →₀ ℕ)) (a : ℚ) : Prop where
  deg : m.degree p = d
  lc : m.leadingCoeff p = a
  ne : a ≠ 0

theorem Head.nz (h : Head m p d a) : p ≠ 0 :=
  m.leadingCoeff_ne_zero_iff.mp (h.lc ▸ h.ne : m.leadingCoeff p ≠ 0)

theorem single (m : MonomialOrder (Fin n)) (d : (Fin n →₀ ℕ)) {a : ℚ} (ha : a ≠ 0) :
    Head m (monomial d a) d a :=
  ⟨by rw [degree_monomial,ite_eq_right ha], leadingCoeff_monomial _, ha⟩

theorem cons (ha : a ≠ 0) (h : Head m p e b) (lt : m.toSyn e < m.toSyn d) :
    Head m (monomial d a + p) d a := by
  have f := single m d ha
  rw [← h.deg, ← f.deg] at lt
  exact ⟨(degree_add_of_lt lt).trans f.deg, (leadingCoeff_add_of_lt lt).trans f.lc, ha⟩

theorem lexLt (i : Fin n) (eq : ∀ j < i, e j = d j) (lt : e i < d i) :
    lex.toSyn e < lex.toSyn d := lex_lt_iff.mpr ⟨i,eq,lt⟩

def Avoid (d : (Fin n →₀ ℕ)) (p : (MvPolynomial (Fin n) ℚ)) := ∀ t ∈ p.support, ¬ d ≤ t

theorem avoidSingle (i : Fin n) (lt : e i < d i) : Avoid d (monomial e a) := by
  intro t ht
  obtain rfl := Finset.mem_singleton.mp (support_monomial_subset ht)
  exact fun le => lt.not_ge (le i)

theorem avoidAdd (l : Avoid d p) (r : Avoid d g) : Avoid d (p + g) := by
  intro t ht
  exact (Finset.mem_union.mp (support_add ht)).elim (l t) (r t)

variable {G : Finset (MvPolynomial (Fin n) ℚ)}
/-- Combining singleton sums also works for repeated input polynomials. -/
def Combo (G : Finset (MvPolynomial (Fin n) ℚ)) (p : (MvPolynomial (Fin n) ℚ)) := ∃ q : (MvPolynomial (Fin n) ℚ) → (MvPolynomial (Fin n) ℚ), p = ∑ f ∈ G, q f * f

theorem oneTerm (q : (MvPolynomial (Fin n) ℚ)) (h : g ∈ G) : Combo G (q*g) := by
  classical
  refine ⟨fun f => if f = g then q else 0, ?_⟩
  simp [ite_mul, Finset.sum_ite_eq', h]

theorem plus (l : Combo G p) (r : Combo G g) : Combo G (p+g) := by
  obtain ⟨u,hu⟩ := l
  obtain ⟨v,hv⟩ := r
  exact ⟨fun f => u f + v f, by simp only [add_mul,Finset.sum_add_distrib,← hu,← hv]⟩

theorem step {r : (MvPolynomial (Fin n) ℚ)} {s : (Fin n →₀ ℕ)} (hp : Head m p d a) (hg : Head m g e b)
    (mem : g ∈ G) (div : e ≤ d) (shift : d - e = s)
    (back : p - C a * (monomial s b⁻¹ * g) = r) (next : ReducesToZero m G r) :
    ReducesToZero m G p := by
  apply ReducesToZero.cancel p g hp.nz mem
  · rwa [hg.deg,hp.deg]
  · rwa [liftTo,hp.deg,hp.lc,hg.deg,hg.lc,shift,back]

theorem pair {s t : (Fin n →₀ ℕ)} (hp : Head m p d a) (hg : Head m g e b)
    (l : (d ⊔ e) - d = s) (r : (d ⊔ e) - e = t) :
    Theory.Groebner.sPolynomial m p g = monomial s a⁻¹ * p - monomial t b⁻¹ * g := by
  rw [Theory.Groebner.sPolynomial,hp.deg,hg.deg,hp.lc,hg.lc,l,r]
/-- Multivariate cofactors need not admit a Bézout identity. A common
factor has a head dividing both heads, so disjoint heads suffice. -/
theorem relativelyPrime (hp : Head m p d a) (hg : Head m g e b)
    (disjoint : ∀ i, d i = 0 ∨ e i = 0) : IsRelPrime p g := by
  intro h hd he
  obtain ⟨u,rfl⟩ := hd
  obtain ⟨v,rfl⟩ := he
  have ⟨nh,nu⟩ := mul_ne_zero_iff.mp hp.nz
  have nv := (mul_ne_zero_iff.mp hg.nz).2
  have z : m.degree h = 0 := by
    ext i
    specialize disjoint i
    rw [← hp.deg,← hg.deg,degree_mul nh nu,degree_mul nh nv] at disjoint
    simp only [Finsupp.add_apply,Finsupp.zero_apply] at *
    omega
  have unit := (isUnit_iff_ne_zero.mpr (m.leadingCoeff_ne_zero_iff.mpr nh)).map
    (C : ℚ →+* MvPolynomial (Fin n) ℚ)
  rwa [← degree_eq_zero_iff.mp z] at unit

theorem greatest (h : IsRelPrime p g) (t : MvPolynomial (Fin n) ℚ) :
    ∀ k, k ∣ t*p → k ∣ t*g → k ∣ t := by
  intro k a b
  obtain ⟨u,v,⟨w,rfl⟩,dv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul a
  by_cases z : u = 0
  · simp [z]
  rw [mul_assoc,mul_dvd_mul_iff_left z] at b
  exact mul_dvd_mul_left u ((h.of_dvd_left dv).dvd_of_dvd_mul_right b)

/-- The first list entry whose leading monomial divides the term. Unlike a
    `Finset` reduction this remembers the order of the user's divisors. -/
inductive FirstDivisor (m : MonomialOrder (Fin n)) (d : Fin n →₀ ℕ) :
    List (MvPolynomial (Fin n) ℚ) → MvPolynomial (Fin n) ℚ → Prop
  | here {g gs} : m.degree g ≤ d → FirstDivisor m d (g :: gs) g
  | skip {h g gs} : ¬ m.degree h ≤ d → FirstDivisor m d gs g → FirstDivisor m d (h :: gs) g

/-- Ordered division over the rational field, tracking the returned remainder
    only. The leading term must either cancel using the first divisor or be
    copied to the remainder when no divisor can cancel it. -/
inductive OrderedRemainder (m : MonomialOrder (Fin n)) (gs : List (MvPolynomial (Fin n) ℚ)) :
    MvPolynomial (Fin n) ℚ → MvPolynomial (Fin n) ℚ → Prop
  | done : OrderedRemainder m gs 0 0
  | cancel {p g next r d e s a b} : Head m p d a → Head m g e b →
      FirstDivisor m d gs g → d - e = s →
      p - monomial s (a / b) * g = next →
      OrderedRemainder m gs next r → OrderedRemainder m gs p r
  | move {p next r out d a} : Head m p d a →
      (∀ g ∈ gs, ¬ m.degree g ≤ d) → p - monomial d a = next →
      r + monomial d a = out →
      OrderedRemainder m gs next r → OrderedRemainder m gs p out
end Verin.Replay
