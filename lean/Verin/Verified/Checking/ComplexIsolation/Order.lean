module
public import Verin.Verified.Checking.ComplexIsolation.Complete

@[expose] public noncomputable section
namespace Verin.Verified.Checking.ComplexIsolation
open Aeneas Std Result Polynomial Isolation
open scoped ComplexConjugate

/-- Reals first, then by real part, magnitude of imaginary part, and
finally the imaginary part (negative member of a conjugate pair first). -/
def Before (x y : ℂ) : Prop :=
  (x.im = 0 ∧ y.im ≠ 0) ∨
  ((x.im = 0 ↔ y.im = 0) ∧
    (x.re < y.re ∨ x.re = y.re ∧ (|x.im| < |y.im| ∨ |x.im| = |y.im| ∧ x.im < y.im)))

theorem before_irrefl (x : ℂ) : ¬ Before x x := by simp [Before]

theorem before_trans {x y z : ℂ} : Before x y → Before y z → Before x z := by
  unfold Before
  grind

instance : IsTrans ℂ Before := ⟨fun _ _ _ => before_trans⟩

theorem real_first {x y : ℂ} (hx : x.im = 0) (hy : y.im ≠ 0) : Before x y := .inl ⟨hx,hy⟩

theorem compare_real_parts {x y : ℂ} (kind : x.im = 0 ↔ y.im = 0) (h : x.re < y.re) :
    Before x y := .inr ⟨kind,.inl h⟩

theorem compare_rectangles {a b : verin_checking.core.isolation.complex.Rectangle} {x y : ℂ}
    (hx : x ∈ Interior a) (hy : y ∈ Interior b) (kind : x.im ≠ 0 ∧ y.im ≠ 0)
    (side : val a.re.hi ≤ val b.re.lo) : Before x y :=
  compare_real_parts (by simp [kind.1,kind.2]) (hx.1.2.trans (side.trans_lt hy.1.1))

theorem compare_magnitudes {x y : ℂ} (kind : x.im ≠ 0 ∧ y.im ≠ 0)
    (eq : x.re = y.re) (lt : |x.im| < |y.im|) : Before x y :=
  .inr ⟨by simp [kind.1,kind.2],.inr ⟨eq,.inl lt⟩⟩

theorem compare_conjugate {x : ℂ} (hx : x.im < 0) : Before x (conj x) := by
  right
  refine ⟨?_,Or.inr ⟨?_,Or.inr ⟨?_,?_⟩⟩⟩
  · simp
  · simp
  · simp
  · simp; linarith

/-- The factor has real coefficients. If the second region mirrors the
first, existence in the second comes from the checked first root. -/
theorem mirror_root {p : ℝ[X]} {x : ℂ} (h : (p.map Complex.ofRealHom).IsRoot x) :
    (p.map Complex.ofRealHom).IsRoot (conj x) := by
  have realCoeffs : (p.map Complex.ofRealHom).map (starRingEnd ℂ) = p.map Complex.ofRealHom := by
    rw [Polynomial.map_map]
    congr 1
    ext y
    simp
  have eq := Polynomial.eval_map (p := p.map Complex.ofRealHom) (x := conj x) (f := starRingEnd ℂ)
  rw [realCoeffs] at eq
  change (p.map Complex.ofRealHom).eval (conj x) = _ at eq
  rw [IsRoot.def,eq,Polynomial.eval₂_at_apply]
  simpa [IsRoot] using congrArg (starRingEnd ℂ) h

theorem mirror_inside {a b : verin_checking.core.isolation.complex.Rectangle}
    (re : val a.re.lo = val b.re.lo ∧ val a.re.hi = val b.re.hi)
    (im : val a.im.lo = -val b.im.hi ∧ val a.im.hi = -val b.im.lo)
    {x : ℂ} (h : x ∈ Interior a) : conj x ∈ Interior b := by
  rcases h with ⟨⟨l,r⟩,d,u⟩
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · simpa [← re.1] using l
  · simpa [← re.2] using r
  · rw [Complex.conj_im]; linarith [u,im.2]
  · rw [Complex.conj_im]; linarith [d,im.1]

/-- Once the closed original rectangle is a singleton, the mirror test
identifies the next indexed root without using a numerical comparison. -/
theorem mirror_before {p : ℝ[X]} {a b : verin_checking.core.isolation.complex.Rectangle}
    {x y : ℂ} (negative : x.im < 0)
    (re : val a.re.lo = val b.re.lo ∧ val a.re.hi = val b.re.hi)
    (im : val a.im.lo = -val b.im.hi ∧ val a.im.hi = -val b.im.lo)
    (inside : x ∈ Interior a) (root : (p.map Complex.ofRealHom).IsRoot x)
    (found : y ∈ Region b ∧ (p.map Complex.ofRealHom).IsRoot y)
    (one : ∃! z, z ∈ Region b ∧ (p.map Complex.ofRealHom).IsRoot z) : Before x y := by
  rw [one.unique found ⟨interior_subset b (mirror_inside re im inside),mirror_root root⟩]
  exact compare_conjugate negative

end Verin.Verified.Checking.ComplexIsolation
