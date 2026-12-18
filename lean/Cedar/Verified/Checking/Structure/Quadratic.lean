module
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Algebra.Order.Ring.Abs
public import Cedar.Verified.Poly.Returned
public import Cedar.Extracted.Checking.Gaussian
import all Cedar.Extracted.Checking.Gaussian
import all Aeneas.Std.Scalar.Ops.Mul
import all Aeneas.Std.Scalar.Ops.Sub
import all Aeneas.Std.Scalar.Ops.Add

@[expose] public noncomputable section
namespace Cedar.Verified.Checking.Structure
open Polynomial

theorem not_square_between {d k : ℤ} (lo : 0 ≤ k)
    (left : k*k < d) (right : d < (k+1)*(k+1)) : ¬ IsSquare d := by
  rintro ⟨x, rfl⟩
  have hx : 0 ≤ |x| := abs_nonneg _
  have e : |x| * |x| = x*x := by rw [← abs_mul, abs_of_nonneg (mul_self_nonneg x)]
  by_cases h : |x| ≤ k
  · have := mul_le_mul h h hx lo
    omega
  · have h' : k+1 ≤ |x| := by omega
    have := mul_le_mul h' h' (by omega) hx
    omega

/-- An integer discriminant is a rational square exactly when it is an
integer square. Thus either kind of nonsquare certificate rules out roots. -/
theorem irreducible_quadratic {a b c : ℤ} (ha : a ≠ 0)
    (nd : ¬ IsSquare (b*b - 4*a*c)) :
    Irreducible (C (a : ℚ) * X^2 + C (b : ℚ) * X + C (c : ℚ)) := by
  let g : ℚ[X] := C (a : ℚ) * X^2 + C (b : ℚ) * X + C (c : ℚ)
  have hd : g.natDegree = 2 := by
    exact natDegree_quadratic (by exact_mod_cast ha)
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (p := g) (by omega) (by omega)]
  apply Multiset.eq_zero_of_forall_notMem
  intro x h
  have hr := (mem_roots (ne_zero_of_natDegree_gt (by omega : 0 < g.natDegree))).mp h
  have hn (z : ℚ) : discrim (a : ℚ) (b : ℚ) (c : ℚ) ≠ z^2 := by
    intro hz
    apply nd
    apply Rat.isSquare_intCast_iff.mp
    refine ⟨z, ?_⟩
    push_cast
    simpa [discrim, pow_two] using hz
  exact quadratic_ne_zero_of_discrim_ne_sq hn x (by simpa [g, IsRoot, pow_two] using hr)

open Aeneas Std Result Returned

private theorem mul_i64 {x y z : I64} (h : (x * y : Result I64) = ok z) :
    z.val = x.val * y.val := by
  have hm := IScalar.mul_equiv x y
  have hh : IScalar.mul x y = ok z := h
  rw [hh] at hm
  exact hm.2.2.1

private theorem sub_i64 {x y z : I64} (h : (x - y : Result I64) = ok z) :
    z.val = x.val - y.val := by
  have hs := IScalar.sub_equiv x y
  rw [h] at hs
  exact hs.2.1

private theorem add_i64 {x y z : I64} (h : (x + y : Result I64) = ok z) :
    z.val = x.val + y.val := by
  have hs := IScalar.add_equiv x y
  rw [h] at hs
  exact hs.2.1

/-- Successful replay of the extracted discriminant checker proves
irreducibility, independent of how the square-root hint was obtained. -/
theorem quadratic_sound {a b c k : I64}
    (h : cedar_checking.core.irreducible.quadratic a b c k = ok true) :
    Irreducible (C (a.val : ℚ) * X^2 + C (b.val : ℚ) * X + C (c.val : ℚ)) := by
  unfold cedar_checking.core.irreducible.quadratic at h
  split at h
  · simp at h
  rename_i ha
  apply irreducible_quadratic (fun e => ha (IScalar.eq_of_val_eq e))
  iterate 6 (split at h; · simp at h)
  obtain ⟨bb,hbb,h⟩ := splitBind h
  obtain ⟨aa,haa,h⟩ := splitBind h
  obtain ⟨aac,haac,h⟩ := splitBind h
  obtain ⟨delta,hd,h⟩ := splitBind h
  have ed : delta.val = b.val*b.val - 4*a.val*c.val := by
    rw [sub_i64 hd,mul_i64 hbb,mul_i64 haac,mul_i64 haa]; rfl
  by_cases hn : delta < 0#i64
  · intro square
    rw [← ed] at square
    have ne : delta.val < 0 := by scalar_tac
    obtain ⟨x,hx⟩ := square
    have := mul_self_nonneg x
    omega
  simp only [hn,ite_false] at h
  split at h
  · simp at h
  rename_i nonneg
  split at h
  · simp at h
  obtain ⟨kk,hkk,h⟩ := splitBind h
  split at h
  · rename_i hl
    obtain ⟨k',hk',h⟩ := splitBind h
    obtain ⟨k'',hk'',h⟩ := splitBind h
    have hh : delta < k'' := by simpa using h
    rw [← ed]
    apply not_square_between (k := k.val) (by scalar_tac)
    · rw [← mul_i64 hkk]; scalar_tac
    · have e := add_i64 hk'
      change k'.val = k.val + 1 at e
      rw [← e,← mul_i64 hk'']; scalar_tac
  · simp at h

/-- A dense nonconstant linear polynomial is irreducible over ℚ. -/
theorem linear_sound {b a : ℚ} (ha : a ≠ 0) : Irreducible (C a * X + C b) := by
  apply irreducible_of_degree_eq_one
  exact degree_linear ha

end Cedar.Verified.Checking.Structure
