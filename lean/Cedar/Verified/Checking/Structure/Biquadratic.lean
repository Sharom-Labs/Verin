module
public import Cedar.Verified.Checking.Structure.Quadratic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Polynomial.FieldDivision

@[expose] public noncomputable section
namespace Cedar.Verified.Checking.Structure
open Polynomial

private theorem quadratic_no_root {b c x : ℚ} (h : Irreducible (X^2 + C b * X + C c)) :
    x^2 + b*x + c ≠ 0 := by
  let q : ℚ[X] := X^2 + C b * X + C c
  have deg : q.natDegree = 2 := by simpa [q] using natDegree_quadratic (a := (1 : ℚ)) (b := b) (c := c) one_ne_zero
  have no := (irreducible_iff_roots_eq_zero_of_degree_le_three (p := q) (by omega) (by omega)).mp h
  intro z
  have member := (mem_roots h.ne_zero).mpr (show IsRoot q x by simpa [q,IsRoot] using z)
  change x ∈ q.roots at member
  rw [no] at member
  exact (Multiset.notMem_zero x) member

/-- For this monic even quartic, any rational factorization would produce
one of three quadratic equations with a rational root. This includes
the case with no irreducible reduction modulo any prime. -/
theorem biquadratic_sound (b : ℚ)
    (hmid : Irreducible (X^2 + C b * X + 1))
    (hpos : Irreducible (X^2 + C (b - 2)))
    (hneg : Irreducible (X^2 + C (b + 2))) : Irreducible (X^4 + C b * X^2 + 1) := by
  let p : ℚ[X] := X^4 + C b * X^2 + 1
  have lower : (C b * X^2 + 1).natDegree < 4 :=
    (natDegree_add_le _ _).trans_lt (by have := natDegree_C_mul_X_pow_le b 2; simp; omega)
  have ed : p = X^4 + (C b * X^2 + 1) := by simp [p,add_assoc]
  have pd : p.natDegree = 4 := by
    rw [ed, natDegree_add_eq_left_of_natDegree_lt (p := (X : ℚ[X])^4) (by rwa [natDegree_X_pow]),natDegree_X_pow]
  have mp : p.Monic := by
    rw [Monic.def,leadingCoeff,pd]
    simp only [p,coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_one,ite_false,ite_true,show (4 : ℕ) ≠ 2 by decide,show (4 : ℕ) ≠ 0 by decide,add_zero]
  change Irreducible p
  apply mp.irreducible_iff_natDegree'.mpr
  refine ⟨fun eq => by simp [eq] at pd, ?_⟩
  intro f g mf mg eq range
  rw [Finset.mem_Ioc,pd] at range
  have degrees : f.natDegree + g.natDegree = 4 := by rw [← mf.natDegree_mul mg,eq,pd]
  have no (x : ℚ) : ¬ IsRoot p x := by
    intro h
    apply quadratic_no_root (c := 1) (x := x^2) (by simpa using hmid)
    unfold IsRoot p at h
    simp only [eval_add,eval_mul,eval_pow,eval_X,eval_C,eval_one] at h
    linear_combination h
  have dg : g.natDegree = 1 ∨ g.natDegree = 2 := by omega
  rcases dg with dg|dg
  · obtain ⟨x, hx⟩ := exists_root_of_natDegree_eq_one dg
    exact no x (by rw [← eq]; simp [IsRoot,show g.eval x = 0 from hx])
  have df : f.natDegree = 2 := by omega
  let a := f.coeff 1
  let c := f.coeff 0
  let d := g.coeff 1
  let e := g.coeff 0
  have f2 : f.coeff 2 = 1 := df ▸ mf.coeff_natDegree
  have g2 : g.coeff 2 = 1 := dg ▸ mg.coeff_natDegree
  have zero := congrArg (fun q : ℚ[X] => q.coeff 0) eq
  have one := congrArg (fun q : ℚ[X] => q.coeff 1) eq
  have two := congrArg (fun q : ℚ[X] => q.coeff 2) eq
  have three := congrArg (fun q : ℚ[X] => q.nextCoeff) eq
  have hc : c*e = 1 := by simpa [p,c,e,mul_coeff_zero,coeff_add,coeff_X_pow,coeff_C_mul_X_pow] using zero
  have hl : c*d+a*e = 0 := by
    simpa [p,a,c,d,e,mul_coeff_one,coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_one] using one
  have hq : c+a*d+e = b := by
    change (f*g).coeff 2 = (X^4 + C b * X^2 + 1).coeff 2 at two
    rw [coeff_add,coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_one] at two
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at two
    simpa [a,c,d,e,Finset.sum_range_succ,f2,g2,add_comm,add_left_comm] using two
  have ht : a+d = 0 := by
    rw [mf.nextCoeff_mul mg] at three
    simpa [p,a,d,nextCoeff,df,dg,pd,coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_one] using three
  have key : a * (e-c) = 0 := by linear_combination hl - c*ht
  rcases mul_eq_zero.mp key with az|ce
  · apply quadratic_no_root (c := 1) (x := -c) (by simpa using hmid)
    rw [az,zero_mul,add_zero] at hq
    linear_combination -hc + c*hq
  have ee : e = c := sub_eq_zero.mp ce
  rw [ee] at hc hq
  have signs : c = 1 ∨ c = -1 := by
    have id : (c-1)*(c+1) = 0 := by linear_combination hc
    rcases mul_eq_zero.mp id with h|h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases signs with h|h
  · apply quadratic_no_root (b := 0) (c := b-2) (x := a) (by simpa using hpos)
    rw [h] at hq
    linear_combination a*ht - hq
  · apply quadratic_no_root (b := 0) (c := b+2) (x := a) (by simpa using hneg)
    rw [h] at hq
    linear_combination a*ht - hq

end Cedar.Verified.Checking.Structure
