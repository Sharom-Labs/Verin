module
public import Mathlib.Analysis.Polynomial.CauchyBound
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
public import Mathlib.Tactic.Linarith
@[expose] public section
open Polynomial
namespace Cedar.Theory
noncomputable abbrev liftZ (p : ℤ[X]) := p.map (Int.castRingHom ℂ)

def Far (p : ℤ[X]) (x : ℤ) := 2 * ((liftZ p).cauchyBound : ℝ) ≤ x

theorem distances {s : Multiset ℂ} {x : ℤ} (hx : 2 ≤ (x:ℝ)) (ne : s ≠ 0)
    (h : ∀ z ∈ s, 2 * ‖z‖ < (x:ℝ)) :
    (x:ℝ)/2 < ‖(s.map (fun z => (x:ℂ)-z)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => contradiction
  | @cons a s ih =>
    have ha := h a (by simp)
    have d := norm_sub_norm_le (x:ℂ) a
    rw [Complex.norm_intCast,abs_of_pos (by linarith)] at d
    rw [Multiset.map_cons,Multiset.prod_cons,norm_mul]
    apply lt_of_lt_of_le (show (x:ℝ)/2 < ‖(x:ℂ)-a‖ by linarith)
    apply le_mul_of_one_le_right (norm_nonneg _)
    by_cases z : s = 0
    · simp [z]
    exact le_trans (by linarith : (1:ℝ) ≤ x/2) (ih z (fun b hb => h b (by simp [hb]))).le

theorem large_factor {p q : ℤ[X]} {x : ℤ} (hp : p ≠ 0) (far : Far p x) (dv : q ∣ p)
    (pos : q.natDegree ≠ 0) : (x:ℝ)/2 < |((q.eval x:ℤ):ℝ)| := by
  have inj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have nz : liftZ p ≠ 0 := by intro e; exact hp ((Polynomial.map_injective _ inj) (e.trans (by simp)))
  have nq := ne_zero_of_dvd_ne_zero hp dv
  have sp := IsAlgClosed.splits (liftZ q)
  have ne : (liftZ q).roots ≠ 0 := by
    intro e; apply pos; rw [← natDegree_map_eq_of_injective inj,sp.natDegree_eq_card_roots,e]; rfl
  unfold Far at far
  have hx : (1:ℝ) ≤ (liftZ p).cauchyBound := by exact_mod_cast one_le_cauchyBound (liftZ p)
  have ds := distances (by linarith : 2 ≤ (x:ℝ)) ne (by
    intro z hz
    have r := isRoot_of_mem_roots hz
    have rp : (liftZ p).IsRoot z := r.dvd (Polynomial.map_dvd (Int.castRingHom ℂ) dv)
    have b : ‖z‖ < ((liftZ p).cauchyBound:ℝ) := rp.norm_lt_cauchyBound nz
    linarith)
  have l : 1 ≤ ‖(liftZ q).leadingCoeff‖ := by
    rw [leadingCoeff_map_of_injective inj]; simp only [Int.coe_castRingHom,Complex.norm_intCast]
    have := leadingCoeff_ne_zero.mpr nq
    exact_mod_cast (show 1 ≤ |q.leadingCoeff| by rw [← Int.natCast_natAbs]; omega)
  have e := eval_map_apply (p := q) (Int.castRingHom ℂ) x
  rw [sp.eval_eq_prod_roots] at e
  have u := congrArg norm e
  simp only [Int.coe_castRingHom,norm_mul,Complex.norm_intCast] at u
  rw [← u]; exact ds.trans_le (le_mul_of_one_le_left (norm_nonneg _) l)

theorem small_factor {p q : ℤ[X]} {x c : ℤ} (hp : p ≠ 0) (far : Far p x) (dv : q ∣ p)
    (hc : c ≠ 0) (h : q.eval x ∣ c) (size : 2*|c| ≤ x) : q = C (q.eval x) := by
  have eq : q.natDegree = 0 := by
    by_contra ne
    have b := large_factor hp far dv ne
    have le := Int.le_of_dvd (abs_pos.mpr hc) (by simpa using h : |q.eval x| ∣ |c|)
    have a : 2 * |((q.eval x:ℤ):ℝ)| ≤ (x:ℝ) := by exact_mod_cast (show 2*|q.eval x| ≤ x by linarith)
    linarith
  have e := eq_C_of_natDegree_eq_zero eq

  rw [e,eval_C]

/-- A height bound may include the other monomials as well. -/
theorem far_of_height {p : ℤ[X]} {x : ℤ} {H : ℝ} (h : ∀ i, |((p.coeff i : ℤ):ℝ)| ≤ H)
    (hx : 2 * (H / |(p.leadingCoeff:ℝ)| + 1) ≤ x) : Far p x := by
  have inj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have cap : (Finset.range (liftZ p).natDegree).sup (fun i => ‖(liftZ p).coeff i‖₊) ≤
      Real.toNNReal H := by
    apply Finset.sup_le; intro i _
    rw [← NNReal.coe_le_coe,coe_nnNorm,coeff_map,Int.coe_castRingHom,Complex.norm_intCast]
    exact (h i).trans (Real.le_coe_toNNReal H)
  have hz := (abs_nonneg _).trans (h 0)
  unfold Far cauchyBound
  apply le_trans _ hx
  simp only [NNReal.coe_add,NNReal.coe_one,NNReal.coe_div,coe_nnNorm,leadingCoeff_map_of_injective inj,
    Int.coe_castRingHom,Complex.norm_intCast]
  gcongr
  exact (NNReal.coe_le_coe.mpr cap).trans (Real.coe_toNNReal H hz).le
end Cedar.Theory
