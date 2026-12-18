module
public import Mathlib.Analysis.Polynomial.MahlerMeasure

/-! Bound the actual recombination candidate, not just a monic rational
factor. If `f = g * h`, the integer polynomial congruent to the lifted
monic subset times `lc(f)` is `lc(h) • g`. -/
@[expose] public noncomputable section
namespace Cedar.Verified.Checking.Structure
open Polynomial

def coefficientL1 (f : ℤ[X]) : ℕ := f.sum fun _ a => a.natAbs

/-- This is the bound used by the recombination search, including the
leading coefficient required for nonmonic integer inputs. -/
theorem mignotte_scaled_factor (g h : ℤ[X]) (i : ℕ) :
    ((C h.leadingCoeff * g).coeff i).natAbs ≤ 2^g.natDegree * coefficientL1 (g*h) := by
  let φ := Int.castRingHom ℂ
  have inj : Function.Injective φ := Int.cast_injective
  let G := g.map φ
  let H := h.map φ
  have factor := G.norm_coeff_le_choose_mul_mahlerMeasure i
  have top := H.leadingCoeff_le_mahlerMeasure
  have hd : G.natDegree = g.natDegree := natDegree_map_eq_of_injective inj _
  have choose_bound : ((G.natDegree.choose i : ℕ) : ℝ) ≤ (2 : ℝ)^g.natDegree := by
    rw [hd]; exact_mod_cast Nat.choose_le_two_pow _ _
  have e : ∑ j ∈ (G*H).support, ‖(G*H).coeff j‖ = (coefficientL1 (g*h) : ℝ) := by
    have eq : G * H = (g*h).map φ := (Polynomial.map_mul φ).symm
    rw [eq, support_map_of_injective _ inj]
    unfold coefficientL1 Polynomial.sum
    push_cast
    apply Finset.sum_congr rfl
    intro j hj
    rw [coeff_map]
    simp [φ, Complex.norm_intCast]
  have l1 : (G*H).mahlerMeasure ≤ (coefficientL1 (g*h) : ℝ) :=
    (mahlerMeasure_le_sum_norm_coeff _).trans e.le
  have target : (↑(((C h.leadingCoeff * g).coeff i).natAbs) : ℝ) = ‖H.leadingCoeff‖ * ‖G.coeff i‖ := by
    rw [coeff_C_mul, Int.natAbs_mul, Nat.cast_mul]
    simp [G,H,φ,leadingCoeff_map_of_injective inj,coeff_map,Complex.norm_intCast]
  suffices e : (↑(((C h.leadingCoeff * g).coeff i).natAbs) : ℝ) ≤
      2^g.natDegree * (coefficientL1 (g*h) : ℝ) by exact_mod_cast e
  rw [target]
  calc ‖H.leadingCoeff‖ * ‖G.coeff i‖ ≤ H.mahlerMeasure * (G.natDegree.choose i * G.mahlerMeasure) :=
         mul_le_mul top factor (norm_nonneg _) H.mahlerMeasure_nonneg
    _ = G.natDegree.choose i * (G*H).mahlerMeasure := by rw [mahlerMeasure_mul]; ring
    _ ≤ 2^g.natDegree * (coefficientL1 (g*h) : ℝ) :=
         mul_le_mul choose_bound l1 (G*H).mahlerMeasure_nonneg (by positivity)

end Cedar.Verified.Checking.Structure
