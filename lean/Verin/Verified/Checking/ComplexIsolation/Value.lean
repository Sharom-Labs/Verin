module
public import Verin.Verified.Checking.ComplexIsolation.Layout
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public noncomputable section
open Aeneas Std Result Polynomial
open verin_checking.core.solutions verin_checking.core.closed
open verin_checking.core.isolation.complex
namespace Verin.Verified.Checking.ComplexIsolation
open Isolation Returned Claim
variable {env : Environment} {run : Poly.Exec} {lits : LitTable}

/-- The box-arithmetic step for complex products uses only the four
checked real interval products, with the appropriate signs. -/
theorem mul_bounds {a b c : Rectangle} {ac bd ad bc negbd : Box} {z w : ℂ}
    (na : NormalRectangle a) (nb : NormalRectangle b) (nc : NormalRectangle c)
    (nac : NormalBox ac) (nbd : NormalBox bd) (nad : NormalBox ad) (nbc : NormalBox bc)
    (nn : NormalBox negbd) (neg : val negbd.lo = -val bd.hi ∧ val negbd.hi = -val bd.lo)
    (P : verin_checking.core.isolation.product a.re b.re ac run = ok (.Ok true))
    (Q : verin_checking.core.isolation.product a.im b.im bd run = ok (.Ok true))
    (R : verin_checking.core.isolation.product a.re b.im ad run = ok (.Ok true))
    (S : verin_checking.core.isolation.product a.im b.re bc run = ok (.Ok true))
    (re : verin_checking.core.isolation.sum ac negbd c.re run = ok (.Ok true))
    (im : verin_checking.core.isolation.sum ad bc c.im run = ok (.Ok true))
    (hz : z ∈ Region a) (hw : w ∈ Region b) : z*w ∈ Region c := by
  have negIn : In negbd (-(z.im*w.im)) := by
    have bounds := product_sound na.2 nb.2 nbd Q hz.2 hw.2
    exact ⟨neg.1 ▸ neg_le_neg bounds.2, neg.2 ▸ neg_le_neg bounds.1⟩
  exact ⟨by simpa [Complex.mul_re,sub_eq_add_neg] using
    sum_sound nac nn nc.1 re (product_sound na.1 nb.1 nac P hz.1 hw.1) negIn,
    by
      simpa [Complex.mul_im] using (sum_sound nad nbc nc.2 im
        (product_sound na.1 nb.2 nad R hz.1 hw.2) (product_sound na.2 nb.1 nbc S hz.2 hw.1))⟩

/-- These two branches cover principal square roots on the real axis.
The signs matter: an annihilating equation for the magnitude alone cannot
identify a nonreal conjugate. -/
theorem real_axis_square_root (x : ℝ) :
    let z := (x : ℂ) ^ (2⁻¹ : ℂ)
    z.re = Real.sqrt x ∧ z.im = Real.sqrt (-x) := by
  dsimp only
  rw [Complex.cpow_inv_two_re,Complex.cpow_inv_two_im_eq_sqrt (by simp)]
  simp only [Complex.norm_real,Real.norm_eq_abs,Complex.ofReal_re]
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h, show (x+x)/2 = x by ring, sub_self, zero_div,
      Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr h)]
    exact ⟨rfl,rfl⟩
  · rw [abs_of_nonpos h, show (-x+x)/2 = 0 by ring, show (-x-x)/2 = -x by ring,
      Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos h]
    exact ⟨rfl,rfl⟩

private theorem sqrt_half : √(1/2 : ℝ) = √(2 : ℝ)/2 := by
  rw [Real.sqrt_div (by positivity : (0 : ℝ) ≤ 1), Real.sqrt_one]
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have pos := Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)
  field_simp
  nlinarith

/-- The only non-square-root powers used by the coordinate adapter are
the two fourth roots of −1 in the upper half-plane. -/
theorem quarter_roots :
    ((-1 : ℂ) ^ (1/4 : ℂ)).re = √(1/2 : ℝ) ∧
    ((-1 : ℂ) ^ (1/4 : ℂ)).im = √(1/2 : ℝ) ∧
    ((-1 : ℂ) ^ (3/4 : ℂ)).re = -√(1/2 : ℝ) ∧
    ((-1 : ℂ) ^ (3/4 : ℂ)).im = √(1/2 : ℝ) := by
  have exp (r : ℝ) : (-1 : ℂ) ^ (r : ℂ) = Complex.exp (((Real.pi * r : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num),Complex.log_neg_one,Complex.ofReal_mul]
    ring_nf
  have one : (1/4 : ℂ) = ((1/4 : ℝ) : ℂ) := by push_cast; rfl
  have three : (3/4 : ℂ) = ((3/4 : ℝ) : ℂ) := by push_cast; rfl
  rw [one,three,exp,exp]
  simp only [Complex.exp_re,Complex.exp_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,sub_zero,add_zero,Real.exp_zero,one_mul]
  have e : Real.pi * (1/4) = Real.pi / 4 := by ring
  have f : Real.pi * (3/4) = Real.pi - Real.pi / 4 := by ring
  rw [e,f,Real.cos_sub,Real.sin_sub,sqrt_half]
  simp [Real.cos_pi_div_four,Real.sin_pi_div_four]

/-- A quotient generator from a complex indexed node is justified by
its checked covering list. This is independent of irreducibility. -/
theorem indexed_generator {p : Coeffs} {cells : List Cell} {c : Cell}
    {g : ClosedKind} (cover : Cover (Solutions.polynomial env p) cells) (hc : c ∈ cells)
    (decode : source env g = .number ((Solutions.polynomial env p).eval (picked (Solutions.polynomial env p) c))) :
    source env g = .number 0 := by
  rw [decode,(picked_spec cover hc).2]

end Verin.Verified.Checking.ComplexIsolation
