module
public import Cedar.Verified.Exp.Series
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer cedar_elementary_functions.enclosure
namespace Cedar.Verified.Exp
open Enclosure

open Real

theorem half_bounds {t : ℝ} (ht : |t| ≤ 1/2) : 1/2 ≤ exp t ∧ exp t ≤ 2 := by
  have h := abs_exp_sub_one_le (ht.trans (by norm_num)); have a := ht; rw [abs_le] at ht h
  constructor <;> linarith [add_one_le_exp t]

theorem scaled_half {t : ℝ} (ht : |t| ≤ 1/2) (n : Nat) : |t/2^n| ≤ 1/2 := by
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<2^n)]
  exact (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))).trans ht

def Rel (w : Nat) (x : ℝ) (a e : Nat) := |(a:ℝ)-2^w*x| ≤ e*x

theorem relative_step {w a b e f : Nat} {x : ℝ} (h : Rel w x a e) (hx : 0 < x)
    (lo : 1/2 ≤ x*x) (eb : b = a*a/2^w) (bound : e*e ≤ 2^w) (ef : f = 2*e+3) : Rel w (x*x) b f := by
  have W : (0:ℝ) < 2^w := by positivity
  have sq : (e:ℝ)*e ≤ 2^w := by exact_mod_cast bound
  have pos : 0 < (2:Nat)^w := Nat.two_pow_pos _
  unfold Rel at *; rw [eb,ef]; push_cast
  have fl := floor_error (a*a) (2^w) pos; push_cast at fl
  apply (abs_sub_le _ _ _).trans
  apply (add_le_add fl le_rfl).trans
  have up : |(a:ℝ)+2^w*x| ≤ ((e:ℝ)+2*2^w)*x := by
    rw [abs_of_nonneg (by positivity)]; linarith [(abs_le.mp h).2]
  have product := mul_le_mul h up (abs_nonneg _) (by positivity)
  rw [← abs_mul] at product
  rw [show (a:ℝ)*a/2^w-2^w*(x*x) = (a-2^w*x)*(a+2^w*x)/2^w by field_simp; ring,
      abs_div,abs_of_pos W]
  rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ W]
  nlinarith only [product,mul_le_mul_of_nonneg_right sq (show 0 ≤ x*x by positivity),
    mul_le_mul_of_nonneg_right lo W.le]

theorem within (n : U128) (w : U64) : exponential.within_unit n w ⦃ b => b = true → n.val ≤ 2^w.val ⦄ := by
  unfold exponential.within_unit; split
  · have l : 128 ≤ w.val := by scalar_tac
    exact (spec_ok _).mpr (fun _ => (show n.val ≤ 2^128 by scalar_tac).trans (Nat.pow_le_pow_right (by decide) l))
  have l : w.val < 128 := by scalar_tac
  step as ⟨i,hi⟩
  have fit := Nat.pow_lt_pow_right (by decide : 1 < 2) l
  have eq : i.val = 2^w.val := by rw [hi,Nat.shiftLeft_eq,one_mul,Nat.mod_eq_of_lt]; scalar_tac
  simp; intro; scalar_tac

theorem next_error (e w : U64) : exponential.next_error e w
    ⦃ success (fun f => e.val*e.val ≤ 2^w.val ∧ f.val = 2*e.val+3) ⦄ := by
  unfold exponential.next_error
  have sq := Nat.mul_le_mul (show e.val ≤ 2^64-1 by scalar_tac) (show e.val ≤ 2^64-1 by scalar_tac)
  step as ⟨i,hi⟩; step as ⟨j,hj⟩; step as ⟨k,hk⟩
  apply spec_bind (within k w); intro b hb; cases b
  · simp
  have l := hb rfl
  have eq : k.val = e.val * e.val := by scalar_tac
  rw [eq] at l
  simp only [ite_true,core.num.U64.MAX]
  have : U64.rMax = 2^64-1 := by rfl
  step as ⟨u,hu⟩
  step as ⟨v,hv⟩; split
  · simp
  step as ⟨a,ha⟩; step as ⟨f,hf⟩; simp [l]; scalar_tac
end Cedar.Verified.Exp
