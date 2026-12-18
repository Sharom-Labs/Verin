module
public import Verin.Verified.Checking.Jet.Path
import all Verin.Verified.Checking.Gaussian

@[expose] public noncomputable section
open Filter Topology Asymptotics Aeneas Std Result
open verin_checking.core.jet verin_checking.core.gaussian
namespace Verin.Verified.Checking.Jet
open Returned Identity Derivative
variable {α : Type} {s : Scale α} {a b c r : Sparse} {x y : Mono} {run : Poly.Exec} {k l : Usize}

variable {e : Germ} {g : Gaussian} {p : ℕ} {f : F α} {c : ℂ}

theorem leading (s : Scale α) (ve : valid e) (vg : Canonical g)
    (h : verin_checking.core.jet.check e (.Leaf (scalar g)) 1#usize 0#usize run = ok (.Ok true)) :
    regular s e ∧ Tendsto (value s e) s.atPoint (𝓝 (denote g)) := by
  obtain ⟨re,_,ho⟩ := check_ok (d := .Leaf (scalar g)) s ve vg h
  rw [value,term_scalar] at ho
  have lim := Tail.vanish (s := s) (f := value s e - fun _ => denote g) ⟨0,ho⟩
  exact ⟨re,tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_zero_iff_norm_tendsto_zero.mp lim)⟩

theorem escape (hp : p ≠ 0) (hc : c ≠ 0) (hf : Tendsto f s.atPoint (𝓝 c)) :
    Tendsto (f / s.z ^ p) s.atPoint (Bornology.cobounded ℂ) := by
  have t : Tendsto (fun x => ‖s.z x‖^p) s.atPoint (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa [zero_pow hp] using s.small.norm.pow p,?_⟩
    exact s.punctured.mono fun x hx => pow_pos (norm_pos_iff.mpr hx) _
  rw [← tendsto_norm_atTop_iff_cobounded]
  simpa only [Pi.div_apply,Pi.pow_apply,norm_mul,norm_inv,norm_pow,div_eq_mul_inv,Function.comp_def] using!
    Tendsto.pos_mul_atTop (norm_pos_iff.mpr hc) hf.norm (tendsto_inv_nhdsGT_zero.comp t)

/-- Oriented real paths have a positive local coordinate: a-x on the
    left, x-a on the right, and ±1/x for the two ends of the line. -/
def positive (s : Scale α) := ∀ᶠ x in s.atPoint, (s.z x).im = 0 ∧ 0 < (s.z x).re

theorem signed (hp : p ≠ 0) (path : positive s) (hf : Tendsto f s.atPoint (𝓝 c)) :
    (0 < c.re → Tendsto (Complex.re ∘ (f / s.z ^ p)) s.atPoint atTop) ∧
    (c.re < 0 → Tendsto (Complex.re ∘ (f / s.z ^ p)) s.atPoint atBot) := by
  have t : Tendsto (fun x => (s.z x).re^p) s.atPoint (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,path.mono fun x hx => pow_pos hx.2 _⟩
    simpa [zero_pow hp,Function.comp_def] using ((Complex.continuous_re.tendsto _).comp s.small).pow p
  have eq : (fun x => (f x).re * ((s.z x).re ^ p)⁻¹) =ᶠ[s.atPoint] Complex.re ∘ (f / s.z ^ p) := by
    filter_upwards [path] with x hx
    have e : s.z x = (↑(s.z x).re : ℂ) := by apply Complex.ext <;> simp [hx.1]
    simp only [Function.comp_apply,Pi.div_apply,Pi.pow_apply]
    conv_rhs => rw [e,← Complex.ofReal_pow,Complex.div_ofReal_re,div_eq_mul_inv]
  have u := (Complex.continuous_re.tendsto _).comp hf
  have v := tendsto_inv_nhdsGT_zero.comp t
  exact ⟨fun h => (Tendsto.pos_mul_atTop h u v).congr' eq,fun h => (Tendsto.neg_mul_atTop h u v).congr' eq⟩
