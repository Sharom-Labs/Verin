module
public import Cedar.Verified.Checking.Euler.Ratio

@[expose] public noncomputable section
open Aeneas Std Result cedar_checking.core.euler cedar_checking.core.identity
open cedar_checking.core.gaussian
namespace Cedar.Verified.Checking.Euler
open Poly (Exec)
open Returned Claim
variable {w : Usize} {run : Exec} {ρ : ℕ → ℂ} {d : Gaussian}

private theorem phase {x : Linear} {v : Ratio} (hd : denote d ≠ 0) (vd : Canonical d)
    (hx : legal x) (ρ : ℕ → ℂ) (h : linear w x d run = ok (.Ok v)) :
    Mode w (coords ρ (denote d)) v (affine ρ x) := by
  simpa [mul_div_cancel_left₀ _ hd] using linear_ok ρ (denote d) hx vd h

private theorem rotated {x : Linear} {v : Ratio} {g : Gaussian} (hd : denote d ≠ 0) (vd : Canonical d)
    (hx : legal x) (ρ : ℕ → ℂ) (hg : Gaussian.multiply d imag run = ok (.Ok g))
    (h : linear w x g run = ok (.Ok v)) : Mode w (coords ρ (denote d)) v (Complex.I * affine ρ x) := by
  obtain ⟨vg,eg⟩ := mulOk vd imag_ok run hg
  have m := linear_ok ρ (denote d) hx vg h
  rwa [eg,imag_v,mul_assoc,mul_div_cancel_left₀ _ hd] at m

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3000 in
theorem wave_ok {x : Linear} {k : Wave} {out : Output} (hd : denote d ≠ 0) (vd : Canonical d)
    (hx : legal x) (ρ : ℕ → ℂ) (h : wave w d k x run = ok (.Ok out)) :
    Reads w (coords ρ (denote d)) out (waveValue (affine ρ x) k) := by
  let env := coords ρ (denote d)
  cases k <;> simp only [wave,bind_ok,imag_mk,ite_true,Bool.false_eq_true,ite_false,
    core.result.Result.Insts.CoreOpsTry.branch,waveValue] at h ⊢
  all_goals
    first
    | (pair_return g,hg from h; pair_return v,hv from h; have m := rotated hd vd hx ρ hg hv)
    | (pair_return v,hv from h; have m := phase hd vd hx ρ hv)
  all_goals
    pair_return u,hu from h
    obtain ⟨vu,eu⟩ := mul_ok (env := env) m.vp m.vq hu
    have nz : evalPair w env u ≠ 0 := by rw [eu]; exact mul_ne_zero m.np m.nq
  case Exp =>
    apply fraction_ok m.vp m.vq vu nz h
    rw [Reading.present,ite_eq_left m.nq,m.eq]
  all_goals
    pair_return a,ha from h
    pair_return b,hb from h
    claim_return s,hs from h
    claim_return t,ht from h
    obtain ⟨i,hi,h⟩ := splitBind h
    claim_return j,hj from h
    obtain ⟨va,ea⟩ := mul_ok (env := env) m.vp m.vp ha
    obtain ⟨vb,eb⟩ := mul_ok (env := env) m.vq m.vq hb
    obtain ⟨vs,es⟩ := sum_ok (env := env) va vb hs
    obtain ⟨vt,et⟩ := diff_ok (env := env) va vb ht
    obtain ⟨vi,ei⟩ := constant_ok (env := env) (w := w) imag_ok hi
    obtain ⟨vj,ej⟩ := sum_ok (env := env) vu vu hj
    rw [imag_v] at ei
    rw [ea,eb] at es et
    rw [eu] at ej
  case Sin =>
    pair_return y,hy from h
    obtain ⟨vy,ey⟩ := mul_ok (env := env) vj vi hy
    apply fraction_ok vt vy vu nz h
    rw [et,ey,ej,ei]; exact sine m.np m.nq m.eq
  case Tan =>
    pair_return y,hy from h
    obtain ⟨vy,ey⟩ := mul_ok (env := env) vs vi hy
    apply fraction_ok vt vy vu nz h
    rw [et,ey,es,ei]; exact tangent m.np m.nq m.eq
  case Cos => apply fraction_ok vs vj vu nz h; rw [es,ej]; exact cosine m.np m.nq m.eq
  case Cosh => apply fraction_ok vs vj vu nz h; rw [es,ej]; exact hypCosine m.np m.nq m.eq
  case Sinh => apply fraction_ok vt vj vu nz h; rw [et,ej]; exact hypSine m.np m.nq m.eq
  case Tanh => apply fraction_ok vt vs vu nz h; rw [et,es]; exact hypTangent m.np m.nq m.eq
