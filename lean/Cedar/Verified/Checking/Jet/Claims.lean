module
public import Cedar.Verified.Checking.Jet.Unit
public import Cedar.Verified.Checking.Jet.Limit
import all Cedar.Verified.Checking.Gaussian

@[expose] public noncomputable section
open Filter Topology Asymptotics Aeneas Std Result
open cedar_checking.core.jet cedar_checking.core.gaussian
namespace Cedar.Verified.Checking.Jet
open Returned Identity Derivative
variable {α : Type} {s : Scale α} {a b c r : Sparse} {x y : Mono} {run : Poly.Exec} {k l : Usize}

variable {e d : Germ} {g : Gaussian} {j : ℤ}
  {D B : α → Prop} {f P : F α} {t : F α} {r : ℝ} {q : Filter α}

/-- End-to-end on the decoded source and coefficient sum. For complex
    displacement this is `Cedar.Rules.SeriesError`, and on a positive
    displacement `SeriesRight`, with exactly their norm convention. -/
theorem expansion_sound (ht : Tendsto t q (𝓝[≠] 0)) (hr : 0 < r) (a : ℂ)
    (ve : valid e) (vd : valid d)
    (src : Reads (chart ht hr a) j e D f) (sum : Reads (chart ht hr a) j d B P)
    (h : cedar_checking.core.jet.check e d k l run = ok (.Ok true)) :
    (∀ᶠ x in q, D x ∧ B x) ∧ (f - P) =O[q]
      (fun x => ‖t x‖ ^ (r * ((j+(k.val:ℤ):ℤ):ℝ)) * ‖Complex.log (t x)‖ ^ l.val) := by
  obtain ⟨re,rd,_⟩ := check_ok (chart ht hr a) ve vd h
  have read := (src re).and (sum rd)
  refine ⟨read.mono fun _ hx => ⟨hx.1.1,hx.2.1⟩,?_⟩
  have bound := (series_path_sound ht hr a j ve vd h).2.norm_right
  refine bound.congr' (read.mono fun x hx => ?_) (Eventually.of_forall fun x => ?_)
  · rw [Pi.sub_apply,Pi.sub_apply,hx.1.2,hx.2.2]
  · dsimp only; rw [norm_mul,norm_pow,← Complex.ofReal_intCast,← Complex.ofReal_mul,Complex.norm_cpow_real]

open cedar_checking.core.closed

/-- Approaches can be complex, one-sided real, or signed reciprocals at
    infinity. Decoding never requires a value at the excluded point. -/
theorem finite_limit_sound {env : Environment} {lits : Aeneas.Std.Slice cedar_arithmetic.rational.Rational}
    {answer : ClosedKind} (ve : valid e) (src : Reads s 0 e D f) (table : Table env lits) (va : Valid answer)
    (h : cedar_checking.core.jet.finite e answer lits run = ok (.Ok true)) :
    (∀ᶠ x in s.atPoint, D x) ∧ ∃ c, sourceDenotation env answer = some c ∧ Tendsto f s.atPoint (𝓝 c) := by
  obtain ⟨re,c,hc,lim⟩ := limit_sound s ve table va h
  exact ⟨(src re).mono fun _ hx => hx.1,c,hc,lim.congr' ((src re).mono fun x hx => by simpa [shifted] using hx.2.symm)⟩

/-- Both signed and unsigned poles imply escape in modulus. In the real
    signed case the second conclusion gives atTop or atBot itself. -/
theorem infinite_limit_sound {dir : Direction} (ve : valid e) (vg : Canonical g)
    (src : Reads s (-(k.val:ℤ)) e D f) (path : dir ≠ .Unsigned → positive s)
    (h : pole e k g dir run = ok (.Ok true)) :
    (∀ᶠ x in s.atPoint, D x) ∧ Tendsto f s.atPoint (Bornology.cobounded ℂ) ∧ target s.atPoint f dir := by
  obtain ⟨re,far,lim⟩ := limit_pole_sound s ve vg path h
  have eq : value s e / s.z ^ k.val =ᶠ[s.atPoint] f := by
    filter_upwards [src re] with x hx
    simp [hx.2,shifted,zpow_neg,div_eq_mul_inv,mul_comm]
  refine ⟨(src re).mono fun _ hx => hx.1,far.congr' eq,?_⟩
  cases dir
  · exact (show Tendsto _ _ atTop from lim).congr' (eq.fun_comp Complex.re)
  · exact (show Tendsto _ _ atBot from lim).congr' (eq.fun_comp Complex.re)
  · exact far.congr' eq
