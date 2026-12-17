module
public import Cedar.Verified.Trig.Inclusion
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer cedar_elementary_functions.enclosure
namespace Cedar.Verified.Trig
open Enclosure Exp Real

/-- Actual successful extraction at the origin, with no assumptions on the
    cache, suggestions, precision or even readiness. -/
theorem exact_zero (cache plan pick) (p : U64) (run : Exec) :
    trigonometric.sine_cosine cache plan pick ⟨zero,zero⟩ p run = ok (.Ok (⟨zero,zero⟩,⟨one,zero⟩)) ∧
    Holds (sin 0) ⟨zero,zero⟩ ∧ Holds (cos 0) ⟨one,zero⟩ := by
  refine ⟨?_,by rw [sin_zero]; exact origin_input.toHolds,by rw [cos_zero]; exact positive_input.toHolds⟩
  simp [trigonometric.sine_cosine,exponential.exact_zero,ball.Ball.is_exact,Enclosure.is_zero zero_bound,
    ball.Ball.impl.midpoint,balls.one,balls.exact,ball.Ball.from_dyadic]

/-- A nonzero input spanning both signs of the cosine and the sine maximum. -/
theorem interval_example {cache plan pick run} (env : Environment cache plan pick run)
    (hr : ready (some run)) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 2) :
    trigonometric.sine_cosine cache plan pick ⟨one,one⟩ 64#u64 run
    ⦃ success (fun pair => Holds (sin x) pair.1 ∧ Holds (cos x) pair.2) ⦄ :=
  inclusion env hr (wide_input x hx).toWindow _
end Cedar.Verified.Trig
