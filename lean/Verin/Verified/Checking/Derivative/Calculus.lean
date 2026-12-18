module
public import Verin.Verified.Checking.Derivative.Meaning

@[expose] public noncomputable section
open Aeneas Std Result verin_checking.core.derivative
open verin_checking.core.euler (Term Linear Side)
open verin_checking.core.gaussian
namespace Verin.Verified.Checking.Derivative
open Euler Returned
variable {ρ : ℕ → ℂ} {e : Input} {x : Linear} {t : Term}

private theorem seed_deriv (ρ : ℕ → ℂ) (i : ℕ) :
    HasDerivAt (fun z => basis (vary ρ z) i) (if i = 1 then 1 else 0) (ρ 1) := by
  by_cases h : i = 1
  · simpa [basis,vary,h] using! hasDerivAt_id' (ρ 1)
  · simpa [basis,vary,h] using! hasDerivAt_const (ρ 1) (basis ρ i)

private theorem affine_deriv (ρ : ℕ → ℂ) (l : Linear) :
    HasDerivAt (fun z => affine (vary ρ z) l) (velocity l) (ρ 1) := by
  induction l with
  | Basis i => exact seed_deriv ρ i.val
  | Sum a b ia ib => exact ia.add ib
  | Scale c a ih => exact ih.const_mul (denote c)

/-- Ordinary complex derivatives, not formal derivatives in the polynomial ring. -/
theorem analytic (h : domain ρ e) (cut : offCut ρ e) :
    HasDerivAt (fun z => eval (vary ρ z) e) (tangent ρ e) (ρ 1) := by
  induction e with
  | Constant c => exact hasDerivAt_const _ _
  | Symbol i => exact seed_deriv ρ i.val
  | Wave f x =>
    have a := affine_deriv ρ x
    cases f
    · simpa only [center] using! a.cexp
    · simpa only [center] using! a.csin
    · simpa only [center] using! a.ccos
  | Chain f _ a ia =>
    have da := ia h cut
    cases f
    · simpa only [center] using! da.cexp
    · simpa only [center] using! da.csin
    · simpa only [center] using! da.ccos
  | Log i a ia =>
    have da := ia h.1 cut.2
    simpa only [center] using! da.clog (by simpa only [center] using! cut.1)
  | Add a b ia ib => exact (ia h.1 cut.1).add (ib h.2 cut.2)
  | Product a b ia ib => simpa only [center] using! (ia h.1 cut.1).mul (ib h.2 cut.2)
  | Quotient a b ia ib =>
    simpa only [center] using! (ia h.1 cut.1).div (ib h.2.1 cut.2) (by simpa only [center] using! h.2.2)
  | Power a n ia =>
    have da := ia h.1 cut
    have dp := hasDerivAt_zpow n.val (eval (vary ρ (ρ 1)) a) (by simpa using h.2)
    simpa only [center,Function.comp_def] using! dp.comp (ρ 1) da

open Filter Topology in
/-- Source poles are excluded throughout a neighbourhood. Thus totalizing
    division outside the domain cannot affect the derivative at the point. -/
theorem locally_defined (h : domain ρ e) (cut : offCut ρ e) :
    ∀ᶠ z in 𝓝 (ρ 1), domain (vary ρ z) e := by
  induction e with
  | Constant _ | Symbol _ | Wave _ _ => exact Eventually.of_forall fun _ => trivial
  | Add a b ia ib | Product a b ia ib => exact (ia h.1 cut.1).and (ib h.2 cut.2)
  | Chain _ _ _ ia => exact ia h cut
  | Log i a ia =>
    exact (ia h.1 cut.2).and ((analytic h.1 cut.2).continuousAt.eventually_ne (by simpa using h.2))
  | Quotient a b ia ib =>
    exact (ia h.1 cut.1).and ((ib h.2.1 cut.2).and
      ((analytic h.2.1 cut.2).continuousAt.eventually_ne (by simpa using h.2.2)))
  | Power a n ia =>
    refine (ia h.1 cut).and ?_
    rcases h.2 with nz|hn
    · exact ((analytic h.1 cut).continuousAt.eventually_ne (by simpa using nz)).mono fun _ ne => Or.inl ne
    · exact Eventually.of_forall fun _ => Or.inr hn
