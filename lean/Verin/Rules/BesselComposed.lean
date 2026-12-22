module
public import Verin.Rules.BesselSeries

@[expose] public section
namespace Verin.Rules
open Complex
open scoped Real

noncomputable def hankel (sign ν x : ℂ) := besselJ ν x + sign * I * nonintegerBesselY ν x

private theorem hankel_deriv (sign ν x : ℂ) (hx : x / 2 ∈ slitPlane)
    (hn : sin ((π : ℂ) * ν) ≠ 0) : HasDerivAt (hankel sign ν)
      ((hankel sign (ν - 1) x - hankel sign (ν + 1) x) / 2) x := by
  refine ((derivativeBesselFirstKind ν x hx).add
    ((derivativeBesselSecondKind ν x hx hn).const_mul (sign * I))).congr_deriv ?_
  unfold hankel
  ring

theorem derivativeHankelFirstKind (ν x : ℂ) (hx : x / 2 ∈ slitPlane)
    (hn : sin ((π : ℂ) * ν) ≠ 0) : HasDerivAt (hankel 1 ν)
      ((hankel 1 (ν - 1) x - hankel 1 (ν + 1) x) / 2) x := hankel_deriv 1 ν x hx hn

theorem derivativeHankelSecondKind (ν x : ℂ) (hx : x / 2 ∈ slitPlane)
    (hn : sin ((π : ℂ) * ν) ≠ 0) : HasDerivAt (hankel (-1) ν)
      ((hankel (-1) (ν - 1) x - hankel (-1) (ν + 1) x) / 2) x := hankel_deriv (-1) ν x hx hn

noncomputable def sphericalFactor (x : ℂ) := ((π : ℂ) / 2) ^ (1 / 2 : ℂ) * x ^ (-1 / 2 : ℂ)

private theorem sphericalFactor_deriv (x : ℂ) (hx : x ∈ slitPlane) :
    HasDerivAt sphericalFactor (-(sphericalFactor x / x) / 2) x := by
  have hn := slitPlane_ne_zero hx
  have hp : x ^ ((-1 / 2 : ℂ) - 1) = x ^ (-1 / 2 : ℂ) / x := by
    rw [cpow_sub _ _ hn, cpow_one]
  have h := ((hasDerivAt_id x).cpow_const (c := (-1 / 2 : ℂ)) hx).const_mul
    (((π : ℂ) / 2) ^ (1 / 2 : ℂ))
  refine h.congr_deriv ?_
  simp only [id_eq, hp, mul_one, sphericalFactor]
  ring

noncomputable def spherical (f : ℂ → ℂ → ℂ) (ν x : ℂ) := sphericalFactor x * f (ν + 1 / 2) x

private theorem spherical_deriv (f : ℂ → ℂ → ℂ) (ν x : ℂ) (hx : x ∈ slitPlane)
    (hf : HasDerivAt (f (ν + 1 / 2))
      ((f (ν + 1 / 2 - 1) x - f (ν + 1 / 2 + 1) x) / 2) x) :
    HasDerivAt (spherical f ν)
      ((spherical f (ν - 1) x - spherical f (ν + 1) x - spherical f ν x / x) / 2) x := by
  refine ((sphericalFactor_deriv x hx).mul hf).congr_deriv ?_
  unfold spherical
  rw [show ν - 1 + 1 / 2 = ν + 1 / 2 - 1 by ring,
      show ν + 1 + 1 / 2 = ν + 1 / 2 + 1 by ring]
  ring

theorem derivativeSphericalBesselFirstKind (ν x : ℂ) (hx : x ∈ slitPlane) (hh : x / 2 ∈ slitPlane) :
    HasDerivAt (spherical besselJ ν)
      ((spherical besselJ (ν - 1) x - spherical besselJ (ν + 1) x - spherical besselJ ν x / x) / 2) x :=
  spherical_deriv besselJ ν x hx (derivativeBesselFirstKind _ _ hh)

theorem derivativeSphericalBesselSecondKind (ν x : ℂ) (hx : x ∈ slitPlane) (hh : x / 2 ∈ slitPlane)
    (hn : sin ((π : ℂ) * (ν + 1 / 2)) ≠ 0) : HasDerivAt (spherical nonintegerBesselY ν)
      ((spherical nonintegerBesselY (ν - 1) x - spherical nonintegerBesselY (ν + 1) x -
        spherical nonintegerBesselY ν x / x) / 2) x :=
  spherical_deriv nonintegerBesselY ν x hx (derivativeBesselSecondKind _ _ hh hn)

end Verin.Rules
