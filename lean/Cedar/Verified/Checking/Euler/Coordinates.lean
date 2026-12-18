module
public import Cedar.Verified.Checking.Euler.Waves

/-! A block of three coordinates per symbol. Block zero handles constants.
    No assumption that the coordinates are algebraically independent. -/
@[expose] public noncomputable section
open Aeneas Std Result
namespace Cedar.Verified.Checking.Euler

def basis (ρ : ℕ → ℂ) (j : ℕ) : ℂ := if j = 0 then 1 else ρ j

def coordinate (ρ : ℕ → ℂ) (D : ℂ) (i : ℕ) : ℂ :=
  let z := basis ρ (i/3)
  match i%3 with
  | 0 => z
  | 1 => Complex.exp (z/D)
  | _ => Complex.exp (Complex.I*z/D)

def coords (ρ : ℕ → ℂ) (D : ℂ) : Environment where
  literal := fun _ => 0
  symbol := fun _ => .complex 0
  atom := fun i => some (coordinate ρ D i.val)

variable (ρ : ℕ → ℂ) (D : ℂ) (i : ℕ)

theorem raw : coordinate ρ D (3*i) = basis ρ i := by
  unfold coordinate; rw [show 3*i/3=i by omega,show 3*i%3=0 by omega]; rfl

theorem realMode : coordinate ρ D (3*i+1) = Complex.exp (basis ρ i / D) := by
  unfold coordinate; rw [show (3*i+1)/3=i by omega,show (3*i+1)%3=1 by omega]; rfl

theorem imaginaryMode : coordinate ρ D (3*i+2) = Complex.exp (Complex.I*basis ρ i / D) := by
  unfold coordinate; rw [show (3*i+2)/3=i by omega,show (3*i+2)%3=2 by omega]; rfl
