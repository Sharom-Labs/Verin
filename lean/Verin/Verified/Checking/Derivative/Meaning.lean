module
public import Verin.Verified.Checking.Euler.Identity
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.ZPow

@[expose] public noncomputable section
open Aeneas Std Result verin_checking.core.derivative
open verin_checking.core.euler (Term Linear Side)
open verin_checking.core.gaussian
namespace Verin.Verified.Checking.Derivative
open Euler Returned
variable {ρ : ℕ → ℂ} {e : Input} {x : Linear} {t : Term}

/-- The varied scalar occupies block 1. Block zero still means one. -/
def vary (ρ : ℕ → ℂ) (z : ℂ) (i : ℕ) := if i = 1 then z else ρ i

@[simp] theorem center (ρ : ℕ → ℂ) : vary ρ (ρ 1) = ρ := by
  funext i; by_cases h : i = 1 <;> simp [vary,h]

def velocity : Linear → ℂ
  | .Basis i => if i.val = 1 then 1 else 0
  | .Sum a b => velocity a + velocity b
  | .Scale c a => denote c * velocity a

def applyWave : Oscillation → ℂ → ℂ
  | .Exp => Complex.exp
  | .Sin => Complex.sin
  | .Cos => Complex.cos

def waveSlope : Oscillation → ℂ → ℂ
  | .Exp => Complex.exp
  | .Sin => Complex.cos
  | .Cos => fun x => -Complex.sin x

/-- Total representative. Its value is used only under `domain`. Log slots
    do not occur here: the source really means the principal logarithm. -/
def eval (ρ : ℕ → ℂ) : Input → ℂ
  | .Constant c => denote c
  | .Symbol i => basis ρ i.val
  | .Wave f x => applyWave f (affine ρ x)
  | .Chain f _ a => applyWave f (eval ρ a)
  | .Log _ a => Complex.log (eval ρ a)
  | .Add a b => eval ρ a + eval ρ b
  | .Product a b => eval ρ a * eval ρ b
  | .Quotient a b => eval ρ a / eval ρ b
  | .Power a n => eval ρ a ^ n.val

/-- Nonzero obligations, retaining poles in cancelled subexpressions. -/
def domain (ρ : ℕ → ℂ) : Input → Prop
  | .Chain _ _ a => domain ρ a
  | .Log _ a => domain ρ a ∧ eval ρ a ≠ 0
  | .Add a b | .Product a b => domain ρ a ∧ domain ρ b
  | .Quotient a b => domain ρ a ∧ domain ρ b ∧ eval ρ b ≠ 0
  | .Power a n => domain ρ a ∧ (eval ρ a ≠ 0 ∨ 0 ≤ n.val)
  | _ => True

def offCut (ρ : ℕ → ℂ) : Input → Prop
  | .Chain _ _ a => offCut ρ a
  | .Log _ a => eval ρ a ∈ Complex.slitPlane ∧ offCut ρ a
  | .Add a b | .Product a b | .Quotient a b => offCut ρ a ∧ offCut ρ b
  | .Power a _ => offCut ρ a
  | _ => True

/-- The slot table is only a naming convention for point values, not a
    hypothesis about derivatives, or equality in a neighbourhood. -/
def valid (ρ : ℕ → ℂ) (args : ℕ → ℂ) : Input → Prop
  | .Constant c => Canonical c
  | .Symbol _ => True
  | .Wave _ x => legal x
  | .Chain _ i a => valid ρ args a ∧ basis ρ i.val = eval ρ a
  | .Log i a => valid ρ args a ∧ args i.val = eval ρ a ∧ basis ρ i.val = Complex.log (args i.val)
  | .Add a b | .Product a b | .Quotient a b => valid ρ args a ∧ valid ρ args b
  | .Power a _ => valid ρ args a

def discharged (args : ℕ → ℂ) : Needs → Prop
  | .None => True
  | .Slit i tail => args i.val ∈ Complex.slitPlane ∧ discharged args tail
  | .Both a b => discharged args a ∧ discharged args b

def tangent (ρ : ℕ → ℂ) : Input → ℂ
  | .Constant _ => 0
  | .Symbol i => if i.val = 1 then 1 else 0
  | .Wave f x => waveSlope f (affine ρ x) * velocity x
  | .Chain f _ a => waveSlope f (eval ρ a) * tangent ρ a
  | .Log _ a => tangent ρ a / eval ρ a
  | .Add a b => tangent ρ a + tangent ρ b
  | .Product a b => tangent ρ a * eval ρ b + eval ρ a * tangent ρ b
  | .Quotient a b => (tangent ρ a * eval ρ b - eval ρ a * tangent ρ b) / eval ρ b ^ 2
  | .Power a n => (n.val : ℂ) * eval ρ a ^ (n.val - 1) * tangent ρ a
