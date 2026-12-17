module
public import Cedar.Verified.Ball.Inspect
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer dyadic scaled rounding
namespace Cedar.Verified.Enclosure

noncomputable def unit (e : ℤ) : ℝ := (2:ℝ)^e

theorem unit_pos (e : ℤ) : 0 < unit e := zpow_pos (by norm_num) _

theorem unit_add (e f : ℤ) : unit (e+f) = unit e * unit f := zpow_add₀ (by norm_num) _ _

@[simp] theorem unit_nat (n : Nat) : unit n = (2:ℝ)^n := zpow_natCast _ _

theorem unit_mono {e f : ℤ} : unit e ≤ unit f ↔ e ≤ f := by
  exact (zpow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).le_iff_le

noncomputable def real (d : dyadic.Dyadic) : ℝ := value d.mantissa * unit d.exponent.val
noncomputable def scaledValue (s : Scaled) : ℝ := value s.mantissa * unit s.exponent.val

def precision (d : dyadic.Dyadic) (p : Nat) := (value d.mantissa).natAbs < 2^p

structure Canonical (d : dyadic.Dyadic) : Prop where
  mant : valid d.mantissa
  reduced : (value d.mantissa = 0 ∧ d.exponent.val = 0) ∨ (value d.mantissa).natAbs % 2 = 1

structure BallValid (a : ball.Ball) : Prop where
  mid : Canonical a.midpoint
  rad : Canonical a.radius
  nonneg : 0 ≤ real a.radius
  short : precision a.radius 30

def contains (a : ball.Ball) (x : ℝ) := |x-real a.midpoint| ≤ real a.radius

theorem interval (a : ball.Ball) (x : ℝ) : contains a x ↔
    x ∈ Set.Icc (real a.midpoint-real a.radius) (real a.midpoint+real a.radius) := by
  rw [contains,abs_le,Set.mem_Icc]; constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

def success {α : Type} (P : α → Prop) (r : core.result.Result α error.ArithmeticError) :=
  ∀ v, r = .Ok v → P v

@[simp] theorem success_ok {α : Type} {P : α → Prop} {v : α} : success P (.Ok v) ↔ P v := by simp [success]
@[simp] theorem success_err {α : Type} {P : α → Prop} {e} : success P (.Err e) := by simp [success]

abbrev zero : dyadic.Dyadic := ⟨⟨.Small 0#i64⟩,0#i64⟩
@[simp] theorem zero_val : real zero = 0 := by simp [real,value]
@[simp] theorem zero_good : Canonical zero := ⟨trivial,.inl ⟨rfl,rfl⟩⟩
@[simp] theorem zero_short (p : Nat) : precision zero p := by simp [precision,value]
@[simp] theorem zero_def : dyadic.Dyadic.ZERO = ok zero := by simp [dyadic.Dyadic.ZERO,Integer.ZERO,Integer.small,zero]
@[simp] theorem clone_eq (d : dyadic.Dyadic) : dyadic.Dyadic.Insts.CoreCloneClone.clone d = ok d := by
  simp [dyadic.Dyadic.Insts.CoreCloneClone.clone,integer_clone,core.clone.impls.CloneI64.clone,lift]

theorem real_abs (d : dyadic.Dyadic) : |real d| = ((value d.mantissa).natAbs : ℝ)*unit d.exponent.val := by
  simp [real,abs_mul,abs_of_pos (unit_pos _)]

theorem real_zero (d : dyadic.Dyadic) : real d = 0 ↔ value d.mantissa = 0 := by
  simp [real,(unit_pos _).ne']

theorem real_lt (d : dyadic.Dyadic) : real d < 0 ↔ value d.mantissa < 0 := by
  rw [real, ← zero_mul (unit d.exponent.val),mul_lt_mul_iff_left₀ (unit_pos _)]; norm_cast

theorem real_upper {d : dyadic.Dyadic} {p : Nat} (h : precision d p) :
    |real d| < unit (d.exponent.val + p) := by
  rw [real_abs,unit_add,unit_nat,mul_comm (unit _)]
  apply mul_lt_mul_of_pos_right _ (unit_pos _); exact_mod_cast h

/-- A sufficient word budget. The mathematical invariants above are independent of it. -/
def budget (n : Nat) := n+4 < Usize.max ∧ 64*(n+2) < 2^64

theorem cap_of {x : Integer} (hx : valid x) {n : Nat} (h : (value x).natAbs < 2^n) (b : budget n) :
    workspace (limbs x) := by
  have l := limbs_le hx (n := n) (h.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  unfold budget at b; unfold workspace; omega
end Cedar.Verified.Enclosure
