module
public import Cedar.Verified.Ball.Grid
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer dyadic scaled rounding
namespace Cedar.Verified.Enclosure

/-- Direction is the comparison of the rounded result with the exact point. -/
def Relative (y x : ℝ) : Ordering → Prop
  | .eq => y = x
  | .gt => x < y
  | .lt => y < x

def Directed (y x : ℝ) (ulp : ℝ) : Rounding → Prop
  | .TowardZero => |y| ≤ |x|
  | .TowardPositiveInfinity => x ≤ y
  | .TowardNegativeInfinity => y ≤ x
  | .Nearest => 2*|y-x| ≤ ulp

structure Rounded (x : ℝ) (p : Nat) (mode : Rounding) (z : D × Ordering) : Prop where
  good : Canonical z.1
  short : precision z.1 p
  cmp : Relative (real z.1) x z.2
  sign : (0 < x → 0 < real z.1) ∧ (x < 0 → real z.1 < 0)
  error : ∀ b, Span (value z.1.mantissa).natAbs b →
    |real z.1-x| < unit (z.1.exponent.val + b - p) ∧
    Directed (real z.1) x (unit (z.1.exponent.val + b - p)) mode

theorem rounded_exact {d : D} {p : Nat} {x : ℝ} (h : Canonical d) (s : precision d p)
    (e : real d = x) (mode : Rounding) : Rounded x p mode (d,.eq) := by
  subst x; refine ⟨h,s,rfl,⟨id,id⟩,?_⟩
  intro b _; have := unit_pos (d.exponent.val + b - p)
  cases mode <;> simp [Directed,this,this.le]

theorem directed_mono {x y a b : ℝ} {m : Rounding} (h : Directed y x a m) (le : a ≤ b) :
    Directed y x b m := by cases m <;> simp only [Directed] at * <;> first | assumption | exact h.trans le

theorem choice_exact {neg half rest odd : Bool} {m : Rounding} (h : (half || rest) = false) :
    choose m neg half rest odd = false := by
  simp at h; cases m <;> simp [choose,h.1,h.2]

theorem nearest_choice {half rest odd : Bool} {r u : ℝ} (n : 0 ≤ r) (l : r < u)
    (h : half = true ↔ u ≤ 2*r) (t : half = true → (rest = true ↔ u < 2*r)) :
    2*|(if half && (rest || odd) then u else 0)-r| ≤ u ∧
    (2*r = u → (half && (rest || odd)) = odd) := by
  constructor
  · split
    · have := h.mp (by simp_all); rw [abs_of_nonneg (by linarith)]; linarith
    · have le : 2*r ≤ u := by
        by_contra! lt; have a := h.mpr lt.le; have b := (t a).mpr lt; simp_all
      rw [abs_of_nonpos (by linarith)]; linarith
  · intro e; have a := h.mpr e.ge; simp [a,t a,e]

/-- Rounding in one grid cell, before conversion back to a canonical dyadic. -/
theorem choose_spec (mode : Rounding) (neg half rest odd : Bool) (q r u : ℝ)
    (pos : 0 < q) (n : 0 ≤ r) (l : r < u) (nz : (half || rest) = true ↔ 0 < r)
    (h : half = true ↔ u ≤ 2*r) (t : half = true → (rest = true ↔ u < 2*r)) :
    let up := choose mode neg half rest odd
    let x := orient neg (q+r)
    let y := orient neg (q+(if up then u else 0))
    Relative y x (direction neg up (half || rest)) ∧
      (0 < x → 0 < y) ∧ (x < 0 → y < 0) ∧ |y-x| < u ∧ Directed y x u mode := by
  dsimp only
  have near := (nearest_choice (odd := odd) n l h t).1
  generalize eu : choose mode neg half rest odd = up
  have od (a b : ℝ) : |orient neg a - orient neg b| = |a-b| := by
    cases neg <;> simp only [orient,ite_true,Bool.false_eq_true,ite_false,neg_sub_neg,abs_sub_comm b a]
  have oa (a : ℝ) : |orient neg a| = |a| := by cases neg <;> simp only [orient,ite_true,Bool.false_eq_true,ite_false,abs_neg]
  have dir : Directed (orient neg (q+if up then u else 0)) (orient neg (q+r)) u mode := by
    subst up
    cases mode with
    | Nearest =>
      simp only [Directed,od,add_sub_add_left_eq_sub,choose]; exact near
    | TowardZero => simp [Directed,oa,choose,abs_of_pos pos,abs_of_pos (by linarith : 0 < q+r),n]
    | _ => cases neg <;> simp [Directed,orient,choose,nz,n]; split <;> linarith
  suffices Relative (orient neg (q+if up then u else 0)) (orient neg (q+r)) (direction neg up (half || rest)) ∧
      (0 < orient neg (q+r) → 0 < orient neg (q+if up then u else 0)) ∧
      (orient neg (q+r) < 0 → orient neg (q+if up then u else 0) < 0) ∧
      |orient neg (q+if up then u else 0)-orient neg (q+r)| < u by
    exact ⟨this.1,this.2.1,this.2.2.1,this.2.2.2,dir⟩
  cases he : half || rest
  · have er : r = 0 := by simp [he] at nz; linarith
    have hu : up = false := eu.symm.trans (choice_exact he)
    simp [er,hu,direction,Relative,show 0 < u by linarith]
  · have pr := nz.mp he
    cases neg <;> cases up <;> simp [direction,Relative,orient,abs_lt] <;> grind
end Cedar.Verified.Enclosure
