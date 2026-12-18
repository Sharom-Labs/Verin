module
public import Verin.Rules.AlgebraicNumbers
public import Verin.Rules.RootIsolation
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
@[expose] public section
namespace Verin.Replay
open Polynomial Verin.Theory.Sturm Verin.Theory.Winding

theorem sign (x : ℝ) : SignType.sign x = if 0 < x then 1 else if x < 0 then -1 else 0 := rfl

/-- On an axis-parallel edge of a translated circle polynomial, the imaginary
part is linear. The real part is a multiple of its square plus a constant.
This is the complete signed remainder chain, including the initial swap. -/
theorem lineChain (a b k h r : ℝ) (hb : b ≠ 0) (hk : k ≠ 0) (hh : h ≠ 0) (hr : r ≠ 0) :
    let x := C a + C b * X
    let p := C k * x
    let q := C h * x^2 + C r
    Chain p q [p,q,-p,-C r] := by
  intro x p q
  have dp : p.degree = 1 := by unfold p x; compute_degree!
  have dq : q.degree = 2 := by unfold q x; compute_degree!
  have dr : (-C r).degree = 0 := by rw [degree_neg,degree_C hr]
  have np : p ≠ 0 := by intro z; simp [z] at dp
  have nq : q ≠ 0 := by intro z; simp [z] at dq
  have nr : -C r ≠ 0 := by simp [hr]
  refine .step (r := -p) np nq 1 zero_lt_one (by simp) (by rw [degree_neg,dp,dq]; decide) ?_
  refine .step (r := -C r) nq (neg_ne_zero.mpr np) 1 zero_lt_one ?_ (by rw [dr,degree_neg,dp]; decide) ?_
  · refine ⟨C (h/k) * x,?_⟩
    unfold p q
    apply Polynomial.funext; intro t; simp; field_simp
  refine .step (r := 0) (neg_ne_zero.mpr np) nr 1 zero_lt_one ?_ ?_ (.last nr)
  · refine ⟨C (-r⁻¹) * p,?_⟩
    apply Polynomial.funext; intro t; simp; field_simp
  · rw [dr,degree_zero]; exact WithBot.bot_lt_coe _

theorem lineVariation (x y r : ℝ) (hx : x ≠ 0) (hr : r ≠ 0) :
    [x,y,-x,-r].signVariations = if 0 < x*r then 1 else 2 := by
  rcases hx.lt_or_gt with a|a <;> rcases hr.lt_or_gt with b|b <;>
    rcases lt_trichotomy y 0 with c|rfl|c <;>
    simp [List.signVariations, mul_pos_iff, *, a.not_gt, b.not_gt] <;>
    decide

noncomputable def jump (k a z r : ℝ) : ℤ :=
  ((if 0 < k*a*r then 1 else 2 : ℕ) : ℤ) - (if 0 < k*z*r then 1 else 2 : ℕ)

theorem lineIndex {f : ℂ[X]} {v w : ℂ} (a z k h r : ℝ)
    (az : z - a ≠ 0) (hk : k ≠ 0) (hh : h ≠ 0) (hr : r ≠ 0) (ha : a ≠ 0) (hz : z ≠ 0)
    (im : ∀ t : ℝ, k * (a + (z-a)*t) = (f.eval (Rect.edge v w t)).im)
    (re : ∀ t : ℝ, h * (a + (z-a)*t)^2 + r = (f.eval (Rect.edge v w t)).re) :
    EdgeIndex f v w (jump k a z r) := by
  let x := C a + C (z-a) * X
  let p := C k * x
  let q := C h * x^2 + C r
  have p0 : p.eval 0 = k*a := by simp [p,x]
  have p1 : p.eval 1 = k*z := by simp [p,x]
  refine ⟨p,q,1,[p,q,-p,-C r],zero_lt_one,?_,?_,by rw [p0]; exact mul_ne_zero hk ha,
    by rw [p1]; exact mul_ne_zero hk hz,lineChain a _ k h r az hk hh hr,?_,?_⟩
  · intro t; simpa [p,x] using im t
  · intro t; simpa [q,x] using re t
  · intro t _; exact ⟨-C r,by simp,by simp [hr]⟩
  · simp only [List.map_cons,List.map_nil,eval_neg,eval_C,p0,p1,
      lineVariation _ _ _ (mul_ne_zero hk ha) hr,lineVariation _ _ _ (mul_ne_zero hk hz) hr,jump]

noncomputable def quad (b c : ℝ) : ℂ[X] := X^2 + C (b : ℂ) * X + C (c : ℂ)
noncomputable def horizontal (b c l r y : ℝ) :=
  jump (2*y) (l+b/2) (r+b/2) (c-y^2-(b/2)^2)
noncomputable def vertical (b c x l r : ℝ) := jump (2*x+b) l r (x^2+b*x+c)

theorem horizontalIndex (b c l r y : ℝ) (lr : l ≠ r) (hy : y ≠ 0)
    (hl : l+b/2 ≠ 0) (hr : r+b/2 ≠ 0) (nz : c-y^2-(b/2)^2 ≠ 0) :
    EdgeIndex (quad b c) ⟨l,y⟩ ⟨r,y⟩ (horizontal b c l r y) := by
  apply lineIndex (l+b/2) (r+b/2) (2*y) 1 _ (by intro h; apply lr; linarith)
    (mul_ne_zero two_ne_zero hy) one_ne_zero nz hl hr <;>
    intro t <;> simp [quad,Rect.edge, pow_two] <;> ring

theorem verticalIndex (b c x l r : ℝ) (lr : l ≠ r) (hx : x+b/2 ≠ 0)
    (hl : l ≠ 0) (hr : r ≠ 0) (nz : x^2+b*x+c ≠ 0) :
    EdgeIndex (quad b c) ⟨x,l⟩ ⟨x,r⟩ (vertical b c x l r) := by
  apply lineIndex l r (2*x+b) (-1) _ (sub_ne_zero.mpr lr.symm)
    (by intro h; apply hx; linarith) (by norm_num) nz hl hr <;>
    intro t <;> simp [quad,Rect.edge, pow_two] <;> ring

theorem rectangle (b c : ℝ) (s : Rect)
    (hl : s.l+b/2 ≠ 0) (hr : s.r+b/2 ≠ 0) (hd : s.b ≠ 0) (hu : s.u ≠ 0)
    (dl : s.l^2+b*s.l+c ≠ 0) (dr : s.r^2+b*s.r+c ≠ 0)
    (ad : c-s.b^2-(b/2)^2 ≠ 0) (au : c-s.u^2-(b/2)^2 ≠ 0)
    (count : horizontal b c s.l s.r s.b + vertical b c s.r s.b s.u +
      horizontal b c s.r s.l s.u + vertical b c s.l s.u s.b = 2) :
    ∃! z, s.inside z ∧ (quad b c).eval z = 0 :=
  Verin.Rules.complexRootIsolationCertificate (s:=s)
    (horizontalIndex b c _ _ _ s.lr.ne hd hl hr ad)
    (verticalIndex b c _ _ _ s.bu.ne hr hd hu dr)
    (horizontalIndex b c _ _ _ s.lr.ne' hu hr hl au)
    (verticalIndex b c _ _ _ s.bu.ne' hl hu hd dl) count

/-- For a monic quadratic, the polynomial of distinct pair sums is X+b. -/
theorem projection {b c : ℝ} {z : ℂ} (hz : (quad b c).eval z = 0) (nz : z.im ≠ 0) :
    (X + C (b : ℂ)).IsRoot ((2*z.re : ℝ) : ℂ) := by
  apply Verin.Rules.conjugatePairSum (p:=quad b c) hz nz
  · intro w hw
    have h := congrArg (starRingEnd ℂ) (show (quad b c).eval w = 0 from hw)
    simpa [IsRoot.def,quad] using h
  intro u v hu hv ne
  simp only [IsRoot.def,quad,eval_add,eval_pow,eval_mul,eval_X,eval_C] at hu hv ⊢
  apply (mul_eq_zero.mp (show (u-v)*(u+v+b) = 0 by
    calc
      _ = (u^2+b*u+c)-(v^2+b*v+c) := by ring
      _ = 0 := by rw [hu,hv,sub_self])).resolve_left (sub_ne_zero.mpr ne)

theorem tie {z w : ℂ} {b c d : ℝ} (hz : (quad b c).eval z = 0) (hw : (quad b d).eval w = 0)
    (nz : z.im ≠ 0) (nw : w.im ≠ 0) (sep : ∃ h, |z.im| < h ∧ h ≤ |w.im|) :
    z.re = w.re ∧ |z.im| < |w.im| := by
  have a := projection hz nz
  have e := projection hw nw
  have eq (x : ℝ) : (X+C (b : ℂ)).IsRoot (x : ℂ) ↔ x = -b := by
    simp [IsRoot.def,eq_neg_iff_add_eq_zero,← Complex.ofReal_add]
  apply Verin.Rules.equalRealPartOrder (l := -b-1) (r := -b+1) a e _ _ _ sep
  · rw [(eq _).mp a]; exact ⟨by linarith, by linarith⟩
  · rw [(eq _).mp e]; exact ⟨by linarith, by linarith⟩
  · simp only [Polynomial.IsRoot.def,eval_mul,mul_eq_zero,or_self]
    refine ⟨-b,⟨⟨by linarith, by linarith⟩,(eq _).mpr rfl⟩,?_⟩
    exact fun x hx => (eq _).mp hx.2
/-- Once there are as many strictly ordered real witnesses as the degree,
there are no missing roots, even counting multiplicities. -/
theorem complete {p : ℝ[X]} {l : List ℝ} (hp : p ≠ 0) (len : p.natDegree = l.length)
    (asc : l.Pairwise (· < ·)) (z : ∀ x ∈ l, p.eval x = 0) :
    (l : Multiset ℝ) = p.roots ∧ p.Splits := by
  have le : (l : Multiset ℝ) ≤ p.roots := by
    rw [Multiset.le_iff_subset (by simpa using asc.nodup)]
    intro x hx
    exact (mem_roots hp).mpr (z x hx)
  have eq := Multiset.eq_of_le_of_card_le le (by simpa [len] using card_roots' p)
  exact ⟨eq,splits_iff_card_roots.mpr (by rw [← eq,len]; rfl)⟩
end Verin.Replay
