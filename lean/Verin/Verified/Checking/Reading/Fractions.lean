module
public import Verin.Verified.Checking.Reading.Interface
import all Verin.Verified.Checking.Gaussian

public section
open Aeneas Std Result WP verin_arithmetic rational
open verin_checking.core.gaussian verin_checking.core.closed verin_checking.core.reading
namespace Verin.Verified.Checking.Reading
open Poly (Exec)
open Returned

variable {A P : Type} {ops : ReadingAlgebra A P} {a : A} {env : Environment}
  {v : P → ℂ} (spec : AlgebraSpec ops a env v)

theorem notZero {p : P} (valid : spec.valid p)
    (test : ops.zero_polynomial a p = ok false) : ¬spec.zero p := by
  intro z
  exact Bool.noConfusion ((spec.zero_test valid test).2 z)

theorem whole_ok {p : P} (valid : spec.valid p) (defined : Prop) {out : Fraction P}
    (h : whole ops a p = ok out) :
    wellFormed spec out ∧ fractionMeaning v defined out = present defined (v p) := by
  simp only [whole, one_mk, bind_ok] at h
  obtain ⟨d, hd, h⟩ := splitBind h
  simp at h
  subst out
  obtain ⟨vd, ed⟩ := spec.constant ⟨gOne_b.1.1, gOne_b.2.1⟩ hd
  rw [gOne_v] at ed
  have nz : ¬spec.zero d := fun z => one_ne_zero (ed.symm.trans (spec.zero_value _ z))
  exact ⟨⟨valid, ⟨vd, nz⟩, trivial⟩, by
    simp [fractionMeaning, ed]⟩

theorem product_ok {l r out : Fraction P} (lf : wellFormed spec l) (rf : wellFormed spec r)
    (p q : Prop) (run : Exec) (h : verin_checking.core.reading.product ops a l r run = ok (.Ok (some out))) :
    wellFormed spec out ∧ fractionMeaning v (p ∧ q) out =
      combine .Multiply (fractionMeaning v p l) (fractionMeaning v q r) := by
  simp only [verin_checking.core.reading.product, core.result.Result.Insts.CoreOpsTry.branch] at h
  checking_some n, hn from h
  simp at h
  checking_some d, hd from h
  simp at h
  obtain ⟨b, hb, h⟩ := splitBind h
  cases b <;> simp at h
  subst out
  obtain ⟨vn, en⟩ := spec.product lf.1 rf.1 hn
  obtain ⟨vd, ed⟩ := spec.product lf.2.1.1 rf.2.1.1 hd
  refine ⟨⟨vn, ⟨vd, notZero spec vd hb⟩, lf.2.2, rf.2.2⟩, ?_⟩
  simp only [fractionMeaning, holds, mul_present, en, ed]
  exact present_congr (by tauto) (fun _ => rfl)

theorem sum_ok {l r out : Fraction P} (lf : wellFormed spec l) (rf : wellFormed spec r)
    (p q : Prop) (run : Exec) (h : sum ops a l r run = ok (.Ok (some out))) :
    wellFormed spec out ∧ fractionMeaning v (p ∧ q) out =
      combine .Add (fractionMeaning v p l) (fractionMeaning v q r) := by
  simp only [sum, core.result.Result.Insts.CoreOpsTry.branch] at h
  checking_some x, hx from h
  simp at h
  checking_some y, hy from h
  simp at h
  checking_some d, hd from h
  simp at h
  checking_return n, hn from h
  simp at h
  obtain ⟨b, hb, h⟩ := splitBind h
  cases b <;> simp at h
  subst out
  obtain ⟨vx, ex⟩ := spec.product lf.1 rf.2.1.1 hx
  obtain ⟨vy, ey⟩ := spec.product rf.1 lf.2.1.1 hy
  obtain ⟨vn, en⟩ := spec.sum vx vy hn
  obtain ⟨vd, ed⟩ := spec.product lf.2.1.1 rf.2.1.1 hd
  refine ⟨⟨vn, ⟨vd, notZero spec vd hb⟩, lf.2.2, rf.2.2⟩, ?_⟩
  simp only [fractionMeaning, holds, add_present, en, ed, ex, ey]
  exact present_congr (by tauto) (fun _ => rfl)

end Verin.Verified.Checking.Reading
