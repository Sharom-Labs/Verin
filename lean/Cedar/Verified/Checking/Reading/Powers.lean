module
public import Cedar.Verified.Checking.Reading.Fractions
import all Cedar.Verified.Checking.Gaussian

public section
open Aeneas Std Result WP cedar_arithmetic rational
open cedar_checking.core.gaussian cedar_checking.core.closed cedar_checking.core.reading
namespace Cedar.Verified.Checking.Reading
open Poly (Exec)
open Returned

private theorem magnitude (e : I64) (low : ¬ e < (-4096)#i64) (high : ¬ 4096#i64 < e)
    {n : U64} (h : (if e < 0#i64 then do
        let i ← -. e
        ok (IScalar.hcast .U64 i)
      else ok (IScalar.hcast .U64 e)) = ok n) : n.val = e.val.natAbs := by
  split at h
  · rename_i neg
    obtain ⟨i, hi, he⟩ := splitBind h
    have ev : e.val < 0 := by scalar_tac
    have checked : (-. e) ⦃ z => z.val = -e.val ⦄ := by step; assumption
    have eq := post checked hi
    simp at he
    subst n
    have cast := IScalar.hcast_inBounds_spec .U64 i (by scalar_tac)
    have hh := post cast (rfl : ok (IScalar.hcast .U64 i) = _)
    omega
  · rename_i nonneg
    have ev : 0 ≤ e.val := by scalar_tac
    simp at h
    subst n
    have cast := IScalar.hcast_inBounds_spec .U64 e (by scalar_tac)
    have hh := post cast (rfl : ok (IScalar.hcast .U64 e) = _)
    omega

private theorem scalar_zero (e : I64) : e = 0#i64 ↔ e.val = 0 := by scalar_tac

variable {A P : Type} {ops : ReadingAlgebra A P} {a : A} {env : Environment}
  {v : P → ℂ} (spec : AlgebraSpec ops a env v)

theorem raised_ok {base out : Fraction P} (wf : wellFormed spec base)
    (root : Option Rational) (p : Prop) (e : I64) (run : Exec)
    (h : raised ops a base e run = ok (.Ok (some out))) :
    wellFormed spec out ∧ fractionMeaning v p out =
      combine (.Power root) (fractionMeaning v p base) (.number (e.val : ℂ)) := by
  simp only [raised, core.result.Result.Insts.CoreOpsTry.branch] at h
  split at h
  · simp at h
  rename_i low
  split at h
  · simp at h
  rename_i high
  obtain ⟨k, hk, h⟩ := splitBind h
  have km := magnitude e low high hk
  split at h
  · rename_i neg
    obtain ⟨b, hb, h⟩ := splitBind h
    cases b
    case true => simp at h
    checking_some n, hn from h
    simp at h
    checking_some d, hd from h
    simp at h
    obtain ⟨b, hz, h⟩ := splitBind h
    cases b <;> simp at h
    subst out
    obtain ⟨vn, en⟩ := spec.power wf.1 hn
    obtain ⟨vd, ed⟩ := spec.power wf.2.1.1 hd
    have eneg : e.val < 0 := by scalar_tac
    have ep : e.val = -(k.val : ℤ) := by omega
    have kp : k.val > 0 := by omega
    refine ⟨⟨vd, ⟨vn, notZero spec vn hz⟩,
      ⟨wf.1, notZero spec wf.1 hb⟩, wf.2.1, wf.2.2⟩, ?_⟩
    simp only [fractionMeaning, holds, ep, Int.cast_neg, ed, en]
    rw [inv_pow_present root _ _ _ k.val kp]
    refine present_congr ?_ (fun _ => rfl)
    simp only [pow_ne_zero_iff kp.ne']
    tauto
  · rename_i neg
    checking_some n, hn from h
    simp at h
    checking_some d, hd from h
    simp at h
    obtain ⟨extra, he, h⟩ := splitBind h
    obtain ⟨b, hz, h⟩ := splitBind h
    cases b <;> simp at h
    subst out
    obtain ⟨vn, en⟩ := spec.power wf.1 hn
    obtain ⟨vd, ed⟩ := spec.power wf.2.1.1 hd
    have enonneg : 0 ≤ e.val := by scalar_tac
    have ep : e.val = (k.val : ℤ) := by omega
    have domain : (p ∧ holds v extra) ∧ v d ≠ 0 ↔ (p ∧ holds v base.restrictions) ∧
        v base.denominator ≠ 0 := by
      split at he
      · rename_i ez
        have kz : k.val = 0 := by have := (scalar_zero e).mp ez; omega
        rw [ed, kz, pow_zero]
        obtain ⟨b, hb, he⟩ := splitBind he
        cases b <;> simp at he <;> subst extra
        · simp [holds]; tauto
        · simp [spec.one_test wf.2.1.1 hb]
      · rename_i ez
        have kn : k.val ≠ 0 := by have := mt (scalar_zero e).mpr ez; omega
        simp at he
        subst extra
        rw [ed, pow_ne_zero_iff kn]
    have checks : nonzeroChecks (fun q => spec.valid q ∧ ¬spec.zero q) extra := by
      split at he
      · obtain ⟨b, _, he⟩ := splitBind he
        cases b <;> simp at he <;> subst extra
        · exact ⟨wf.2.1, wf.2.2⟩
        · exact wf.2.2
      · simp at he; subst extra; exact wf.2.2
    refine ⟨⟨vn, ⟨vd, notZero spec vd hz⟩, checks⟩, ?_⟩
    simp only [fractionMeaning, ep]
    rw [pow_present root _ _ _ k.val]
    exact present_congr domain (fun _ => by rw [en, ed])

end Cedar.Verified.Checking.Reading
