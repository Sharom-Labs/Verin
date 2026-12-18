module
public import Cedar.Verified.Checking.ComplexIsolation.Contraction
public import Cedar.Verified.Checking.Isolation.Sturm
import all Cedar.Verified.Checking.Gaussian
import all Cedar.Extracted.Checking.Gaussian

@[expose] public noncomputable section
open Aeneas Std Result WP Polynomial cedar_arithmetic rational
open cedar_checking.core.gaussian cedar_checking.core.solutions
namespace Cedar.Verified.Checking.ComplexIsolation
open Returned Isolation
open cedar_checking.core.isolation.complex
variable {run : Poly.Exec} {env : Environment} {lits : Claim.LitTable}

theorem norm_sound {z : Gaussian} {r : Rational} (nz : Canonical z)
    (h : cedar_checking.core.isolation.complex.norm z run = ok (.Ok r)) :
    Normal r ∧ val r = taxicab (denote z) := by
  simp only [cedar_checking.core.isolation.complex.norm,core.result.Result.Insts.CoreOpsTry.branch] at h
  obtain ⟨a,ha,h⟩ := splitBind h
  obtain ⟨b,hb,h⟩ := splitBind h
  obtain ⟨na,ea⟩ := post (ratAbs _ nz.1) ha
  obtain ⟨nb,eb⟩ := post (ratAbs _ nz.2) hb
  rational_return c,hc from h
  simp at h; subst c
  obtain ⟨nr,er⟩ := qSumHolds run _ _ r na nb hc
  exact ⟨nr,by simp [taxicab,denote,val,er,ea,eb]⟩

theorem sub_sound {x y z : Gaussian} (nx : Canonical x) (ny : Canonical y)
    (h : Gaussian.subtract x y run = ok (.Ok z)) :
    Canonical z ∧ denote z = denote x - denote y := by
  simp only [Gaussian.subtract] at h
  obtain ⟨g,hg,h⟩ := splitBind h
  simp only [Gaussian.negate] at hg
  obtain ⟨r,hr,hg⟩ := splitBind hg
  obtain ⟨i,hi,hg⟩ := splitBind hg
  simp at hg; subst g
  obtain ⟨⟨nr,er⟩,_⟩ := post (rational_negate_spec _ ny.1) hr
  obtain ⟨⟨ni,ei⟩,_⟩ := post (rational_negate_spec _ ny.2) hi
  obtain ⟨nz,e⟩ := addOk nx (show Canonical ⟨r,i⟩ from ⟨nr,ni⟩) run h
  have neg : denote ⟨r,i⟩ = -denote y := by apply Complex.ext <;> simp [denote,er,ei]
  exact ⟨nz,by rw [e,neg,sub_eq_add_neg]⟩

structure JetSpec (p : ℂ[X]) (c : Gaussian) (R : ℝ) (j : Jet) : Prop where
  value : Canonical j.value
  slope : Canonical j.slope
  error : Normal j.error
  atCenter : denote j.value = p.eval (denote c)
  positive : 0 ≤ val j.error
  defect : Defect p.eval (denote c) (denote j.slope) R (val j.error)

set_option maxHeartbeats 1500000 in
theorem horner_sound (table : Table env lits) {c : Gaussian} (nc : Canonical c)
    {cn twice : Rational} (nn : Normal cn) (nt : Normal twice) {R : ℝ} (rpos : 0 ≤ R)
    (bound : ‖denote c‖ ≤ val cn) (size : val twice = R+R)
    {p : Coeffs} {j : Jet}
    (h : cedar_checking.core.isolation.complex.horner p c cn twice lits run = ok (.Ok j)) :
    JetSpec (Solutions.polynomial env p) c R j := by
  induction p generalizing j with
  | Last k =>
    rw [cedar_checking.core.isolation.complex.horner] at h
    split at h
    · rename_i idx
      have ib : k.val < lits.val.length := by scalar_tac
      simp only [Slice.index_usize,Slice.getElem?_Usize_eq,List.getElem?_eq_getElem ib,bind_ok,ratClone,real_mk,zero_mk,rat_zero] at h
      simp at h; subst j
      obtain ⟨nq,eq⟩ := table k ib
      refine ⟨⟨nq,zero_normal.1⟩,⟨zero_normal.1,zero_normal.1⟩,zero_normal.1,?_,?_,?_⟩
      · apply Complex.ext <;> simp [Solutions.polynomial,denote,eq,zeroQ_v]
      · change 0 ≤ val zeroQ; simp [val,zeroQ_v]
      · change Defect _ _ _ _ (val zeroQ)
        intro x hx y hy; simp [Solutions.polynomial,gZero_v,val,zeroQ_v]
    · simp at h
  | More k tail ih =>
    rw [cedar_checking.core.isolation.complex.horner] at h
    split at h
    · rename_i idx
      have ib : k.val < lits.val.length := by scalar_tac
      simp only [Slice.index_usize,Slice.getElem?_Usize_eq,List.getElem?_eq_getElem ib,bind_ok,ratClone,real_mk,
        core.result.Result.Insts.CoreOpsTry.branch] at h
      pair_return t,ht from h
      pair_return v,hv from h
      pair_return w,hw from h
      pair_return d,hd from h
      pair_return s,hs from h
      rational_return e,he from h
      pair_return m,hm from h
      rational_return b,hb from h
      rational_return g,hg from h
      rational_return out,ho from h
      simp at h; subst j
      have tail := ih ht
      obtain ⟨nq,eq⟩ := table k ib
      obtain ⟨nv,ev⟩ := mulOk nc tail.value run hv
      obtain ⟨nw,ew⟩ := addOk (show Canonical ⟨_,zeroQ⟩ from ⟨nq,zero_normal.1⟩) nv run hw
      obtain ⟨nd,ed⟩ := mulOk nc tail.slope run hd
      obtain ⟨ns,es⟩ := addOk tail.value nd run hs
      obtain ⟨ne,ee⟩ := qProductHolds run _ _ e nn tail.error he
      obtain ⟨nm,em⟩ := norm_sound tail.slope hm
      obtain ⟨nb,eb⟩ := qSumHolds run _ _ b nm tail.error hb
      obtain ⟨ng,eg⟩ := qProductHolds run _ _ g nt nb hg
      obtain ⟨no,eo⟩ := qSumHolds run _ _ out ne ng ho
      have boundEq : val out = val cn * val t.error + (R+R) * (taxicab (denote t.slope) + val t.error) := by
        simpa [val,eo,ee,eg,eb] using congrArg₂ (fun x y : ℝ => val cn * val t.error + x * (y + val t.error)) size em
      have normPos : 0 ≤ taxicab (denote t.slope) := (norm_nonneg _).trans (norm_le_taxicab _)
      refine ⟨nw,ns,no,?_,?_,?_⟩
      · rw [ew,ev,tail.atCenter]; simp [Solutions.polynomial]
        apply Complex.ext <;> simp [denote,eq,zeroQ_v]
      · rw [boundEq]; exact add_nonneg (mul_nonneg ((norm_nonneg _).trans bound) tail.positive)
            (mul_nonneg (add_nonneg rpos rpos) (add_nonneg normPos tail.positive))
      · rw [boundEq,es,ed,tail.atCenter]
        simpa [Solutions.polynomial] using defect_horner (a := env.literal k) tail.defect rpos tail.positive bound (norm_le_taxicab _)
    · simp at h

end Cedar.Verified.Checking.ComplexIsolation
