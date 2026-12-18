module
public import Verin.Verified.Checking.Truth
import all Verin.Verified.Checking.Gaussian
public section
open Aeneas Std Result WP verin_arithmetic integer rational
open verin_checking.core.gaussian verin_checking.core.closed
namespace Verin.Verified.Checking
open Poly (Exec)
open Returned

private theorem narrow (z : Integer) : Integer.to_i64 z ⦃ r => ∀ i, r = some i → i.val = value z ⦄ := by
  rcases z with ⟨i|b⟩ <;> simp [Integer.to_i64,value]

private theorem powerSound {x y : Gaussian} (hx : Canonical x) (hy : Canonical y)
    (root : Option Rational) (hr : ∀ r ∈ root, Normal r) (run : Exec) {z}
    (h : power x y root run = ok (.Ok z)) :
    Sound (interpret (.Power root) (denote x) (denote y)) z := by
  simp only [power,zeroEq _ hx,zeroEq _ hy,isZero _ hy.1,ratNeg _ hy.1,one_mk,zero_mk,
    real_test y hy.2,Rational.impl.numerator,Rational.impl.denominator,
    bind_ok,decide_eq_true_eq,core.result.Result.Insts.CoreOpsTry.branch] at h
  split at h
  · rename_i xz
    rw [xz]
    split at h
    · rename_i yz
      simp at h; subst z
      refine ⟨⟨gOne_b.1.1,gOne_b.2.1⟩,?_⟩
      simp [interpret,yz,Verin.Rules.PowerDefined,gOne_v]
    rename_i ynz
    have pos : 0 < (denote y).re ↔ 0 < ratValue y.real := by simp [denote]
    split at h
    · rename_i yz
      simp at h; subst z
      simp [Sound,interpret,Verin.Rules.PowerDefined,ynz,pos,yz]
    rename_i rnz
    split at h
    · rename_i neg
      simp at h; subst z
      simp [Sound,interpret,Verin.Rules.PowerDefined,ynz,pos,neg.le]
    rename_i nneg
    simp at h; subst z
    have hp := pos.mpr (_root_.lt_of_le_of_ne (le_of_not_gt nneg) (Ne.symm rnz))
    refine ⟨⟨gZero_b.1.1,gZero_b.2.1⟩,?_⟩
    simp [interpret,Verin.Rules.PowerDefined,hp,Verin.Rules.baseZero _ hp,gZero_v]
  split at h
  case isFalse => simp at h; subst z; trivial
  rename_i yr
  obtain ⟨o,ho,h⟩ := splitBind h
  cases o with
  | none => simp at h; subst z; trivial
  | some p =>
    obtain ⟨o,hq,h⟩ := splitBind h
    cases o with
    | none => simp at h; subst z; trivial
    | some q =>
      have ep := post (narrow _) ho p rfl
      have eq := post (narrow _) hq q rfl
      have ey : denote y = (p.val : ℂ) / (q.val : ℂ) := by
        rw [real_cast _ yr,ep,eq,ratValue]; push_cast; rfl
      obtain ⟨proposal,hc,h⟩ := splitBind h
      have same : proposal = root := by cases root <;> simp [ratClone] at hc <;> exact hc.symm
      subst proposal
      obtain ⟨w,hw,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
      have result := powerOk hx p q hr run hw
      rw [ey]
      cases w <;> simp at h <;> subst z
      · simp [interpret,Sound,Canonical,result.1,result.2.1,result.2.2.1,result.2.2.2]
      · simp [interpret,Sound,show ¬ Verin.Rules.PowerDefined _ _ from result]
      · trivial

private theorem applySound (op : Op) (hp : Proposed op) {x y : Gaussian} (hx : Canonical x) (hy : Canonical y)
    (run : Exec) {z} (h : verin_checking.core.closed.apply op x y run = ok (.Ok z)) :
    Sound (interpret op (denote x) (denote y)) z := by
  cases op <;> simp only [verin_checking.core.closed.apply,core.result.Result.Insts.CoreOpsTry.branch] at h
  · obtain ⟨v,hv,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
    simp at h; subst z
    obtain ⟨nv,ev⟩ := addOk hx hy run hv
    exact ⟨nv,by rw [ev]; rfl⟩
  · obtain ⟨v,hv,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
    simp at h; subst z
    obtain ⟨nv,ev⟩ := mulOk hx hy run hv
    exact ⟨nv,by rw [ev]; rfl⟩
  · exact powerSound hx hy _ hp run h
  · exact truth_sound _ hx hy run h

private theorem missingSound (op : Op) {z} (h : missing op = ok z) : Sound (absent op) z := by
  cases op <;> simp [missing] at h
  all_goals try subst z; rfl
  split at h <;> simp at h <;> subst z <;> simp_all [Sound,absent]

theorem binarySound (op : Op) (hp : Proposed op) {x y : Exact} {a b : Meaning}
    (hx : Sound a x) (hy : Sound b y) (run : Exec) {z}
    (h : binary op x y run = ok (.Ok z)) : Sound (combine op a b) z := by
  cases x <;> cases y <;> simp [binary] at h
  all_goals try subst z; trivial
  · obtain ⟨nx,rfl⟩ := hx
    obtain ⟨ny,rfl⟩ := hy
    exact applySound op hp nx ny run h
  all_goals
    obtain ⟨v,hv,h⟩ := splitBind h
    simp at h; subst z
    first | have h : a = .undefined := hx; subst a | have h : b = .undefined := hy; subst b
    simpa [combine] using missingSound op hv
