module
public import Cedar.Verified.Checking.Solutions.Members
public import Cedar.Verified.Checking.Solutions.Roots
import all Cedar.Verified.Checking.Gaussian

@[expose] public noncomputable section
open Aeneas Std Result cedar_checking.core.solutions cedar_checking.core.closed
open cedar_checking.core.gaussian cedar_checking.core.identity
namespace Cedar.Verified.Checking.Solutions
open Returned Claim
variable {env : Environment} {run : Poly.Exec} {lits : LitTable} {e r : ClosedKind}

open Polynomial
variable {cs : Coeffs} {out : cedar_checking.core.solutions.Dual} {nz : Bool}

def polynomial (env : Environment) : Coeffs → ℂ[X]
  | .Last i => C (env.literal i : ℂ)
  | .More i t => C (env.literal i : ℂ) + X * polynomial env t

structure HornerSpec (env : Environment) (nz : Bool) (p : ℂ[X])
    (o : cedar_checking.core.solutions.Dual) : Prop where
  vp : GoodPair 1#usize o.p
  vd : GoodPair 1#usize o.d
  valid : Valid o.tree
  degree : nz = true → p ≠ 0 ∧ p.natDegree = o.degree.val
  values : ∀ z : ℂ, evalPair 1#usize (atRoot env z) o.p = p.eval z ∧
    evalPair 1#usize (atRoot env z) o.d = p.derivative.eval z ∧
    source (atRoot env z) o.tree = .number (p.eval z)

private theorem coefficient_ok {i : Usize} {g : Gaussian} (table : Table env lits)
    (h : coefficient i lits = ok (.Ok g)) : Canonical g ∧ denote g = env.literal i := by
  simp only [coefficient] at h
  split at h
  · simp at h
  have bound : i.val < lits.val.length := by scalar_tac
  obtain ⟨n,v⟩ := table i bound
  simp [Slice.index_usize,Slice.getElem?_Usize_eq,bound,ratClone,real_mk] at h
  subst g
  exact ⟨⟨n,zero_normal.1⟩,by rw [real_cast _ zeroQ_v,v]⟩

private theorem degree_more {p : ℂ[X]} (hp : p ≠ 0) (c : ℂ) :
    C c + X*p ≠ 0 ∧ (C c + X*p).natDegree = p.natDegree + 1 := by
  have d := natDegree_X_mul hp
  have lt : (C c).natDegree < (X*p).natDegree := by simp [d]
  have de := (natDegree_add_eq_right_of_natDegree_lt lt).trans d
  exact ⟨fun h => by rw [h,natDegree_zero] at de; omega,de⟩

set_option maxHeartbeats 1200000 in
theorem horner_sound (table : Table env lits)
    (h : horner cs nz lits run = ok (.Ok out)) : HornerSpec env nz (polynomial env cs) out := by
  induction cs generalizing out with
  | Last i =>
    rw [horner] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch,zero_mk,bind_ok] at h
    pair_return g,hg from h
    obtain ⟨ng,eg⟩ := coefficient_ok table hg
    have ne : nz = true → denote g ≠ 0 := by
      intro eq ez
      simp [eq,zeroEq g ng,ez] at h
    rw [zeroEq g ng,bind_ok] at h
    cases nz <;> simp [ne] at h <;> (
      obtain ⟨p,hp,h⟩ := splitBind h
      obtain ⟨d,hd,h⟩ := splitBind h
      simp at h; subst out
      have ng0 : Canonical gZero := ⟨gZero_b.1.1,gZero_b.2.1⟩
      refine ⟨(constant_ok (env := env) ng hp).1,(constant_ok (env := env) ng0 hd).1,trivial,?_,?_⟩
      · intro eq; rw [polynomial,← eg]; simp [ne eq]
      · intro z
        dsimp only
        rw [(constant_ok (env := atRoot env z) ng hp).2,(constant_ok (env := atRoot env z) ng0 hd).2,eg,gZero_v]
        simp [polynomial,source,atRoot])
  | More i tail ih =>
    rw [horner] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch,cedar_checking.core.solutions.binary,bind_ok] at h
    pair_return g,hg from h
    obtain ⟨ng,eg⟩ := coefficient_ok table hg
    obtain ⟨c,hc,h⟩ := splitBind h
    pair_return b,hb from h
    have spec := ih hb
    obtain ⟨_ | x,hx,h⟩ := splitBind h
    · simp at h
    simp only at h
    claim_return xp,hp from h
    claim_return xd,hd from h
    pair_return p,ha from h
    pair_return d,hs from h
    obtain ⟨k,hk,h⟩ := splitBind h
    simp at h; subst out
    have vx := ((algebra 1#usize env).atom hx).1
    have vc := (constant_ok (env := env) ng hc).1
    have mp := fun z => mulEval (w := 1#usize) (env := atRoot env z) vx spec.vp hp
    have md := fun z => mulEval (w := 1#usize) (env := atRoot env z) vx spec.vd hd
    have ap := fun z => (algebra 1#usize (atRoot env z)).sum vc (mp z).1 ha
    have ad := fun z => (algebra 1#usize (atRoot env z)).sum spec.vp (md z).1 hs
    refine ⟨(ap 0).1,(ad 0).1,⟨trivial,trivial,trivial,trivial,spec.valid⟩,?_,?_⟩
    · intro hn
      obtain ⟨hp',de⟩ := spec.degree hn
      simpa [polynomial,Dense.plus hk,de] using degree_more hp' (env.literal i)
    · intro z
      obtain ⟨ep,ed,et⟩ := spec.values z
      have ex : evalPair 1#usize (atRoot env z) x = z := by
        rw [((algebra 1#usize (atRoot env z)).atom hx).2]; simp [Reading.atomValue,atRoot]
      dsimp only
      rw [(ap z).2,(ad z).2,(mp z).2,(md z).2,ex,ep,ed,(constant_ok (env := atRoot env z) ng hc).2,eg]
      simp only [source,et]
      simp [polynomial,Checking.combine,interpret,derivative_mul,atRoot]
