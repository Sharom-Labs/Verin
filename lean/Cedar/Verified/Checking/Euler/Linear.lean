module
public import Cedar.Verified.Checking.Euler.Modes

@[expose] public noncomputable section
open Aeneas Std Result cedar_checking.core.euler cedar_checking.core.identity
open cedar_checking.core.gaussian
namespace Cedar.Verified.Checking.Euler
open Poly (Exec)
open Returned Claim
variable {w : Usize} {run : Exec} {ρ : ℕ → ℂ} {d : Gaussian}

def affine (ρ : ℕ → ℂ) : Linear → ℂ
  | .Basis i => basis ρ i.val
  | .Sum a b => affine ρ a + affine ρ b
  | .Scale c a => denote c * affine ρ a

def legal : Linear → Prop
  | .Basis _ => True
  | .Sum a b => legal a ∧ legal b
  | .Scale c a => Canonical c ∧ legal a

private theorem join_ok {env : Environment} {a b v : Ratio} {x y : ℂ}
    (ha : Mode w env a x) (hb : Mode w env b y)
    (h : cedar_checking.core.euler.join a b run = ok (.Ok v)) : Mode w env v (x+y) := by
  simp only [cedar_checking.core.euler.join,core.result.Result.Insts.CoreOpsTry.branch] at h
  pair_return p,hp from h
  pair_return q,hq from h
  simp at h; subst v
  obtain ⟨vp,ep⟩ := mul_ok (env := env) ha.vp hb.vp hp
  obtain ⟨vq,eq⟩ := mul_ok (env := env) ha.vq hb.vq hq
  refine ⟨vp,vq,ep.symm ▸ mul_ne_zero ha.np hb.np,eq.symm ▸ mul_ne_zero ha.nq hb.nq,?_⟩
  simp only [ep,eq,Complex.exp_add,← ha.eq,← hb.eq,div_mul_div_comm]

theorem triple {i j : Usize} (h : (3#usize * i : Result Usize) = ok j) : j.val = 3*i.val := by
  have e := UScalar.mul_equiv 3#usize i; change UScalar.mul 3#usize i = ok j at h
  rw [h] at e; simpa using e.2.1

private theorem components (k : Gaussian) : denote k = (ratValue k.real : ℂ) +
    (ratValue k.imaginary : ℂ) * Complex.I := by apply Complex.ext <;> simp [denote]

theorem linear_ok {x : Linear} {k : Gaussian} {v : Ratio} (ρ : ℕ → ℂ) (D : ℂ)
    (hx : legal x) (hk : Canonical k) (h : linear w x k run = ok (.Ok v)) :
    Mode w (coords ρ D) v (denote k * affine ρ x / D) := by
  induction x generalizing k v with
  | Basis i =>
    rw [linear] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    obtain ⟨j,hj,h⟩ := splitBind h
    obtain ⟨l,hl,h⟩ := splitBind h
    pair_return a,ha from h
    obtain ⟨r,hr,h⟩ := splitBind h
    pair_return b,hb from h
    have el := UScalar.add_equiv j 1#usize
    have er := UScalar.add_equiv j 2#usize
    rw [hl] at el; rw [hr] at er
    have vl : l.val = 3*i.val+1 := by simpa [triple hj] using el.2.1
    have vr : r.val = 3*i.val+2 := by simpa [triple hj] using er.2.1
    have ma := mode_ok (i := l) (by rw [vl]; exact realMode ρ D i.val) ha (ρ := ρ) (D := D) (t := basis ρ i.val/D)
    have mb := mode_ok (i := r) (by rw [vr]; exact imaginaryMode ρ D i.val) hb (ρ := ρ) (D := D) (t := Complex.I*basis ρ i.val/D)
    convert join_ok ma mb h using 1
    rw [affine,components]; ring
  | Sum a b ia ib =>
    rw [linear] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    pair_return u,hu from h
    pair_return t,ht from h
    rw [affine,mul_add,add_div]; exact join_ok (ia hx.1 hk hu) (ib hx.2 hk ht) h
  | Scale c a ih =>
    rw [linear] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    pair_return u,hu from h
    obtain ⟨vu,eu⟩ := mulOk hk hx.1 run hu
    rw [affine,← mul_assoc,← eu]; exact ih hx.2 vu h
