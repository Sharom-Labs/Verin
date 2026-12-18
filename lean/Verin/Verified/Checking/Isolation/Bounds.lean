module
public import Verin.Verified.Checking.Isolation.Sturm
import all Verin.Verified.Checking.Gaussian

@[expose] public noncomputable section
open Aeneas Std Result verin_checking.core.solutions verin_checking.core.closed
open verin_checking.core.gaussian verin_checking.core.identity
open verin_arithmetic.rational Polynomial
namespace Verin.Verified.Checking.Isolation
open Returned Claim Solutions
variable {env : Environment} {run : Poly.Exec} {lits : LitTable}
open verin_checking.core.isolation

variable {a b c : Box} {x y : ℝ}

theorem inside_sound {z : Rational} (nz : Normal z) (na : NormalBox a)
    (h : inside z a run = ok (.Ok true)) : In a (val z) := by
  simp only [inside,core.result.Result.Insts.CoreOpsTry.branch] at h
  pair_return l,hl from h
  cases l <;> simp only [ite_true,ite_false,Bool.false_eq_true] at h
  case true => simp at h
  pair_return u,hu from h
  cases u <;> simp at h
  exact ⟨le_of_not_gt (fun e => Bool.false_ne_true ((less_sound nz na.1 hl).mpr e)),
    le_of_not_gt (fun e => Bool.false_ne_true ((less_sound na.2 nz hu).mpr e))⟩

theorem contains_sound (na : NormalBox a) (nb : NormalBox b)
    (h : verin_checking.core.isolation.contains a b run = ok (.Ok true)) (hx : In b x) : In a x := by
  simp only [verin_checking.core.isolation.contains,core.result.Result.Insts.CoreOpsTry.branch] at h
  pair_return l,hl from h
  cases l <;> simp only [ite_true,ite_false,Bool.false_eq_true] at h
  case true => simp at h
  pair_return u,hu from h
  cases u <;> simp at h
  exact ⟨_root_.le_trans (le_of_not_gt (fun e => Bool.false_ne_true ((less_sound nb.1 na.1 hl).mpr e))) hx.1,
    _root_.le_trans hx.2 (le_of_not_gt (fun e => Bool.false_ne_true ((less_sound na.2 nb.2 hu).mpr e)))⟩

theorem sum_sound (na : NormalBox a) (nb : NormalBox b) (nc : NormalBox c)
    (h : verin_checking.core.isolation.sum a b c run = ok (.Ok true))
    (hx : In a x) (hy : In b y) : In c (x+y) := by
  simp only [verin_checking.core.isolation.sum,core.result.Result.Insts.CoreOpsTry.branch] at h
  rational_return l,hl from h
  rational_return u,hu from h
  obtain ⟨nl,el⟩ := qSumHolds run _ _ l na.1 nb.1 hl
  obtain ⟨nu,eu⟩ := qSumHolds run _ _ u na.2 nb.2 hu
  apply contains_sound nc (b := ⟨l,u⟩) ⟨nl,nu⟩ h
  simpa [In,val,el,eu] using And.intro (add_le_add hx.1 hy.1) (add_le_add hx.2 hy.2)

theorem corner_sound {s t : Rational} (ns : Normal s) (nt : Normal t) (nc : NormalBox c)
    (h : corner s t c run = ok (.Ok true)) : In c (val s * val t) := by
  simp only [corner,core.result.Result.Insts.CoreOpsTry.branch] at h
  rational_return v,hv from h
  obtain ⟨nv,ev⟩ := qProductHolds run _ _ v ns nt hv
  simpa [val,ev] using inside_sound nv nc h

private theorem interpolate {u : ℝ} (hx : In a x)
    (l : In c (val a.lo * u)) (r : In c (val a.hi * u)) : In c (x*u) := by
  rcases le_total 0 u with hu|hu
  · exact ⟨l.1.trans (mul_le_mul_of_nonneg_right hx.1 hu),
      (mul_le_mul_of_nonneg_right hx.2 hu).trans r.2⟩
  · exact ⟨r.1.trans (mul_le_mul_of_nonpos_right hx.2 hu),
      (mul_le_mul_of_nonpos_right hx.1 hu).trans l.2⟩

theorem product_sound (na : NormalBox a) (nb : NormalBox b) (nc : NormalBox c)
    (h : verin_checking.core.isolation.product a b c run = ok (.Ok true))
    (hx : In a x) (hy : In b y) : In c (x*y) := by
  simp only [verin_checking.core.isolation.product,core.result.Result.Insts.CoreOpsTry.branch] at h
  pair_return v,hv from h
  cases v <;> simp only [ite_true,ite_false,Bool.false_eq_true] at h
  · simp at h
  pair_return w,hw from h
  cases w <;> simp only [ite_true,ite_false,Bool.false_eq_true] at h
  · simp at h
  pair_return u,hu from h
  cases u <;> simp only [ite_true,ite_false,Bool.false_eq_true] at h
  · simp at h
  rw [mul_comm]; apply interpolate hy
  · rw [mul_comm]; exact interpolate hx (corner_sound na.1 nb.1 nc hv) (corner_sound na.2 nb.1 nc hw)
  · rw [mul_comm]; exact interpolate hx (corner_sound na.1 nb.2 nc hu) (corner_sound na.2 nb.2 nc h)

theorem radical_sound (na : NormalBox a) (nc : NormalBox c)
    (h : verin_checking.core.isolation.radical a c run = ok (.Ok true))
    (hx : In a x) : 0 ≤ x ∧ In c (Real.sqrt x) := by
  simp only [verin_checking.core.isolation.radical,Rational.impl.numerator,ratNeg _ nc.1,
    ratNeg _ nc.2,bind_ok,decide_eq_true_eq,core.result.Result.Insts.CoreOpsTry.branch] at h
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i lo hi
  rational_return l,hl from h
  rational_return u,hu from h
  obtain ⟨nl,el⟩ := qProductHolds run _ _ l nc.1 nc.1 hl
  obtain ⟨nu,eu⟩ := qProductHolds run _ _ u nc.2 nc.2 hu
  have bounds : val c.lo ^ 2 ≤ x ∧ x ≤ val c.hi ^ 2 := by
    simpa [In,val,el,eu,sq] using contains_sound (a := ⟨l,u⟩) ⟨nl,nu⟩ na h hx
  have nx := (sq_nonneg _).trans bounds.1
  have pos : 0 ≤ val c.hi := by simpa [val] using hi
  exact ⟨nx,Real.le_sqrt_of_sq_le bounds.1,(Real.sqrt_le_iff).mpr ⟨pos,bounds.2⟩⟩

/-- The inverse proposal is verified at each endpoint with singleton
products. Monotonicity is only used on a single side of zero. -/
def EndpointInverse (run : Poly.Exec) (s t : Rational) :=
  ∃ u : Rational, Normal u ∧ val u = 1 ∧
    verin_checking.core.isolation.product ⟨s,s⟩ ⟨t,t⟩ ⟨u,u⟩ run = ok (.Ok true)

theorem EndpointInverse.sound {s t : Rational} (h : EndpointInverse run s t)
    (ns : Normal s) (nt : Normal t) : (val s)⁻¹ = val t := by
  obtain ⟨u,nu,one,test⟩ := h
  have mem := product_sound (a := ⟨s,s⟩) (b := ⟨t,t⟩) (c := ⟨u,u⟩) ⟨ns,ns⟩ ⟨nt,nt⟩ ⟨nu,nu⟩ test
    (show In _ (val s) from ⟨le_rfl,le_rfl⟩) (show In _ (val t) from ⟨le_rfl,le_rfl⟩)
  exact inv_eq_of_mul_eq_one_right ((mem.2.antisymm mem.1).trans one)

structure Inverse (run : Poly.Exec) (a c : Box) : Prop where
  away : ∃ z : Rational, Normal z ∧ val z = 0 ∧
    (less z a.lo run = ok (.Ok true) ∨ less a.hi z run = ok (.Ok true))
  lo : EndpointInverse run a.hi c.lo
  hi : EndpointInverse run a.lo c.hi

theorem Inverse.sound (h : Inverse run a c) (na : NormalBox a) (nc : NormalBox c)
    (hx : In a x) : x ≠ 0 ∧ In c x⁻¹ := by
  rw [In,Set.mem_Icc,← h.lo.sound na.2 nc.1,← h.hi.sound na.1 nc.2]
  obtain ⟨z,nz,ez,pos|neg⟩ := h.away
  · have p := (less_sound nz na.1 pos).mp rfl
    rw [ez] at p
    have px := p.trans_le hx.1
    exact ⟨px.ne',inv_anti₀ px hx.2,inv_anti₀ p hx.1⟩
  · have n := (less_sound na.2 nz neg).mp rfl
    rw [ez] at n
    have nx := hx.2.trans_lt n
    exact ⟨nx.ne,(inv_le_inv_of_neg n nx).mpr hx.2,(inv_le_inv_of_neg nx (hx.1.trans_lt nx)).mpr hx.1⟩
