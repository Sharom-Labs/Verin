module
public import Verin.Verified.Checking.Jet.Read
import all Verin.Verified.Checking.Gaussian

@[expose] public noncomputable section
open Filter Topology Asymptotics Aeneas Std Result
open verin_checking.core.jet verin_checking.core.gaussian
namespace Verin.Verified.Checking.Jet
open Returned Identity Derivative
variable {α : Type} {s : Scale α} {a b c r : Sparse} {x y : Mono} {run : Poly.Exec} {k l : Usize}

variable {e d : Germ}

/-- The precision comparison includes the first omitted power. At this
    power, a missing log cannot be hidden by an unspecified log weight. -/
theorem check_ok (s : Scale α) (ve : valid e) (vd : valid d)
    (h : verin_checking.core.jet.check e d k l run = ok (.Ok true)) :
    regular s e ∧ regular s d ∧ (value s e - value s d) =O[s.atPoint] weight s k.val l.val := by
  simp only [verin_checking.core.jet.check,core.result.Result.Insts.CoreOpsTry.branch,
    coeff_mk,verin_checking.core.jet.unit,bind_ok] at h
  obtain ⟨n,hn,h⟩ := splitBind h
  have en : n.val = k.val + 1 := by simpa using index_add hn
  pair_return a,ha from h
  pair_return b,hb from h
  pair_return r,hr from h
  obtain ⟨t,ht,h⟩ := splitBind h
  simp at h; subst t
  obtain ⟨re,va,ea⟩ := read_ok s ve (by rw [en]; omega) ha
  obtain ⟨rd,vb,eb⟩ := read_ok s vd (by rw [en]; omega) hb
  obtain ⟨_,er⟩ := row_ok (x := scalar (coeff (-1)#i64)) s (coeff_valid _) vb va hr
  rw [term_scalar,coeff_val] at er
  have eq : (fun _ : α => ((((-1)#i64).val : ℤ) : ℂ)) = -1 := by funext; simp
  rw [eq,neg_one_mul] at er
  have tail : Tail s (k.val+1) (value s e - value s d - val s r) := by
    rw [← en]; convert (ea.sub eb).add er using 1; abel
  refine ⟨re,rd,?_⟩
  simpa only [← Pi.add_def,sub_add_cancel] using! (tail.sharp l.val).add (fits_ok s ht)

def shifted (s : Scale α) (j : ℤ) (e : Germ) : F α := s.z ^ j * value s e

/-- After clearing a common Laurent/Puiseux factor z^j, the extracted
    comparison proves the actual big-O statement, on the supplied path.
    k counts lattice ticks *after* the common factor has been removed. -/
theorem series_sound (s : Scale α) (j : ℤ) (ve : valid e) (vd : valid d)
    (h : verin_checking.core.jet.check e d k l run = ok (.Ok true)) :
    (∀ᶠ x in s.atPoint, domain s x e ∧ domain s x d) ∧
    (shifted s j e - shifted s j d) =O[s.atPoint] (s.z ^ (j + k.val) * s.L ^ l.val) := by
  obtain ⟨re,rd,eq⟩ := check_ok s ve vd h
  refine ⟨re.near.and rd.near,((isBigO_refl (s.z ^ j) s.atPoint).mul eq).congr' ?_ ?_⟩
  · exact Eventually.of_forall fun x => by simp [shifted,mul_sub]
  filter_upwards [s.punctured] with x hx
  simp [weight,zpow_add₀ hx,mul_assoc]
