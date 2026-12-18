module
public import Cedar.Verified.Checking.Jet.Taylor
import all Cedar.Verified.Checking.Gaussian

@[expose] public noncomputable section
open Filter Topology Asymptotics Aeneas Std Result
open cedar_checking.core.jet cedar_checking.core.gaussian
namespace Cedar.Verified.Checking.Jet
open Returned Identity Derivative
variable {α : Type} {s : Scale α} {a b c r : Sparse} {x y : Mono} {run : Poly.Exec} {k l : Usize}

def valid : Germ → Prop
  | .Leaf x => Canonical x.scalar
  | .Add a b | .Mul a b => valid a ∧ valid b
  | .Remove _ a | .Compose _ a => valid a

def value (s : Scale α) : Germ → F α
  | .Leaf x => term s x
  | .Add a b => value s a + value s b
  | .Mul a b => value s a * value s b
  | .Remove k a => value s a / s.z ^ k.val
  | .Compose b a => outer b ∘ value s a

/-- In particular all normalized units tend to one, without any
    assumption about the adapter's valuation guesses. -/
def regular (s : Scale α) : Germ → Prop
  | .Leaf _ => True
  | .Add a b | .Mul a b => regular s a ∧ regular s b
  | .Remove _ a => regular s a
  | .Compose _ a => regular s a ∧ Tendsto (value s a) s.atPoint (𝓝 0)

def domain (s : Scale α) (x : α) : Germ → Prop
  | .Leaf _ => True
  | .Add a b | .Mul a b => domain s x a ∧ domain s x b
  | .Remove _ a => domain s x a ∧ s.z x ≠ 0
  | .Compose b a => domain s x a ∧ (b = true → 1 - value s a x ∈ Complex.slitPlane)

variable {e d : Germ}

theorem regular.near (h : regular s e) : ∀ᶠ x in s.atPoint, domain s x e := by
  induction e with
  | Leaf => exact Eventually.of_forall fun _ => trivial
  | Add _ _ ia ib | Mul _ _ ia ib => exact (ia h.1).and (ib h.2)
  | Remove _ _ ia => exact (ia h).and s.punctured
  | Compose _ a ia =>
    have t : Tendsto (fun x => 1 - value s a x) s.atPoint (𝓝 1) := by simpa using h.2.const_sub 1
    filter_upwards [ia h.1,t.eventually (Complex.isOpen_slitPlane.eventually_mem Complex.one_mem_slitPlane)] with x hx ox
    exact ⟨hx,fun _ => ox⟩

private theorem remove_tail {f : F α} (u : Tail s (k.val+l.val) (f - val s a))
    (eq : val s b * s.z ^ l.val = val s a) : Tail s k.val (f / s.z ^ l.val - val s b) := by
  apply Tail.cancel (j := l.val)
  obtain ⟨n,h⟩ := u
  refine ⟨n,h.congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [s.punctured] with x hx
  rw [sub_mul,eq]; simp [div_mul_cancel₀ _ (pow_ne_zero _ hx)]

set_option maxHeartbeats 900000 in
theorem read_ok (s : Scale α) (v : valid e) (p : 1 ≤ k.val)
    (h : cedar_checking.core.jet.read e k run = ok (.Ok a)) :
    regular s e ∧ good a ∧ Tail s k.val (value s e - val s a) := by
  induction e generalizing k a with
  | Leaf x =>
    rw [cedar_checking.core.jet.read] at h
    simp only [Gaussian.Insts.CoreCloneClone.clone,ratClone,bind_ok] at h
    obtain ⟨va,ea⟩ := cons_ok (x := x) (a := .End) s v trivial h
    exact ⟨trivial,va,by rw [ea,val,add_zero,value,sub_self]; exact Tail.zero ..⟩
  | Add x y ix iy | Mul x y ix iy =>
    rw [cedar_checking.core.jet.read] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    pair_return b,hb from h
    pair_return c,hc from h
    obtain ⟨rx,vb,eb⟩ := ix v.1 p hb
    obtain ⟨ry,vc,ec⟩ := iy v.2 p hc
    refine ⟨⟨rx,ry⟩,?_⟩
    first | exact multiply vb vc eb ec h | (obtain ⟨va,ea⟩ := sum_ok s vb vc h; refine ⟨va,?_⟩; rw [ea,value]; convert eb.add ec using 1; abel)
  | Remove l x ix =>
    rw [cedar_checking.core.jet.read] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    obtain ⟨n,hn,h⟩ := splitBind h
    pair_return b,hb from h
    have en := index_add hn
    obtain ⟨rx,vb,eb⟩ := ix v (by rw [en];omega) hb
    obtain ⟨va,ea⟩ := remove_ok s vb h
    rw [en] at eb
    exact ⟨rx,va,remove_tail eb ea⟩
  | Compose log x ix =>
    rw [cedar_checking.core.jet.read] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    split at h
    · simp at h
    pair_return b,hb from h
    obtain ⟨rx,vb,eb⟩ := ix v p hb
    obtain ⟨t,ht,h⟩ := splitBind h
    cases t
    · simp at h
    simp only [ite_true] at h
    obtain ⟨i,hi,h⟩ := splitBind h
    pair_return u,hu from h
    simp at h; subst a
    have ni : i.val = ↑k.val := by
      have cast := post (UScalar.hcast_inBounds_spec .I64 k (by scalar_tac)) hi
      scalar_tac
    have step := taylor_ok s vb ni hu
    have small : Tail s 1 (val s b) := ⟨_,fits_ok s ht⟩
    have actual : Tail s 1 (value s x) := by simpa using (eb.relax p).add small
    exact ⟨⟨rx,actual.vanish⟩,step.vt,(composition log eb small p).trans step.total⟩
